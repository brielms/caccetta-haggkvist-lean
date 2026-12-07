import checkpoints.subdiagonal.UniformSubdiagDelta

/-!
# Structural Engine for the Third Subdiagonal (`r = q + 3`, ALL Odd `q ≥ 77`)
(`checkpoints/subdiagonal/Subdiag3Struct.lean`)

Provides the zero-table, completely uniform structural engine for the unconditional
non-bi-regular third subdiagonal `CHdegAt q (q + 3)` for ALL odd `q ≥ 77`:

1. **Minimal `Δ = 3` Fans, Wide Fans (`IsWideFan4`), & `setBall2` Growth:**
   - `minFan3_V1_card_ge`, `minFan3_V1_card_ge_of_card_le_q2`,
     `minFan3_dist_V1_le`, `minFan3_dist_V1_le_two_of_card_le_q2` (3-line `dist ≤ 2` lemma!),
     `minFan3_ball_disj` (`13 ≤ q`), and `setBall2_sinkFree_card_ge`.
   - `IsWideFan4` / `HasWideFan4` (strongly connected `|N'| = q + 4`, `|T| = q + 2`,
     `outN(N') ⊆ N' ∪ T`), `wideFan4_V1_card_ge` (`|V₁| ≥ q - 3`), `wideFan4_ball_disj` (`17 ≤ q`),
     and `wideFan4_disjoint_minFan3`.
   - `rootStratQ3_floor_ge_77` & `seedLayer_hL12_q3` (`77 ≤ q`, `shift ≤ 3`).
2. **Sharp `loss = 0` No-WideFan4 Peeling & `strict_layer_exactness`:**
   - `closed_shell_retained_budget_of_no_wideFan4` (`|N| ≤ q + 4`, `¬ HasMinFanDelta ∧ ¬ HasWideFan4`,
     cross-arc budget `≤ 10`).
   - Shared `SuperRelV` pair-sum certificate `q3_pair_sum_cert_u` (`u = q / 12`, `d = 3 * u`,
     `m₁ = u - 1`, `m₂ = 2 * u`) + `excess_drop_step_contra` + `strict_layer_exactness`.
3. **Pillar 1 — Interior Drop-Base Annihilation & Backward-Ball Disjointness:**
   - Pure-`ℕ` 3-term binomial inequality + `AboveDiagonalAll` recurrence proving
     `interior_no_backarc_q3_ge_77` (`a(z₀) = 0` for all `2 ≤ j ≤ b`, ALL odd `q ≥ 77`).
   - `setBall2_L2_disj_PU`: airtight backward-ball disjointness of `setBall2 D V (L (j + 2)) (b - 1)`
     and `setBall2 D V (L (j + 1)) (b - 1)` from `P_{U_j}(z, b + 1)` and `z_other`.
4. **Pillar 2 — Double Back-Arc Impossibility (`double_backarc_impossible_q3_ge_77`):**
   - `j = 1` trivial, `j = 2` via `CHdegAt q 2`, and `3 ≤ j ≤ b - 1` via `SuperRelV(loss = 1)`
     with `+2` deficiency bill reusing `q3_pair_sum_cert_u` directly.
5. **Pillar 3 — Non-Circular `F_full` & `F_weak` Classification & Master Vertex Profiles:**
   - Concrete non-circular `F_full` (`fanN3 ∪ F_full_extra`) and `F_weak`
     (`(V \ F_full).filter (IsWideFanV1 ∨ IsRunStartWeak)`), run-counting combinatorics
     (`run_counting_Icc`), and unified exported vertex profiles (`nonfan_profile_q3_ge_77`,
     `F_full_profile_q3_ge_77`, `F_weak_profile_q3_ge_77`) feeding `TiltedBallWalkQ3Odd.lean`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Minimal `Δ = 3` Fans, Wide Fans (`IsWideFan4`), & `setBall2` Growth -/

/-- Every strongly connected minimal `Δ = 3` fan is sink-free. -/
theorem minFan3_sinkFree {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (hfan : IsMinFanDelta D V q 3 N' T) :
    ∀ z ∈ N', 1 ≤ (outN D N' z).card := by
  classical
  intro z hz
  have hne : (N'.erase z).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hz]; have := hfan.2.2.2.1; omega)
  obtain ⟨y, hy⟩ := hne
  have hyne : y ≠ z := (mem_erase.mp hy).1
  have hyN' : y ∈ N' := mem_of_mem_erase hy
  obtain ⟨m, wk⟩ := hfan.2.2.2.2.2.2.1 z hz y hyN'
  cases wk with
  | refl => exact absurd rfl hyne
  | @step _ b _ _ hb hzb _ =>
    exact card_pos.mpr ⟨b, mem_outN.mpr ⟨hb, hzb⟩⟩

/-- Every vertex of a minimal `Δ = 3` fan has internal out-degree `≤ 3`. -/
theorem minFan3_outdeg_le_three {D : CH.Digraph} {V N' T : Finset ℕ} {q w : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q 3 N' T) (hw : w ∈ N') :
    (outN D N' w).card ≤ 3 :=
  sc_qfree_outdeg_le_delta hq (free.mono_set hfan.1) (by have := hfan.2.2.2.1; omega)
    hfan.2.2.2.2.1 hfan.2.2.2.2.2.2.1 hw

/-- In any minimal `Δ = 3` fan `N'`, `CH(q, 2)` forces `|V₁(N')| ≥ q - 2` and `|N' \ V₁(N')| ≤ 5`. -/
theorem minFan3_V1_card_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q 3 N' T) :
    let V1 := N'.filter (fun w => (outN D N' w).card = 1)
    q - 2 ≤ V1.card ∧ (N' \ V1).card ≤ 5 := by
  intro V1
  have hmin1 := minFan3_sinkFree (by omega) hfan
  have hN'ne : N'.Nonempty := card_pos.mp (by have := hfan.2.2.2.1; omega)
  have hdef := LeanCH.AboveDiagonal.deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
    (free.mono_set hfan.1) hmin1 hN'ne
  have hsum_eq : ∑ x ∈ N', (2 - (outN D N' x).card) = V1.card := by
    have hpt : ∀ x ∈ N', 2 - (outN D N' x).card = if (outN D N' x).card = 1 then 1 else 0 := by
      intro x hx; have := hmin1 x hx; split_ifs <;> omega
    rw [sum_congr rfl hpt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq] at hdef
  have hN'le := hfan.2.2.2.2.1
  have hsdiff : (N' \ V1).card + V1.card = N'.card :=
    card_sdiff_add_card_eq_card (filter_subset _ N')
  exact ⟨by omega, by omega⟩

/-- When `|N'| ≤ q + 2`, `CH(q, 2)` sharpens `|V₁(N')| ≥ q - 1` and `|N' \ V₁(N')| ≤ 3`. -/
theorem minFan3_V1_card_ge_of_card_le_q2 {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q 3 N' T)
    (hcard : N'.card ≤ q + 2) :
    let V1 := N'.filter (fun w => (outN D N' w).card = 1)
    q - 1 ≤ V1.card ∧ (N' \ V1).card ≤ 3 := by
  intro V1
  have hmin1 := minFan3_sinkFree (by omega) hfan
  have hN'ne : N'.Nonempty := card_pos.mp (by have := hfan.2.2.2.1; omega)
  have hdef := LeanCH.AboveDiagonal.deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
    (free.mono_set hfan.1) hmin1 hN'ne
  have hsum_eq : ∑ x ∈ N', (2 - (outN D N' x).card) = V1.card := by
    have hpt : ∀ x ∈ N', 2 - (outN D N' x).card = if (outN D N' x).card = 1 then 1 else 0 := by
      intro x hx; have := hmin1 x hx; split_ifs <;> omega
    rw [sum_congr rfl hpt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq] at hdef
  have hsdiff : (N' \ V1).card + V1.card = N'.card :=
    card_sdiff_add_card_eq_card (filter_subset _ N')
  exact ⟨by omega, by omega⟩

private theorem bfs_nonempty_of_le_q3 {D : CH.Digraph} {W : Finset ℕ} {u : ℕ} (hu : u ∈ W) :
    ∀ {L i}, i ≤ L → (bfs D W u L).Nonempty → (bfs D W u i).Nonempty
  | 0, i, hi, hne => by rw [Nat.le_zero.mp hi]; exact hne
  | L + 1, i, hi, hne => by
      by_cases heq : i = L + 1
      · rw [heq]; exact hne
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨p, hp, _⟩ := bfs_parent hu (by omega : 1 ≤ L + 1) hz
        rw [Nat.add_sub_cancel] at hp
        exact bfs_nonempty_of_le_q3 hu (by omega) ⟨p, hp⟩

/-- Every `x ∈ N'` in a minimal `Δ = 3` fan reaches `V₁(N')` within `≤ 5` steps inside `N'`. -/
theorem minFan3_dist_V1_le {D : CH.Digraph} {V N' T : Finset ℕ} {q x : ℕ}
    (hq3 : 3 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q 3 N' T) (hx : x ∈ N') :
    ∃ v₁ ∈ N', (outN D N' v₁).card = 1 ∧ ∃ m ≤ 5, Walk D N' x v₁ m := by
  let V1 := N'.filter (fun w => (outN D N' w).card = 1)
  obtain ⟨hV1ge, hHle⟩ : q - 2 ≤ V1.card ∧ (N' \ V1).card ≤ 5 :=
    minFan3_V1_card_ge (by omega) free hfan
  classical
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < V1.card)
  have hex : ∃ l, (ball D N' x l ∩ V1).Nonempty := by
    obtain ⟨l, wk⟩ := hfan.2.2.2.2.2.2.1 x hx v0 (mem_filter.mp hv0).1
    exact ⟨l, v0, mem_inter.mpr ⟨mem_ball.mpr ⟨(mem_filter.mp hv0).1, l, le_rfl, wk⟩, hv0⟩⟩
  let d := Nat.find hex
  obtain ⟨v₁, hv₁⟩ := Nat.find_spec hex
  obtain ⟨hv₁B, hv₁V1⟩ := mem_inter.mp hv₁
  have hd_le5 : d ≤ 5 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · omega
    · have hnotPrev : ¬ (ball D N' x (d - 1) ∩ V1).Nonempty := Nat.find_min hex (by omega)
      have hv₁NotPrev : v₁ ∉ ball D N' x (d - 1) := fun hm =>
        hnotPrev ⟨v₁, mem_inter.mpr ⟨hm, hv₁V1⟩⟩
      have hv₁Layer : v₁ ∈ bfs D N' x d := by
        rw [bfs_pos (by omega)]; exact mem_sdiff.mpr ⟨hv₁B, hv₁NotPrev⟩
      have hsub : (range d).biUnion (bfs D N' x) ⊆ N' \ V1 := by
        refine biUnion_subset.mpr fun i hi z hz => ?_
        have hid : i ≤ d - 1 := by have := mem_range.mp hi; omega
        have hzB : z ∈ ball D N' x (d - 1) := by
          have hzBi : z ∈ ball D N' x i := by
            cases i with
            | zero => rw [bfs_zero, mem_singleton] at hz; subst hz; exact self_mem_ball hx
            | succ i' => rw [bfs_pos (Nat.succ_ne_zero i')] at hz; exact (mem_sdiff.mp hz).1
          exact ball_mono hid hzBi
        have hzNotV1 : z ∉ V1 := fun hm => hnotPrev ⟨z, mem_inter.mpr ⟨hzB, hm⟩⟩
        exact mem_sdiff.mpr ⟨bfs_sub hx i hz, hzNotV1⟩
      have hle := card_le_card hsub
      rw [card_biUnion (fun i _ j _ hne => bfs_disj i j hne)] at hle
      have hge : d ≤ ∑ i ∈ range d, (bfs D N' x i).card := by
        calc d = ∑ _i ∈ range d, 1 := by rw [sum_const, card_range, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ range d, (bfs D N' x i).card :=
              sum_le_sum fun i hi =>
                card_pos.mpr (bfs_nonempty_of_le_q3 hx (by have := mem_range.mp hi; omega) ⟨v₁, hv₁Layer⟩)
      omega
  obtain ⟨_, m, hmd, wk⟩ := mem_ball.mp hv₁B
  exact ⟨v₁, (mem_filter.mp hv₁V1).1, (mem_filter.mp hv₁V1).2, m, by omega, wk⟩

/-- **3-Line Sharp Distance Bound (`|N'| ≤ q + 2`):**
When `|N'| ≤ q + 2`, `|N' \ V₁(N')| ≤ 3` and every `h ∈ N' \ V₁(N')` has `d⁺_{N'}(h) ≥ 2`, so by
`2`-cycle freeness EVERY `x ∈ N'` reaches `V₁(N')` in **`≤ 2` steps**! -/
theorem minFan3_dist_V1_le_two_of_card_le_q2 {D : CH.Digraph} {V N' T : Finset ℕ} {q x : ℕ}
    (hq3 : 3 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q 3 N' T)
    (hcard : N'.card ≤ q + 2) (hx : x ∈ N') :
    ∃ v₁ ∈ N', (outN D N' v₁).card = 1 ∧ ∃ m ≤ 2, Walk D N' x v₁ m := by
  classical
  let V1 := N'.filter (fun w => (outN D N' w).card = 1)
  let H := N' \ V1
  obtain ⟨_, hHle⟩ : q - 1 ≤ V1.card ∧ H.card ≤ 3 :=
    minFan3_V1_card_ge_of_card_le_q2 (by omega) free hfan hcard
  have hmin1 := minFan3_sinkFree (by omega) hfan
  have hfreeN' : QFree D N' q := free.mono_set hfan.1
  by_cases hxV1 : x ∈ V1
  · exact ⟨x, hx, (mem_filter.mp hxV1).2, 0, by omega, .refl x⟩
  · have hxH : x ∈ H := mem_sdiff.mpr ⟨hx, hxV1⟩
    by_cases hhit1 : (outN D N' x ∩ V1).Nonempty
    · obtain ⟨v₁, hv₁⟩ := hhit1
      obtain ⟨hv₁out, hv₁V1⟩ := mem_inter.mp hv₁
      obtain ⟨hv₁N', hxv₁⟩ := mem_outN.mp hv₁out
      exact ⟨v₁, hv₁N', (mem_filter.mp hv₁V1).2, 1, by omega, .step hv₁N' hxv₁ (.refl v₁)⟩
    · have houtH : outN D N' x ⊆ H.erase x := by
        intro y hy
        obtain ⟨hyN', hxy⟩ := mem_outN.mp hy
        have hyne : y ≠ x := fun heq => loopfree hfreeN' (by omega) hx (heq ▸ hxy)
        have hyNotV1 : y ∉ V1 := fun h => hhit1 ⟨y, mem_inter.mpr ⟨hy, h⟩⟩
        exact mem_erase.mpr ⟨hyne, mem_sdiff.mpr ⟨hyN', hyNotV1⟩⟩
      have hxdeg2 : 2 ≤ (outN D N' x).card := by
        have h1 := hmin1 x hx
        have hne1 : (outN D N' x).card ≠ 1 := fun he => hxV1 (mem_filter.mpr ⟨hx, he⟩)
        omega
      have herase_card : (H.erase x).card ≤ 2 := by rw [card_erase_of_mem hxH]; omega
      have hout_le := card_le_card houtH
      have hout_eq : outN D N' x = H.erase x := eq_of_subset_of_card_le houtH (by omega)
      have hcard2 : (H.erase x).card = 2 := by rw [← hout_eq]; omega
      obtain ⟨h1, h2, hne12, hpair⟩ := Finset.card_eq_two.mp hcard2
      have hh1_out : h1 ∈ outN D N' x := by rw [hout_eq, hpair]; exact mem_insert_self _ _
      have hh2_out : h2 ∈ outN D N' x := by rw [hout_eq, hpair]; exact mem_insert_of_mem (mem_singleton_self _)
      have hh1H : h1 ∈ H := mem_of_mem_erase (by rw [← hout_eq]; exact hh1_out)
      have hh2H : h2 ∈ H := mem_of_mem_erase (by rw [← hout_eq]; exact hh2_out)
      have hh1N' : h1 ∈ N' := (mem_sdiff.mp hh1H).1
      have hh2N' : h2 ∈ N' := (mem_sdiff.mp hh2H).1
      have hxh1 : D x h1 = true := (mem_outN.mp hh1_out).2
      have hxh2 : D x h2 = true := (mem_outN.mp hh2_out).2
      have hH_eq : H = {x, h1, h2} := by
        rw [← insert_erase hxH, hpair]
      -- By 2-cycle freeness, we cannot have both `D h1 h2 = true` and `D h2 h1 = true`.
      have hno2 : ¬ (D h1 h2 = true ∧ D h2 h1 = true) := by
        rintro ⟨h12, h21⟩
        exact hfreeN' h1 2 (by omega) (by omega) (.step hh2N' h12 (.step hh1N' h21 (.refl h1)))
      have hpick : ∃ u ∈ ({h1, h2} : Finset ℕ), D x u = true ∧ (outN D N' u ∩ V1).Nonempty := by
        by_cases h12 : D h1 h2 = true
        · have h21 : D h2 h1 ≠ true := fun h => hno2 ⟨h12, h⟩
          have h2x : D h2 x ≠ true := fun h =>
            hfreeN' x 2 (by omega) (by omega) (.step hh2N' hxh2 (.step hx h (.refl x)))
          have h2deg : 2 ≤ (outN D N' h2).card := by
            have := hmin1 h2 hh2N'
            have hne1 : (outN D N' h2).card ≠ 1 := fun he => (mem_sdiff.mp hh2H).2 (mem_filter.mpr ⟨hh2N', he⟩)
            omega
          obtain ⟨v₁, hv₁⟩ := card_pos.mp (by omega : 0 < (outN D N' h2).card)
          obtain ⟨hv₁N', hh2v₁⟩ := mem_outN.mp hv₁
          have hv₁V1 : v₁ ∈ V1 := by
            by_contra hnot
            have hv₁H : v₁ ∈ H := mem_sdiff.mpr ⟨hv₁N', hnot⟩
            rw [hH_eq] at hv₁H
            simp only [mem_insert, mem_singleton] at hv₁H
            rcases hv₁H with rfl | rfl | rfl
            · exact h2x hh2v₁
            · exact h21 hh2v₁
            · exact loopfree hfreeN' (by omega) hh2N' hh2v₁
          exact ⟨h2, mem_insert_of_mem (mem_singleton_self _), hxh2, ⟨v₁, mem_inter.mpr ⟨hv₁, hv₁V1⟩⟩⟩
        · have h1x : D h1 x ≠ true := fun h =>
            hfreeN' x 2 (by omega) (by omega) (.step hh1N' hxh1 (.step hx h (.refl x)))
          have h1deg : 2 ≤ (outN D N' h1).card := by
            have := hmin1 h1 hh1N'
            have hne1 : (outN D N' h1).card ≠ 1 := fun he => (mem_sdiff.mp hh1H).2 (mem_filter.mpr ⟨hh1N', he⟩)
            omega
          obtain ⟨v₁, hv₁⟩ := card_pos.mp (by omega : 0 < (outN D N' h1).card)
          obtain ⟨hv₁N', hh1v₁⟩ := mem_outN.mp hv₁
          have hv₁V1 : v₁ ∈ V1 := by
            by_contra hnot
            have hv₁H : v₁ ∈ H := mem_sdiff.mpr ⟨hv₁N', hnot⟩
            rw [hH_eq] at hv₁H
            simp only [mem_insert, mem_singleton] at hv₁H
            rcases hv₁H with rfl | rfl | rfl
            · exact h1x hh1v₁
            · exact loopfree hfreeN' (by omega) hh1N' hh1v₁
            · exact h12 hh1v₁
          exact ⟨h1, mem_insert_self _ _, hxh1, ⟨v₁, mem_inter.mpr ⟨hv₁, hv₁V1⟩⟩⟩
      obtain ⟨u, hu, hxu, v₁, hv₁⟩ := hpick
      have huN' : u ∈ N' := by
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      obtain ⟨hv₁out, hv₁V1⟩ := mem_inter.mp hv₁
      obtain ⟨hv₁N', huv₁⟩ := mem_outN.mp hv₁out
      exact ⟨v₁, hv₁N', (mem_filter.mp hv₁V1).2, 2, le_rfl,
        .step huN' hxu (.step hv₁N' huv₁ (.refl v₁))⟩

/-- Every `v₁ ∈ V₁(N')` of a minimal `Δ = 3` fan is complete to `T`. -/
theorem minFan3_V1_complete_T {D : CH.Digraph} {V N' T : Finset ℕ} {q v₁ : ℕ}
    (hfan : IsMinFanDelta D V q 3 N' T) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hv₁ : v₁ ∈ N') (hd1 : (outN D N' v₁).card = 1) :
    T ⊆ outN D V v₁ := by
  classical
  have hsplit : outN D V v₁ ⊆ outN D N' v₁ ∪ outN D T v₁ := by
    intro y hy
    rcases mem_union.mp (hfan.2.2.2.2.2.2.2 v₁ hv₁ hy) with hyN' | hyT
    · exact mem_union_left _ (mem_outN.mpr ⟨hyN', (mem_outN.mp hy).2⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
  have hc := (reg v₁ (hfan.1 hv₁)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
  rw [hd1] at hc
  have hTeq : outN D T v₁ = T :=
    eq_of_subset_of_card_le outN_subset (by have := hfan.2.2.2.2.2.1; omega)
  intro t ht
  rw [← hTeq] at ht
  exact mem_outN.mpr ⟨hfan.2.1 (mem_outN.mp ht).1, (mem_outN.mp ht).2⟩

/-- No walk of length `m ≤ q - 6` in `(D, V)` leads from `T` back into a minimal `Δ = 3` fan `N'`. -/
theorem minFan3_no_short_walk_T_to_N' {D : CH.Digraph} {V N' T : Finset ℕ} {q t x m : ℕ}
    (hq3 : 3 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hfan : IsMinFanDelta D V q 3 N' T) (ht : t ∈ T) (hx : x ∈ N') (hm : m + 6 ≤ q) :
    ¬ Walk D V t x m := by
  intro wk1
  obtain ⟨v₁, hv₁N', hd1, j, hj5, wk2⟩ := minFan3_dist_V1_le hq3 free hfan hx
  have hv₁t : D v₁ t = true := (mem_outN.mp (minFan3_V1_complete_T hfan reg hv₁N' hd1 ht)).2
  exact free v₁ (m + j + 1) (by omega) (by omega)
    (.step (hfan.2.1 ht) hv₁t (wk1.append (wk2.mono hfan.1)))

/-- For all `13 ≤ q`, `T₀ ⊆ T`, and `1 ≤ s ≤ q / 2 + 1`, `setBall2 D V T₀ (s - 1)` is disjoint from `N'`. -/
theorem minFan3_ball_disj {D : CH.Digraph} {V N' T T₀ : Finset ℕ} {q s : ℕ}
    (hq13 : 13 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hfan : IsMinFanDelta D V q 3 N' T) (hT₀ : T₀ ⊆ T) (hs1 : 1 ≤ s) (hsq : s ≤ q / 2 + 1) :
    Disjoint (setBall2 D V T₀ (s - 1)) N' := by
  refine disjoint_left.mpr fun x hxb hxN' => ?_
  obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk (hT₀.trans hfan.2.1) (s - 1) x hxb
  exact minFan3_no_short_walk_T_to_N' (by omega) free reg hfan (hT₀ ht) hxN' (by omega) wk

/-- **Universal `setBall2` Growth Lemma (`exists_sink`):**
If every vertex in `setBall2 D W T₀ t` (`t < m`) has at least `d` out-neighbors in `W`, then
`min (q + 1) (T₀.card + d * m) ≤ (setBall2 D W T₀ m).card`. -/
theorem setBall2_sinkFree_card_ge {D : CH.Digraph} {W T₀ : Finset ℕ} {q d : ℕ}
    (free : QFree D W q) (hT₀W : T₀ ⊆ W) (hT₀ne : T₀.Nonempty) :
    ∀ m, (∀ t < m, ∀ x ∈ setBall2 D W T₀ t, d ≤ (outN D W x).card) →
      min (q + 1) (T₀.card + d * m) ≤ (setBall2 D W T₀ m).card
  | 0, _ => by simp [setBall2]
  | m + 1, hdeg => by
      classical
      have ih := setBall2_sinkFree_card_ge free hT₀W hT₀ne m (fun t ht => hdeg t (by omega))
      by_cases hbig : q + 1 ≤ (setBall2 D W T₀ m).card
      · have hmono := card_le_card (setBall2_mono D W T₀ (Nat.le_succ m))
        exact le_trans (min_le_left _ _) (hbig.trans hmono)
      · have hBsub : setBall2 D W T₀ m ⊆ W := setBall2_sub hT₀W m
        have hBne : (setBall2 D W T₀ m).Nonempty :=
          hT₀ne.mono (setBall2_mono D W T₀ (Nat.zero_le m))
        obtain ⟨u, huB, hsink⟩ := exists_sink (free.mono_set hBsub) hBne (by omega : (setBall2 D W T₀ m).card ≤ q)
        have hdisj : Disjoint (setBall2 D W T₀ m) (outN D W u) :=
          disjoint_right.mpr fun y hy hyB => hsink y hyB (mem_outN.mp hy).2
        have hsub : setBall2 D W T₀ m ∪ outN D W u ⊆ setBall2 D W T₀ (m + 1) := by
          refine union_subset (setBall2_mono D W T₀ (Nat.le_succ m)) fun y hy => ?_
          unfold setBall2
          exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hy).1, u, huB, (mem_outN.mp hy).2⟩)
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hdisj] at hc
        have hdu := hdeg m (Nat.lt_succ_self m) u huB
        have hmul : T₀.card + d * (m + 1) = (T₀.card + d * m) + d := by ring
        rw [hmul]; omega

/-- Internal puncture lower bound inside a minimal `Δ = 3` fan `N'`. -/
theorem minFan3_internal_puncture_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q w : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q 3 N' T) (hw : w ∈ N') :
    ∀ s, 1 ≤ s → (outN D N' w).card + s - 1 ≤ q →
      (outN D N' w).card + s - 1 ≤ (puncture D N' w s).card := by
  classical
  have hfreeN' : QFree D N' q := free.mono_set hfan.1
  have hmin1 := minFan3_sinkFree (by omega) hfan
  intro s hs1
  induction s, hs1 using Nat.le_induction with
  | base =>
    intro _
    rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hfreeN' (by omega) hw]
    omega
  | succ s hs1 ih =>
    intro hcap
    have hprev := ih (by omega)
    by_cases hbig : (outN D N' w).card + s ≤ (puncture D N' w s).card
    · exact hbig.trans (card_le_card (puncture_mono (Nat.le_succ s)))
    · have hBcard : (ball D N' w s).card ≤ q := by rw [ball_card_puncture hw s]; omega
      obtain ⟨u, huB, hsink⟩ := exists_sink (hfreeN'.mono_set ball_subset) ⟨w, self_mem_ball hw⟩ hBcard
      have huN' : u ∈ N' := ball_subset huB
      obtain ⟨y, hy⟩ := card_pos.mp (hmin1 u huN')
      obtain ⟨hyN', huy⟩ := mem_outN.mp hy
      have hyNotB : y ∉ ball D N' w s := fun hm => hsink y hm huy
      have hyNext : y ∈ ball D N' w (s + 1) := by
        obtain ⟨_, l, hl, wk⟩ := mem_ball.mp huB
        exact mem_ball.mpr ⟨hyN', l + 1, by omega, wk.snoc hyN' huy⟩
      have hyNew : y ∈ puncture D N' w (s + 1) \ puncture D N' w s := by
        have hyNotW : y ≠ w := fun he => by subst he; exact hyNotB (self_mem_ball hw)
        rw [ball_eq_insert_puncture hw (s + 1), mem_insert] at hyNext
        have hyNotPs : y ∉ puncture D N' w s := fun hm =>
          hyNotB (by rw [ball_eq_insert_puncture hw s]; exact mem_insert_of_mem hm)
        exact mem_sdiff.mpr ⟨hyNext.resolve_left hyNotW, hyNotPs⟩
      have hc := card_le_card (insert_subset (mem_sdiff.mp hyNew).1 (puncture_mono (Nat.le_succ s)))
      rw [card_insert_of_notMem (mem_sdiff.mp hyNew).2] at hc
      omega

/-- A wide `4`-excess fan `(N', T)` inside `(D, V)` at `r = q + 3`:
a strongly connected `q`-free subset `N' ⊆ V` of size `|N'| = q + 4`, disjoint from `T ⊆ V`
(`|T| = q + 2`), with `outN D V z ⊆ N' ∪ T` for all `z ∈ N'`. -/
def IsWideFan4 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (N' T : Finset ℕ) : Prop :=
  N' ⊆ V ∧ T ⊆ V ∧ Disjoint N' T ∧
  N'.card = q + 4 ∧ T.card = q + 2 ∧
  (∀ x ∈ N', ∀ y ∈ N', ∃ m, Walk D N' x y m) ∧
  (∀ z ∈ N', outN D V z ⊆ N' ∪ T)

/-- Layer pair `(N, T)` contains a wide `4`-excess fan `N' ⊆ N`. -/
def HasWideFan4 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (N T : Finset ℕ) : Prop :=
  ∃ N' ⊆ N, IsWideFan4 D V q N' T

theorem wideFan4_sinkFree {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (hfan : IsWideFan4 D V q N' T) :
    ∀ z ∈ N', 1 ≤ (outN D N' z).card := by
  classical
  intro z hz
  have hne : (N'.erase z).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hz]; have := hfan.2.2.2.1; omega)
  obtain ⟨y, hy⟩ := hne
  have hyne : y ≠ z := (mem_erase.mp hy).1
  have hyN' : y ∈ N' := mem_of_mem_erase hy
  obtain ⟨m, wk⟩ := hfan.2.2.2.2.2.1 z hz y hyN'
  cases wk with
  | refl => exact absurd rfl hyne
  | @step _ b _ _ hb hzb _ =>
    exact card_pos.mpr ⟨b, mem_outN.mpr ⟨hb, hzb⟩⟩

/-- In any wide fan `N'` (`|N'| = q + 4`), `CH(q, 2)` forces `|V₁(N')| ≥ q - 3` and `|N' \ V₁(N')| ≤ 7`. -/
theorem wideFan4_V1_card_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsWideFan4 D V q N' T) :
    let V1 := N'.filter (fun w => (outN D N' w).card = 1)
    q - 3 ≤ V1.card ∧ (N' \ V1).card ≤ 7 := by
  intro V1
  have hmin1 := wideFan4_sinkFree (by omega) hfan
  have hN'ne : N'.Nonempty := card_pos.mp (by have := hfan.2.2.2.1; omega)
  have hdef := LeanCH.AboveDiagonal.deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
    (free.mono_set hfan.1) hmin1 hN'ne
  have hsum_eq : ∑ x ∈ N', (2 - (outN D N' x).card) = V1.card := by
    have hpt : ∀ x ∈ N', 2 - (outN D N' x).card = if (outN D N' x).card = 1 then 1 else 0 := by
      intro x hx; have := hmin1 x hx; split_ifs <;> omega
    rw [sum_congr rfl hpt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq] at hdef
  have hN'eq := hfan.2.2.2.1
  have hsdiff : (N' \ V1).card + V1.card = N'.card :=
    card_sdiff_add_card_eq_card (filter_subset _ N')
  exact ⟨by omega, by omega⟩

theorem wideFan4_dist_V1_le {D : CH.Digraph} {V N' T : Finset ℕ} {q x : ℕ}
    (hq4 : 4 ≤ q) (free : QFree D V q) (hfan : IsWideFan4 D V q N' T) (hx : x ∈ N') :
    ∃ v₁ ∈ N', (outN D N' v₁).card = 1 ∧ ∃ m ≤ 7, Walk D N' x v₁ m := by
  let V1 := N'.filter (fun w => (outN D N' w).card = 1)
  obtain ⟨hV1ge, hHle⟩ : q - 3 ≤ V1.card ∧ (N' \ V1).card ≤ 7 :=
    wideFan4_V1_card_ge (by omega) free hfan
  classical
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < V1.card)
  have hex : ∃ l, (ball D N' x l ∩ V1).Nonempty := by
    obtain ⟨l, wk⟩ := hfan.2.2.2.2.2.1 x hx v0 (mem_filter.mp hv0).1
    exact ⟨l, v0, mem_inter.mpr ⟨mem_ball.mpr ⟨(mem_filter.mp hv0).1, l, le_rfl, wk⟩, hv0⟩⟩
  let d := Nat.find hex
  obtain ⟨v₁, hv₁⟩ := Nat.find_spec hex
  obtain ⟨hv₁B, hv₁V1⟩ := mem_inter.mp hv₁
  have hd_le7 : d ≤ 7 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · omega
    · have hnotPrev : ¬ (ball D N' x (d - 1) ∩ V1).Nonempty := Nat.find_min hex (by omega)
      have hv₁NotPrev : v₁ ∉ ball D N' x (d - 1) := fun hm =>
        hnotPrev ⟨v₁, mem_inter.mpr ⟨hm, hv₁V1⟩⟩
      have hv₁Layer : v₁ ∈ bfs D N' x d := by
        rw [bfs_pos (by omega)]; exact mem_sdiff.mpr ⟨hv₁B, hv₁NotPrev⟩
      have hsub : (range d).biUnion (bfs D N' x) ⊆ N' \ V1 := by
        refine biUnion_subset.mpr fun i hi z hz => ?_
        have hid : i ≤ d - 1 := by have := mem_range.mp hi; omega
        have hzB : z ∈ ball D N' x (d - 1) := by
          have hzBi : z ∈ ball D N' x i := by
            cases i with
            | zero => rw [bfs_zero, mem_singleton] at hz; subst hz; exact self_mem_ball hx
            | succ i' => rw [bfs_pos (Nat.succ_ne_zero i')] at hz; exact (mem_sdiff.mp hz).1
          exact ball_mono hid hzBi
        have hzNotV1 : z ∉ V1 := fun hm => hnotPrev ⟨z, mem_inter.mpr ⟨hzB, hm⟩⟩
        exact mem_sdiff.mpr ⟨bfs_sub hx i hz, hzNotV1⟩
      have hle := card_le_card hsub
      rw [card_biUnion (fun i _ j _ hne => bfs_disj i j hne)] at hle
      have hge : d ≤ ∑ i ∈ range d, (bfs D N' x i).card := by
        calc d = ∑ _i ∈ range d, 1 := by rw [sum_const, card_range, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ range d, (bfs D N' x i).card :=
              sum_le_sum fun i hi =>
                card_pos.mpr (bfs_nonempty_of_le_q3 hx (by have := mem_range.mp hi; omega) ⟨v₁, hv₁Layer⟩)
      omega
  obtain ⟨_, m, hmd, wk⟩ := mem_ball.mp hv₁B
  exact ⟨v₁, (mem_filter.mp hv₁V1).1, (mem_filter.mp hv₁V1).2, m, by omega, wk⟩

theorem wideFan4_V1_complete_T {D : CH.Digraph} {V N' T : Finset ℕ} {q v₁ : ℕ}
    (hfan : IsWideFan4 D V q N' T) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hv₁ : v₁ ∈ N') (hd1 : (outN D N' v₁).card = 1) :
    T ⊆ outN D V v₁ := by
  classical
  have hsplit : outN D V v₁ ⊆ outN D N' v₁ ∪ outN D T v₁ := by
    intro y hy
    rcases mem_union.mp (hfan.2.2.2.2.2.2 v₁ hv₁ hy) with hyN' | hyT
    · exact mem_union_left _ (mem_outN.mpr ⟨hyN', (mem_outN.mp hy).2⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
  have hc := (reg v₁ (hfan.1 hv₁)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
  rw [hd1] at hc
  have hTeq : outN D T v₁ = T :=
    eq_of_subset_of_card_le outN_subset (by have := hfan.2.2.2.2.1; omega)
  intro t ht
  rw [← hTeq] at ht
  exact mem_outN.mpr ⟨hfan.2.1 (mem_outN.mp ht).1, (mem_outN.mp ht).2⟩

theorem wideFan4_ball_disj {D : CH.Digraph} {V N' T T₀ : Finset ℕ} {q s : ℕ}
    (hq17 : 17 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hfan : IsWideFan4 D V q N' T) (hT₀ : T₀ ⊆ T) (hs1 : 1 ≤ s) (hsq : s ≤ q / 2 + 1) :
    Disjoint (setBall2 D V T₀ (s - 1)) N' := by
  refine disjoint_left.mpr fun x hxb hxN' => ?_
  obtain ⟨t, ht, l, hl, wk1⟩ := setBall2_walk (hT₀.trans hfan.2.1) (s - 1) x hxb
  obtain ⟨v₁, hv₁N', hd1, j, hj7, wk2⟩ := wideFan4_dist_V1_le (by omega) free hfan hxN'
  have hv₁t : D v₁ t = true := (mem_outN.mp (wideFan4_V1_complete_T hfan reg hv₁N' hd1 (hT₀ ht))).2
  exact free v₁ (l + j + 1) (by omega) (by omega)
    (.step (hfan.2.1 (hT₀ ht)) hv₁t (wk1.append (wk2.mono hfan.1)))

theorem wideFan4_internal_puncture_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q w : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsWideFan4 D V q N' T) (hw : w ∈ N') :
    ∀ s, 1 ≤ s → (outN D N' w).card + s - 1 ≤ q →
      (outN D N' w).card + s - 1 ≤ (puncture D N' w s).card := by
  classical
  have hfreeN' : QFree D N' q := free.mono_set hfan.1
  have hmin1 := wideFan4_sinkFree (by omega) hfan
  intro s hs1
  induction s, hs1 using Nat.le_induction with
  | base =>
    intro _
    rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hfreeN' (by omega) hw]
    omega
  | succ s hs1 ih =>
    intro hcap
    have hprev := ih (by omega)
    by_cases hbig : (outN D N' w).card + s ≤ (puncture D N' w s).card
    · exact hbig.trans (card_le_card (puncture_mono (Nat.le_succ s)))
    · have hBcard : (ball D N' w s).card ≤ q := by rw [ball_card_puncture hw s]; omega
      obtain ⟨u, huB, hsink⟩ := exists_sink (hfreeN'.mono_set ball_subset) ⟨w, self_mem_ball hw⟩ hBcard
      have huN' : u ∈ N' := ball_subset huB
      obtain ⟨y, hy⟩ := card_pos.mp (hmin1 u huN')
      obtain ⟨hyN', huy⟩ := mem_outN.mp hy
      have hyNotB : y ∉ ball D N' w s := fun hm => hsink y hm huy
      have hyNext : y ∈ ball D N' w (s + 1) := by
        obtain ⟨_, l, hl, wk⟩ := mem_ball.mp huB
        exact mem_ball.mpr ⟨hyN', l + 1, by omega, wk.snoc hyN' huy⟩
      have hyNew : y ∈ puncture D N' w (s + 1) \ puncture D N' w s := by
        have hyNotW : y ≠ w := fun he => by subst he; exact hyNotB (self_mem_ball hw)
        rw [ball_eq_insert_puncture hw (s + 1), mem_insert] at hyNext
        have hyNotPs : y ∉ puncture D N' w s := fun hm =>
          hyNotB (by rw [ball_eq_insert_puncture hw s]; exact mem_insert_of_mem hm)
        exact mem_sdiff.mpr ⟨hyNext.resolve_left hyNotW, hyNotPs⟩
      have hc := card_le_card (insert_subset (mem_sdiff.mp hyNew).1 (puncture_mono (Nat.le_succ s)))
      rw [card_insert_of_notMem (mem_sdiff.mp hyNew).2] at hc
      omega

/-- Clean layer-disjointness between `IsWideFan4` and `IsMinFanDelta` inside `L ⊆ V`. -/
theorem wideFan4_disjoint_minFan3 {D : CH.Digraph} {V L T N4 N3 : Finset ℕ} {q : ℕ}
    (hLV : L ⊆ V) (hN4L : N4 ⊆ L) (hN3L : N3 ⊆ L) (hLT : Disjoint L T)
    (hwide : IsWideFan4 D V q N4 T) (hmin : IsMinFanDelta D V q 3 N3 T) :
    Disjoint N4 N3 := by
  refine disjoint_left.mpr fun x hx4 hx3 => ?_
  have hsub34 : N3 ⊆ N4 := by
    intro y hy
    obtain ⟨m, wk⟩ := hmin.2.2.2.2.2.2.1 x hx3 y hy
    have hstep : ∀ {k a b}, a ∈ N4 → Walk D N3 a b k → b ∈ N4 := by
      intro k a b ha wk'
      induction wk' with
      | refl => exact ha
      | @step a u b _ hu hau _ ih =>
        have huV : u ∈ V := hLV (hN3L hu)
        have hu4 : u ∈ N4 := by
          rcases mem_union.mp (hwide.2.2.2.2.2.2 a ha (mem_outN.mpr ⟨huV, hau⟩)) with h | h
          · exact h
          · exact (disjoint_left.mp hLT (hN3L hu) h).elim
        exact ih hu4
    exact hstep hx4 wk
  have hsub43 : N4 ⊆ N3 := by
    intro y hy
    obtain ⟨m, wk⟩ := hwide.2.2.2.2.2.1 x hx4 y hy
    have hstep : ∀ {k a b}, a ∈ N3 → Walk D N4 a b k → b ∈ N3 := by
      intro k a b ha wk'
      induction wk' with
      | refl => exact ha
      | @step a u b _ hu hau _ ih =>
        have huV : u ∈ V := hLV (hN4L hu)
        have hu3 : u ∈ N3 := by
          rcases mem_union.mp (hmin.2.2.2.2.2.2.2 a ha (mem_outN.mpr ⟨huV, hau⟩)) with h | h
          · exact h
          · exact (disjoint_left.mp hLT (hN4L hu) h).elim
        exact ih hu3
    exact hstep hx3 wk
  have heq : N4 = N3 := Subset.antisymm hsub43 hsub34
  have hc4 := hwide.2.2.2.1
  have hc3 := hmin.2.2.2.2.1
  rw [heq] at hc4; omega

/-- Direct `Δ = 3` specialization of `rootStratDelta_floor` + `subdiag_pLin_collar_floor_70` for ALL `77 ≤ q`! -/
theorem rootStratQ3_floor_ge_77 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift : ℕ}
    (hq77 : 77 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 + 1 → 1 ≤ j → j ≤ q / 2 + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : q + 3 - shift ≤ (L 1).card)
    (hL12 : 2 * (q + 3) - shift - layerFanDeltaCount D V q 3 L 2 ≤ ((Icc 1 2).biUnion L).card) :
    ∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
      (q + 3) * s - shift - layerFanDeltaCount D V q 3 L s ≤ ((Icc 1 s).biUnion L).card := by
  have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
    have hqZ : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
    set v : ℤ := (q : ℤ) - 77
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hid : (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 =
        v ^ 3 + 161 * v ^ 2 + 6587 * v + 8533 := by dsimp only [v]; ring
    have hpos : (0 : ℤ) < (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 := by rw [hid]; positivity
    exact_mod_cast (show 70 * ((q : ℤ) + 3) ^ 2 < (q : ℤ) ^ 3 by linarith)
  have hlow_raw := subdiag_pLin_collar_floor_70 (q := q) (r := q + 3)
    (by omega) (by omega) hwedge free reg
  have hlow : ∀ v ∈ V, ∀ s, s ≤ q / 2 → pLinC (q + 3) 1 s ≤ (puncture D V v s).card := by
    intro v hv s hs
    cases s with
    | zero => simp [pLinC_zero]
    | succ s' =>
      have h := hlow_raw (s' + 1) (by omega) (by omega) v hv
      unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
      exact h
  exact rootStratDelta_floor (Δ := 3) (by omega) (by omega) (by omega) free reg hshift hlow
    sub disj stepL hL1 hL12

/-- Universal 2-layer base bound `hL12` for ANY `Δ = 3` layer system with `shift ≤ 3` and
`|L 1| = q + 3 - shift`. -/
theorem seedLayer_hL12_q3 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q shift : ℕ}
    (hq4 : 4 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hL1V : L 1 ⊆ V) (hL2V : L 2 ⊆ V) (hdisj12 : Disjoint (L 1) (L 2))
    (hcl1 : ∀ z ∈ L 1, outN D V z ⊆ L 1 ∪ L 2)
    (hL1card : (L 1).card = q + 3 - shift) :
    2 * (q + 3) - shift - layerFanDeltaCount D V q 3 L 2 ≤ ((Icc 1 2).biUnion L).card := by
  have hIcc2 : Icc 1 2 = {1, 2} := by decide
  have hcard12 : ((Icc 1 2).biUnion L).card = (L 1).card + (L 2).card := by
    rw [hIcc2, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj12]
  rw [hcard12]
  by_cases hL2big : q + 3 ≤ (L 2).card
  · omega
  · by_cases hsink : ∃ t0 ∈ L 1, (outN D (L 1) t0).card = 0
    · obtain ⟨t0, ht0, ht0_sink⟩ := hsink
      have hsub2 : outN D V t0 ⊆ L 2 := fun y hy => by
        rcases mem_union.mp (hcl1 t0 ht0 hy) with hy1 | hy2
        · have : y ∈ outN D (L 1) t0 := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
          have := card_pos.mpr ⟨y, this⟩; omega
        · exact hy2
      have := (reg t0 (hL1V ht0)).ge.trans (card_le_card hsub2); omega
    · have hnosink : ∀ t ∈ L 1, 1 ≤ (outN D (L 1) t).card := fun t ht => by
        by_contra h0; exact hsink ⟨t, ht, by omega⟩
      have hL1gtq : q < (L 1).card := by
        by_contra hle
        obtain ⟨t0, ht0, hsk⟩ := exists_sink (free.mono_set hL1V)
          (card_pos.mp (by omega : 0 < (L 1).card)) (by omega : (L 1).card ≤ q)
        obtain ⟨y, hy⟩ := card_pos.mp (hnosink t0 ht0)
        exact hsk y (mem_outN.mp hy).1 (mem_outN.mp hy).2
      have hmf : HasMinFanDelta D V q 3 (L 1) (L 2) :=
        exists_minFanDelta_of_closed_sinkFree (by omega) (by omega) free hL1V hL2V hdisj12
          (card_pos.mp (by omega)) (by omega) (by omega) hnosink hcl1
          (fun z hz => (reg z (hL1V hz)).ge)
      obtain ⟨N', _, hN'fan⟩ := hmf
      have hL2eq : (L 2).card = q + 2 := by have := hN'fan.2.2.2.2.2.1; omega
      have hfc2 := layerFanDeltaCount_succ_of_fan D V q 3 L (s := 1) le_rfl ⟨N', ‹_›, hN'fan⟩
      rw [layerFanDeltaCount_one, Nat.zero_add] at hfc2
      rw [hfc2, hL1card, hL2eq]; omega

/-! ### 2. No-WideFan4 Peeling, Shared `SuperRelV` Certificates, & `strict_layer_exactness` -/

private def triBudgetQ3 (q m : ℕ) : ℕ :=
  (m - q) * (m - q + 1) / 2

private theorem triBudgetQ3_mono {q m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    triBudgetQ3 q m₁ ≤ triBudgetQ3 q m₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private theorem triBudgetQ3_step {q m : ℕ} (hqm : q < m) :
    triBudgetQ3 q (m - 1) + (m - q) = triBudgetQ3 q m := by
  unfold triBudgetQ3
  set j := m - q
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have hm1 : m - 1 - q = j - 1 := by dsimp only [j]; omega
  rw [hm1, show j - 1 + 1 = j by omega]
  have hid : (j - 1) * j + 2 * j = j * (j + 1) := by
    cases j with
    | zero => omega
    | succ j' => simp only [Nat.add_sub_cancel]; ring
  rw [← hid, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Sharp Sink-SCC greedy peeling at `Δ = 3` under `¬ HasMinFanDelta` AND `¬ HasWideFan4`:
at `loss = 0` and `N.card ≤ q + 4`, total retained cross-arc budget is at most `10`
(`triBudgetQ3 q (q + 4) = 4 * 5 / 2 = 10`). For `(N.card - 1) / q ≤ loss`, delegates to
`closed_shell_retained_budget_le_sq`. -/
theorem closed_shell_retained_budget_of_no_wideFan4
    {D : CH.Digraph} {V U N T : Finset ℕ} {q d h loss : ℕ}
    (free : QFree D V q) (hq4 : 4 ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V) (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 3 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 3 ≤ (outN D V z).card)
    (noMinFan : ¬ HasMinFanDelta D V q 3 N T)
    (noWideFan : ¬ HasWideFan4 D V q N T)
    (nq : N.card ≤ q * q) (hsize : h ≤ N.card) (width : N.card - h + d ≤ q + 3)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ q + 4))
    (d1 : 1 ≤ d) (short : T.card + loss < q + 3) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) +
          (if loss = 0 ∧ q < N.card then 10
           else peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  have hsafe_branch : (N.card - 1) / q ≤ loss →
      ∃ S ⊆ N, S.card = h ∧
        (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
        (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
          U.card + h + h * (d - (loss + 1)) +
            (if loss = 0 ∧ q < N.card then 10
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
      have hTle : T.card ≤ q + 2 := by omega
      have hgreedy : ∀ i ≤ N.card,
          ∃ S ⊆ N, S.card = i ∧
            (∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card) ∧
            (∑ z ∈ S, (outN D (N \ S) z).card) ≤ triBudgetQ3 q N.card - triBudgetQ3 q (N.card - i) := by
        intro i
        induction i with
        | zero =>
          intro _
          refine ⟨∅, empty_subset N, card_empty, fun _ hm => absurd hm (notMem_empty _), ?_⟩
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
          let fam := M.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, outN D M z ⊆ A)
          have hMfam : M ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hMne, fun _ _ => outN_subset⟩
          obtain ⟨K, hKfam, hKmin⟩ := exists_min_image fam Finset.card ⟨M, hMfam⟩
          obtain ⟨hKpow, hKne, hKcl⟩ := mem_filter.mp hKfam
          have hKsub : K ⊆ M := mem_powerset.mp hKpow
          have hKV : K ⊆ V := hKsub.trans hMV
          have hKcard_le : K.card ≤ M.card := card_le_card hKsub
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
              exact ⟨w, hwM, hw_to_US, by rw [hrem0]; exact Nat.zero_le _⟩
            · have hKgtq : q < K.card := by omega
              have hMgtq : q < M.card := by omega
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
              have hex_esc : ∃ w ∈ K, 1 ≤ (outN D (U ∪ S) w).card := by
                by_contra! hall0
                have hKout : ∀ z ∈ K, outN D V z ⊆ K ∪ T := by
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
                have hTcard : T.card = q + 2 := by
                  have hex1 : ∃ z0 ∈ K, (outN D K z0).card ≤ 1 := by
                    by_contra! hall2
                    have hbig := above_diagonal_all (q := q) (r := 2) (by omega) D K hKne
                      (fun v hv => Nat.succ_le_of_lt (hall2 v hv)) (free.mono_set hKV)
                    omega
                  obtain ⟨z0, hz0, hz0_le1⟩ := hex1
                  have hsplit : outN D V z0 ⊆ outN D K z0 ∪ T := fun y hy => by
                    rcases mem_union.mp (hKout z0 hz0 hy) with hyK | hyT
                    · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
                    · exact mem_union_right _ hyT
                  have hc := (degN z0 (hMsub (hKsub hz0))).trans ((card_le_card hsplit).trans (card_union_le _ _))
                  omega
                by_cases hKle3 : K.card ≤ q + 3
                · exact noMinFan ⟨K, hKsub.trans hMsub, hKV, tv, nt.mono_left (hKsub.trans hMsub),
                    by omega, hKle3, hTcard, hKsc, hKout⟩
                · have hKeq4 : K.card = q + 4 := by omega
                  exact noWideFan ⟨K, hKsub.trans hMsub, hKV, tv, nt.mono_left (hKsub.trans hMsub),
                    hKeq4, hTcard, hKsc, hKout⟩
              obtain ⟨w, hwK, hw_esc⟩ := hex_esc
              have hwM : w ∈ M := hKsub hwK
              have hdegK : (outN D K w).card ≤ K.card - q :=
                sc_qfree_outdeg_le_delta (by omega) (free.mono_set hKV) (by omega) (by omega) hKsc hwK
              have hsubK : outN D (M.erase w) w ⊆ outN D K w := fun y hy =>
                mem_outN.mpr ⟨hKcl w hwK (mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1,
                  (mem_outN.mp hy).2⟩), (mem_outN.mp hy).2⟩
              have hrem : (outN D (M.erase w) w).card ≤ M.card - q :=
                (card_le_card hsubK).trans (hdegK.trans (by omega))
              exact ⟨w, hwM, hw_esc, by rw [ite_eq_left hMgtq]; exact hrem⟩
          obtain ⟨w, hwM, hw_to_US, hrem⟩ := hstep
          have hwN : w ∈ N := (mem_sdiff.mp hwM).1
          have hwNotS : w ∉ S := (mem_sdiff.mp hwM).2
          let S' := insert w S
          have hS'N : S' ⊆ N := insert_subset hwN hSN
          have hS'card : S'.card = i + 1 := by dsimp only [S']; rw [card_insert_of_notMem hwNotS, hScard]
          have hS'pos : ∀ z ∈ S', 1 ≤ (outN D (U ∪ S') z).card := by
            intro z hz
            have hsub : outN D (U ∪ S) z ⊆ outN D (U ∪ S') z := fun y hy =>
              mem_outN.mpr ⟨by
                rcases mem_union.mp (mem_outN.mp hy).1 with hyU | hyS
                · exact mem_union_left _ hyU
                · exact mem_union_right _ (mem_insert_of_mem hyS), (mem_outN.mp hy).2⟩
            rcases mem_insert.mp hz with rfl | hzS
            · exact hw_to_US.trans (card_le_card hsub)
            · exact (hSpos z hzS).trans (card_le_card hsub)
          have hdiff_eq : N \ S' = M.erase w := by
            ext y; simp only [S', M, mem_sdiff, mem_insert, mem_erase]
            exact ⟨fun ⟨h1, h2⟩ => ⟨fun he => h2 (Or.inl he), h1, fun hs => h2 (Or.inr hs)⟩,
              fun ⟨hne, h1, hns⟩ => ⟨h1, fun h => h.elim hne hns⟩⟩
          have hsum_le : ∑ z ∈ S', (outN D (N \ S') z).card ≤
              triBudgetQ3 q N.card - triBudgetQ3 q (N.card - (i + 1)) := by
            rw [show S' = insert w S from rfl, sum_insert hwNotS, hdiff_eq]
            have hmonoS : ∑ z ∈ S, (outN D (M.erase w) z).card ≤ ∑ z ∈ S, (outN D M z).card :=
              sum_le_sum fun z _ => card_le_card fun y hy =>
                mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            have hstep_tri : triBudgetQ3 q (N.card - (i + 1)) + (if q < M.card then M.card - q else 0) =
                triBudgetQ3 q (N.card - i) := by
              by_cases hMgtq : q < M.card
              · rw [ite_eq_left hMgtq]
                have hst := triBudgetQ3_step (q := q) (m := M.card) hMgtq
                rw [show N.card - (i + 1) = M.card - 1 by omega, show N.card - i = M.card by omega]
                exact hst
              · rw [ite_eq_right hMgtq, Nat.add_zero]
                unfold triBudgetQ3
                have h1 : N.card - (i + 1) - q = 0 := by omega
                have h2 : N.card - i - q = 0 := by omega
                rw [h1, h2]
            have htri_le : triBudgetQ3 q (N.card - i) ≤ triBudgetQ3 q N.card :=
              triBudgetQ3_mono (by omega)
            have hScross' : ∑ z ∈ S, (outN D M z).card ≤
                triBudgetQ3 q N.card - triBudgetQ3 q (N.card - i) := hScross
            omega
          exact ⟨S', hS'N, hS'card, hS'pos, hsum_le⟩
      obtain ⟨S, hSN, hScard, hSpos, hScross⟩ := hgreedy h hsize
      have hUS_pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
        intro v hv
        rcases mem_union.mp hv with hvU | hvS
        · have hsplit : outN D V v ⊆ outN D (U ∪ S) v ∪ (N \ S) := by
            intro y hy
            rcases mem_union.mp (closedU v hvU hy) with hyU | hyN
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩)
            · by_cases hyS : y ∈ S
              · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hyN, hyS⟩)
          have hc := (degU v hvU).trans ((card_le_card hsplit).trans (card_union_le _ _))
          have hNS : (N \ S).card = N.card - h := by
            rw [← hScard]; exact Nat.eq_sub_of_add_eq (card_sdiff_add_card_eq_card hSN)
          omega
        · exact hSpos v hvS
      have hU_zero : ∀ v ∈ U, d - (outN D (U ∪ S) v).card = 0 := by
        intro v hvU
        have hsplit : outN D V v ⊆ outN D (U ∪ S) v ∪ (N \ S) := by
          intro y hy
          rcases mem_union.mp (closedU v hvU hy) with hyU | hyN
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩)
          · by_cases hyS : y ∈ S
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hyN, hyS⟩)
        have hc := (degU v hvU).trans ((card_le_card hsplit).trans (card_union_le _ _))
        have hNS : (N \ S).card = N.card - h := by
          rw [← hScard]; exact Nat.eq_sub_of_add_eq (card_sdiff_add_card_eq_card hSN)
        omega
      have hS_pt : ∀ z ∈ S, d - (outN D (U ∪ S) z).card ≤ (d - 1) + (outN D (N \ S) z).card := by
        intro z hzS
        have h1 := hSpos z hzS
        omega
      have hUS_disj : Disjoint U S := un.mono_right hSN
      have hUS_card : (U ∪ S).card = U.card + h := by
        rw [card_union_of_disjoint hUS_disj, hScard]
      have hsum_def : ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤ h * (d - 1) + 10 := by
        rw [sum_union hUS_disj, sum_eq_zero hU_zero, Nat.zero_add]
        have h1 := sum_le_sum hS_pt
        rw [sum_add_distrib, sum_const, hScard, smul_eq_mul] at h1
        have htri_le : triBudgetQ3 q N.card ≤ 10 := by
          calc triBudgetQ3 q N.card ≤ triBudgetQ3 q (q + 4) := triBudgetQ3_mono hNle
            _ = 10 := by unfold triBudgetQ3; rw [Nat.add_sub_cancel_left]
        omega
      refine ⟨S, hSN, hScard, hUS_pos, ?_⟩
      rw [ite_eq_left ⟨rfl, hqN⟩, hUS_card, Nat.zero_add]
      omega

/-- Exact deficiency completion bill for `Δ = 3` under `¬ HasMinFanDelta ∧ ¬ HasWideFan4`. -/
def billQ3 (q loss nCard d : ℕ) : ℕ :=
  let h := max 1 (nCard + d - (q + 3))
  h + h * (d - (loss + 1)) +
    (if loss = 0 ∧ q < nCard then 10
     else peelCap q nCard - peelCap q (nCard - h))

/-- Single-radius DP floor under `¬ HasMinFanDelta ∧ ¬ HasWideFan4` at `Δ = 3`. -/
def deltaQ3R (q k R nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoSubdiag q (q + 3) d R P (k - j) - billQ3 q loss nCard d

/-- Symmetric two-radius `SuperRelV` lower bound at `Δ = 3` with single auxiliary degree `d`. -/
def gSuperQ3 (q k b nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  max (ellTrue (q + 3) k (q - b) nCard loss P j) (deltaQ3R q k (q - b) nCard loss d P j) +
  max (ellTrue (q + 3) k b nCard loss P j) (deltaQ3R q k b nCard loss d P j)

theorem gSuperQ3_antitone_j {q k b nCard loss d : ℕ} {P : ℕ → ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ q + 3)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gSuperQ3 q k b nCard loss d P j₂ ≤ gSuperQ3 q k b nCard loss d P j₁ := by
  unfold gSuperQ3 deltaQ3R
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle)
      (Nat.sub_le_sub_right (dpMonoSubdiag_mono_t _ _ _ _ _ (by omega)) _))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle)
      (Nat.sub_le_sub_right (dpMonoSubdiag_mono_t _ _ _ _ _ (by omega)) _))

private theorem walk_in_layers_q3 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      have ⟨hx, hw⟩ := walk_in_layers_q3 stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_q3 {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      exact .step hvU hvy (walk_into_US_q3 stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_q3 {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_q3 he harc w)

private theorem proj_walk_q3 {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_q3 hp harc w)

/-- Symmetric `SuperRelV` double counting at `Δ = 3` under `¬ HasMinFanDelta ∧ ¬ HasWideFan4`. -/
theorem closed_layer_super_relV_sum_q3_noWideFan4 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b loss d : ℕ} {P : ℕ → ℕ}
    (free : QFree D V q) (hq4 : 4 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (hd2 : 2 ≤ d) (hdq : d ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 3 ≤ (outN D V v).card)
    (noMinFan : ¬ HasMinFanDelta D V q 3 (L (k + 1)) (L (k + 2)))
    (noWideFan : ¬ HasWideFan4 D V q (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 3)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + 4)) :
    ∑ j ∈ Icc 1 k, (L j).card * gSuperQ3 q k b (L (k + 1)).card loss d P j ≤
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
      ellTrue (q + 3) k R N.card loss P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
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
      have hx_in := (walk_in_layers_q3 stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
    unfold ellTrue
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]
      exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]; dsimp only
      have hv0 : P t ≤ (U.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro hle
        have hsub : puncture D V z (t + 1) \ N ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hx_in := (walk_in_layers_q3 stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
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
      have hv2 : t + 2 ≤ R → P (t + 2) + loss + 1 - (q + 3) - N.card ≤
          (U.filter (fun x => RelV D V R z x)).card := by
        intro hle
        have hsub : puncture D V z (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hx_in := (walk_in_layers_q3 stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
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
  have houtR_delta : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      deltaQ3R q k R N.card loss d P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq
    let h := max 1 (N.card + d - (q + 3))
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_of_no_wideFan4 (U := U) (N := N) (T := T)
        (q := q) (d := d) (h := h) (loss := loss) free hq4
        hNV hTV hUN hNT hclosedU hclosedN
        (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noMinFan noWideFan
        nq hdh (by dsimp only [h]; omega) hsafe_or (by omega) short
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billQ3 q loss N.card d := by
      dsimp only [billQ3, h] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card ≤ q + 3 - d := by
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
        have ⟨hw_in, hwkU⟩ := walk_in_layers_q3 stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_q3 heMem hFarc_e hwkUS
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
    have hjump : t + 1 ≤ R → P (t + 1) + d - (q + 3) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hfit
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hmem := (walk_in_layers_q3 stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hmem
          by_cases hak : a ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hwa⟩)
          · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from haeq ▸ hwa
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_q3 stepL hj1 (by omega) hz_in hwUS hwk
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_q3 heMem hFarc_e hwkUS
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
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg hPmono (by omega : d ≤ q + 3) hpref hjump hd2 hdq (by omega)
    let eU := U.image eMap
    have heU_sub : eU ⊆ Uc := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      exact heMem w (mem_union_left _ hw)
    have hproj_sub : (puncture F Uc (eMap z) R ∩ eU) ⊆ (U.filter (fun x => RelV D V R z x)).image eMap := by
      intro x hx
      obtain ⟨hxp, hxeU⟩ := mem_inter.mp hx
      obtain ⟨w, hwU, rfl⟩ := mem_image.mp hxeU
      obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hxp
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hwk := proj_walk_q3 hpV hFarc (bfs_depth m (eMap w) hwm)
      rw [hpe, hpe] at hwk
      have hne : z ≠ w := fun heq => root_not_mem_puncture (heq ▸ hxp)
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hwU, hne, m, by omega, hwk⟩, rfl⟩
    have hc_inter := card_le_card hproj_sub
    rw [card_image_of_injective _ heInj] at hc_inter
    have hc_union := card_union_add_card_inter (puncture F Uc (eMap z) R) eU
    have hU_card_e : eU.card = U.card := card_image_of_injective U heInj
    have hunion_sub : puncture F Uc (eMap z) R ∪ eU ⊆ Uc :=
      union_subset (fun x hx => puncture_sub hez hx) heU_sub
    have hunion_card := card_le_card hunion_sub
    unfold deltaQ3R; dsimp only [t] at hdp; omega
  have hrel_disj : ∀ z ∈ U, Disjoint (U.filter (fun x => RelV D V b x z))
      (U.filter (fun x => RelV D V (q - b) z x)) := by
    intro z hz
    refine disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨hxz, m1, hm1, w1⟩ := (mem_filter.mp h1).2
    obtain ⟨_, m2, hm2, w2⟩ := (mem_filter.mp h2).2
    have hm1_pos : 1 ≤ m1 := by cases w1 with | refl => exact (hxz rfl).elim | step _ _ _ => omega
    exact free z (m2 + m1) (by omega) (by omega) (w2.append w1)
  have hrel_sum_le : ∑ z ∈ U, ((U.filter (fun x => RelV D V b x z)).card +
      (U.filter (fun x => RelV D V (q - b) z x)).card) ≤ U.card * (U.card - 1) := by
    calc ∑ z ∈ U, ((U.filter (fun x => RelV D V b x z)).card +
            (U.filter (fun x => RelV D V (q - b) z x)).card)
        ≤ ∑ _z ∈ U, (U.card - 1) := sum_le_sum fun z hz => by
            have hunion : U.filter (fun x => RelV D V b x z) ∪ U.filter (fun x => RelV D V (q - b) z x) ⊆
                U.erase z := by
              intro x hx
              rcases mem_union.mp hx with h1 | h2
              · exact mem_erase.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).1⟩
              · exact mem_erase.mpr ⟨(mem_filter.mp h2).2.1.symm, (mem_filter.mp h2).1⟩
            have hc := card_le_card hunion
            rw [card_union_of_disjoint (hrel_disj z hz), card_erase_of_mem hz] at hc
            exact hc
      _ = U.card * (U.card - 1) := by rw [sum_const, smul_eq_mul]
  have hswap : ∑ z ∈ U, (U.filter (fun x => RelV D V b x z)).card =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card := by
    have h1 : ∀ z ∈ U, (U.filter (fun x => RelV D V b x z)).card =
        ∑ x ∈ U, if RelV D V b x z then 1 else 0 := fun z _ => by rw [card_filter]
    have h2 : ∀ z ∈ U, (U.filter (fun x => RelV D V b z x)).card =
        ∑ x ∈ U, if RelV D V b z x then 1 else 0 := fun z _ => by rw [card_filter]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
  have hsym_le : ∑ z ∈ U, ((U.filter (fun x => RelV D V (q - b) z x)).card +
      (U.filter (fun x => RelV D V b z x)).card) ≤ U.card * (U.card - 1) := by
    rw [sum_add_distrib, ← hswap, ← sum_add_distrib]
    have hcomm : ∀ z ∈ U, (U.filter (fun x => RelV D V (q - b) z x)).card +
        (U.filter (fun x => RelV D V b x z)).card =
        (U.filter (fun x => RelV D V b x z)).card +
        (U.filter (fun x => RelV D V (q - b) z x)).card := fun _ _ => Nat.add_comm _ _
    rw [sum_congr rfl hcomm]; exact hrel_sum_le
  have hdisj_Icc : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  calc ∑ j ∈ Icc 1 k, (L j).card * gSuperQ3 q k b N.card loss d P j
      = ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, gSuperQ3 q k b N.card loss d P j :=
          sum_congr rfl fun j _ => by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun x => RelV D V (q - b) z x)).card +
          (U.filter (fun x => RelV D V b z x)).card) :=
          sum_le_sum fun j hj => sum_le_sum fun z hz => by
            unfold gSuperQ3
            have hqb_e := houtR_ell (q - b) (by omega) (by omega) j hj z hz
            have hqb_d := houtR_delta (q - b) (by omega) (by omega) j hj z hz
            have hb_e  := houtR_ell b hb1 hbq j hj z hz
            have hb_d  := houtR_delta b hb1 hbq j hj z hz
            exact Nat.add_le_add (max_le hqb_e hqb_d) (max_le hb_e hb_d)
    _ = ∑ z ∈ U, ((U.filter (fun x => RelV D V (q - b) z x)).card +
          (U.filter (fun x => RelV D V b z x)).card) :=
          (sum_biUnion hdisj_Icc).symm
    _ ≤ U.card * (U.card - 1) := hsym_le

/-- Low-depth closed-layer kill at `Δ = 3` under `¬ HasMinFanDelta ∧ ¬ HasWideFan4`. -/
theorem low_depth_q3_noWideFan4_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss dL : ℕ}
    (free : QFree D V q) (hq4 : 4 ≤ q) (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 3 ≤ (outN D V v).card)
    (noMinFan : ¬ HasMinFanDelta D V q 3 (L (k + 1)) (L (k + 2)))
    (noWideFan : ¬ HasWideFan4 D V q (L (k + 1)) (L (k + 2)))
    (hdL1 : 1 ≤ dL) (hdLq : dL ≤ q)
    (hNpos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + 4))
    (hbud : ((Icc 1 k).biUnion L).card + billQ3 q loss (L (k + 1)).card dL ≤ q * dL) :
    q + 3 ≤ (L (k + 2)).card + loss := by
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
  let h := max 1 (N.card + dL - (q + 3))
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget_of_no_wideFan4
    (U := U) (N := N) (T := T) (q := q) (d := dL) (h := h) (loss := loss)
    free hq4 hNV hTV hUN hNT hclosedU hclosedN
    (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noMinFan noWideFan
    nq hdh (by dsimp only [h]; omega) hsafe_or hdL1 hshort
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  obtain ⟨F, Uc, eMap, _, hFfree, hFdeg, hUcsz, _, heMem, _, _, _⟩ :=
    exists_deficiency_completion_proj (d := dL) (free.mono_set hUSV) hpos
  obtain ⟨s0, hs0⟩ := card_pos.mp (by dsimp only [h] at sc; omega : 0 < S.card)
  have hbig := above_diagonal_all (q := q) (r := dL) hdLq F Uc ⟨eMap s0, heMem s0 (mem_union_right _ hs0)⟩
    hFdeg hFfree
  dsimp only [billQ3, h, U, N] at hbud hcost hUcsz
  omega

/-! #### Pure-`ℤ` Summation & Shared `q = 12 * u + rem` `SuperRelV` Certificates -/

private theorem sum_range_linear_q3 (n : ℕ) :
    2 * ∑ t ∈ range n, (t : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private theorem sum_range_sq_q3 (n : ℕ) :
    6 * ∑ t ∈ range n, ((t : ℤ) ^ 2) = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private theorem sum_Ico_phi8s_q3 {s1 rp b8 X1 Y1 : ℤ} {m1 m2 : ℕ} {g : ℕ → ℤ}
    (hm : m1 ≤ m2)
    (hpt : ∀ t ∈ Ico m1 m2,
      b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * s1 ^ 2 * rp * (t : ℤ) ≤ 8 * s1 ^ 2 * g t) :
    6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
      3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
      Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
        (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)) ≤
      48 * s1 ^ 2 * ∑ t ∈ Ico m1 m2, g t := by
  have hs := sum_le_sum hpt
  rw [← mul_sum] at hs
  have h1 : ∀ t ∈ Ico m1 m2,
      b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * s1 ^ 2 * rp * (t : ℤ) =
        (b8 - X1 ^ 2) + (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * (t : ℤ) - Y1 ^ 2 * (t : ℤ) ^ 2 :=
    fun _ _ => by ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul,
      ← mul_sum, ← mul_sum] at hs
  have hlin1 := sum_range_linear_q3 m1
  have hlin2 := sum_range_linear_q3 m2
  have hsq1 := sum_range_sq_q3 m1
  have hsq2 := sum_range_sq_q3 m2
  have hIco_lin : ∑ t ∈ Ico m1 m2, (t : ℤ) = (∑ t ∈ range m2, (t : ℤ)) - ∑ t ∈ range m1, (t : ℤ) := by
    have := sum_range_add_sum_Ico (fun t : ℕ => (t : ℤ)) hm; linarith
  have hIco_sq : ∑ t ∈ Ico m1 m2, (t : ℤ) ^ 2 = (∑ t ∈ range m2, (t : ℤ) ^ 2) - ∑ t ∈ range m1, (t : ℤ) ^ 2 := by
    have := sum_range_add_sum_Ico (fun t : ℕ => (t : ℤ) ^ 2) hm; linarith
  have hsub_cast : ((m2 - m1 : ℕ) : ℤ) = (m2 : ℤ) - (m1 : ℤ) := Nat.cast_sub hm
  rw [hsub_cast, hIco_lin, hIco_sq] at hs
  have hmul6 := mul_le_mul_of_nonneg_left hs (by omega : (0 : ℤ) ≤ 6)
  linear_combination hmul6 - 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * (hlin2 - hlin1) +
    Y1 ^ 2 * (hsq2 - hsq1)

/-- Peak-bound helper for `u = q / 12`, `m₂ = 2 * u`:
`(r * (q - 5) + 1) ^ 2 ≤ 4 * (2 * (q + 2) * (2 * u) - 1) * r ^ 2` for ALL odd `q ≥ 77`. -/
private theorem q3_peak_bound_u {q : ℕ} (hq77 : 77 ≤ q) (hodd : q % 2 = 1) :
    let u := q / 12
    let r : ℤ := ((q + 3 : ℕ) : ℤ)
    (r * ((q : ℤ) - 5) + 1) ^ 2 ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 := by
  intro u r
  have hrem : q % 12 = 1 ∨ q % 12 = 3 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 9 ∨ q % 12 = 11 := by omega
  rcases hrem with hr | hr | hr | hr | hr | hr
  · set v : ℤ := (u : ℤ) - 7
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 7) + 1 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 7 := by dsimp only [v]; ring
    have hid : 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 =
        6912 * v ^ 4 + 218880 * v ^ 3 + 2575776 * v ^ 2 + 13369152 * v + 25850879 := by
      dsimp only [r]; push_cast; rw [hqZ, huZ]; ring
    have hpos : (0 : ℤ) ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 := by
      rw [hid]; positivity
    linarith
  · set v : ℤ := (u : ℤ) - 7
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 7) + 3 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 7 := by dsimp only [v]; ring
    have hid : 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 =
        6912 * v ^ 4 + 218880 * v ^ 3 + 2583072 * v ^ 2 + 13474272 * v + 26229239 := by
      dsimp only [r]; push_cast; rw [hqZ, huZ]; ring
    have hpos : (0 : ℤ) ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 := by
      rw [hid]; positivity
    linarith
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 5 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    have hid : 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 =
        6912 * v ^ 4 + 191232 * v ^ 3 + 1972896 * v ^ 2 + 8999872 * v + 15322879 := by
      dsimp only [r]; push_cast; rw [hqZ, huZ]; ring
    have hpos : (0 : ℤ) ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 := by
      rw [hid]; positivity
    linarith
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 7 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    have hid : 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 =
        6912 * v ^ 4 + 191232 * v ^ 3 + 1975584 * v ^ 2 + 9033312 * v + 15426167 := by
      dsimp only [r]; push_cast; rw [hqZ, huZ]; ring
    have hpos : (0 : ℤ) ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 := by
      rw [hid]; positivity
    linarith
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 9 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    have hid : 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 =
        6912 * v ^ 4 + 191232 * v ^ 3 + 1975968 * v ^ 2 + 9035904 * v + 15425759 := by
      dsimp only [r]; push_cast; rw [hqZ, huZ]; ring
    have hpos : (0 : ℤ) ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 := by
      rw [hid]; positivity
    linarith
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 11 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    have hid : 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 =
        6912 * v ^ 4 + 191232 * v ^ 3 + 1974048 * v ^ 2 + 9006112 * v + 15311095 := by
      dsimp only [r]; push_cast; rw [hqZ, huZ]; ring
    have hpos : (0 : ℤ) ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * r ^ 2 - (r * ((q : ℤ) - 5) + 1) ^ 2 := by
      rw [hid]; positivity
    linarith

set_option maxHeartbeats 800000 in
/-- Pure-`ℤ` residue-mod-12 polynomial positivity core for `q3_pair_sum_cert_u`. -/
private theorem q3_pair_sum_poly_strict {q : ℕ} (hq77 : 77 ≤ q) (hodd : q % 2 = 1) :
    let u := q / 12
    let d := 3 * u
    let s := d - 1
    let m1 := u - 1
    let m2 := 2 * u
    let r : ℤ := ((q + 3 : ℕ) : ℤ)
    let rp : ℤ := ((q + 2 : ℕ) : ℤ)
    let X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
    let Y1 : ℤ := 2 * (rp - (s : ℤ))
    let b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) - (s : ℤ) ^ 2
    48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 5) * (2 * r + (q : ℤ) - 5) + 4 * r ^ 2) <
      4 * rp * (48 * (s : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s : ℤ) - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) -
          (s : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
        (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
          Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
            (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) := by
  intro u d s m1 m2 r rp X1 Y1 b8
  have hu6 : 6 ≤ u := by dsimp only [u]; omega
  have hrem : q % 12 = 1 ∨ q % 12 = 3 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 9 ∨ q % 12 = 11 := by omega
  have hm1Z : (m1 : ℤ) = (u : ℤ) - 1 := by dsimp only [m1]; omega
  have hm2Z : (m2 : ℤ) = 2 * (u : ℤ) := by dsimp only [m2]; push_cast; ring
  have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
  have hsZ : (s : ℤ) = 3 * (u : ℤ) - 1 := by dsimp only [s, d]; omega
  have hrZ : r = (q : ℤ) + 3 := by dsimp only [r]; push_cast; ring
  have hrpZ : rp = (q : ℤ) + 2 := by dsimp only [rp]; push_cast; ring
  dsimp only [b8, X1, Y1]
  rw [hm1Z, hm2Z, hdZ, hsZ, hrZ, hrpZ]
  rcases hrem with hr | hr | hr | hr | hr | hr
  · set v : ℤ := (u : ℤ) - 7
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 7) + 1 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 7 := by dsimp only [v]; ring
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 16750368 * v ^ 5 + 243314688 * v ^ 4 +
        1805824032 * v ^ 3 + 7038103776 * v ^ 2 + 12865706256 * v + 7025053824 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 7
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 7) + 3 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 7 := by dsimp only [v]; ring
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 17073504 * v ^ 5 + 253256544 * v ^ 4 +
        1925983872 * v ^ 3 + 7746851616 * v ^ 2 + 14885500080 * v + 9210332544 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 5 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 14597280 * v ^ 5 + 183294624 * v ^ 4 +
        1159477216 * v ^ 3 + 3738868032 * v ^ 2 + 5186451728 * v + 1157285520 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 7 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 14920416 * v ^ 5 + 191782848 * v ^ 4 +
        1246084416 * v ^ 3 + 4162440480 * v ^ 2 + 6155376912 * v + 1941266160 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 9 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 15243552 * v ^ 5 + 200352096 * v ^ 4 +
        1334182752 * v ^ 3 + 4595349696 * v ^ 2 + 7145294544 * v + 2732092560 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 11 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 15566688 * v ^ 5 + 209002368 * v ^ 4 +
        1423771840 * v ^ 3 + 5037525408 * v ^ 2 + 8155433168 * v + 3527565552 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)

set_option maxHeartbeats 800000 in
/-- **Shared `SuperRelV` Pair-Sum Certificate (`u = q / 12`, `d = 3 * u`, `m₁ = u - 1`, `m₂ = 2 * u`):**
Proves `4 * ((q + 2) * ∑ t ∈ range (2 * u), g t) > (q + 3) * (q - 5) * (2 * (q + 3) + q - 5) + 4 * (q + 3) ^ 2`
for ALL odd `q ≥ 77`. Used simultaneously by `excess_drop_step_contra` (Cases A & B1) AND Pillar 2! -/
theorem q3_pair_sum_cert_u {q : ℕ} {g : ℕ → ℤ} (hq77 : 77 ≤ q) (hodd : q % 2 = 1)
    (hg : ∀ t < 2 * (q / 12),
      ((dpMonoSubdiag q (q + 3) (3 * (q / 12)) (q - q / 2) (pLinC (q + 3) 1) t : ℤ) +
        (dpMonoSubdiag q (q + 3) (3 * (q / 12)) (q / 2) (pLinC (q + 3) 1) t : ℤ)) -
        2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
        2 * (((3 * (q / 12) : ℕ) : ℤ) * (((3 * (q / 12) : ℕ) : ℤ) + 1) + 10) ≤ g t) :
    ((q + 3 : ℕ) : ℤ) * ((q : ℤ) - 5) * (2 * ((q + 3 : ℕ) : ℤ) + (q : ℤ) - 5) +
      4 * ((q + 3 : ℕ) : ℤ) ^ 2 <
      4 * (((q + 2 : ℕ) : ℤ) * ∑ t ∈ range (2 * (q / 12)), g t) := by
  set u := q / 12
  set d := 3 * u
  set s := d - 1
  set m1 := u - 1
  set m2 := 2 * u
  set b := q / 2
  set a := q - b
  set r : ℤ := ((q + 3 : ℕ) : ℤ)
  set rp : ℤ := ((q + 2 : ℕ) : ℤ)
  have hu6 : 6 ≤ u := by dsimp only [u]; omega
  have hd18 : 18 ≤ d := by dsimp only [d]; omega
  have hs17 : 17 ≤ s := by dsimp only [s]; omega
  have hm1_le_m2 : m1 ≤ m2 := by dsimp only [m1, m2]; omega
  have hbillZ : ((d : ℤ) * ((d : ℤ) + 1) + 10) = ((3 * u : ℕ) : ℤ) * (((3 * u : ℕ) : ℤ) + 1) + 10 := rfl
  -- Stage 1 lower bound on `[0, m1)`:
  have hS1 : ∀ t < m1,
      ((q : ℤ) * (s : ℤ) - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10) - 2 * (s : ℤ) * (t : ℤ)) ≤ g t := by
    intro t ht
    have hcap : (q + 3 - 1) * t + d + (a - (t + 1)) * (d - 1) + (d - 1 - 1) * d ≤ q * d := by
      have hta : t + 1 ≤ a := by dsimp only [a, b, m1]; omega
      zify [show 1 ≤ q + 3 by omega, hta, show 1 ≤ d by omega, show 1 ≤ d - 1 by omega]
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) := by dsimp only [u]; omega
      have hqh : (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
      have haZ : 2 * (a : ℤ) = (q : ℤ) + 1 := by dsimp only [a, b]; omega
      have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
      have htZ : (t : ℤ) ≤ (u : ℤ) - 2 := by dsimp only [m1] at ht; omega
      nlinarith
    have hdp := dpMonoSubdiag_pLinC_pair_stage1 (q := q) (r := q + 3) (c := 1) (d := d)
      (a := a) (b := b) (t := t) (by omega) (by omega) (by omega) (by dsimp only [a, b]; omega)
      (by dsimp only [a, b]; omega) (by dsimp only [b, m1]; omega) hcap
    have hgt := hg t (by omega)
    have hsub : ((q + 3 - 1 : ℕ) : ℤ) = rp := by dsimp only [rp]; omega
    have hsZ : ((d - 1 : ℕ) : ℤ) = (s : ℤ) := rfl
    have hqcast : ((q * (d - 1) + 2 * 1 : ℕ) : ℤ) = (q : ℤ) * (s : ℤ) + 2 := by
      push_cast; rw [hsZ]
    rw [hsub, hsZ, hqcast] at hdp
    dsimp only [d, b, a, rp] at hdp hgt ⊢
    linarith
  have hsum1 : 48 * (s : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s : ℤ) - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) -
        (s : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) ≤
      48 * (s : ℤ) ^ 2 * ∑ t ∈ range m1, g t := by
    have h1 := sum_le_sum fun t ht => hS1 t (mem_range.mp ht)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h1
    have hlin := sum_range_linear_q3 m1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 48 * (s : ℤ) ^ 2)
    linear_combination hmul + 48 * (s : ℤ) ^ 2 * (s : ℤ) * hlin
  -- `Φ`-parabola lower bound on `[m1, m2)` with `D_xy = s`, `X_n = 2*s^2 + (4 - q)*s + 2*(q - 1)*d`, `Y_n = 2*(rp - s)`:
  set X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
  set Y1 : ℤ := 2 * (rp - (s : ℤ))
  set b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) - (s : ℤ) ^ 2
  have hS2 : ∀ t ∈ Ico m1 m2,
      b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) ≤ 8 * (s : ℤ) ^ 2 * g t := by
    intro t ht
    have htm2 : t < m2 := (mem_Ico.mp ht).2
    have hq_u : 12 * u ≤ q ∧ q ≤ 12 * u + 11 := by dsimp only [u]; omega
    have hM0_le : (q + 3 - 1) * t + d ≤ q * d := by
      zify [show 1 ≤ q + 3 by omega]
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
      have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
      have htZ : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
      nlinarith
    have hcap_s : (d - 1) * d ≤ q * d - ((q + 3 - 1) * t + d) := by
      have htot : (d - 1) * d + ((q + 3 - 1) * t + d) ≤ q * d := by
        zify [show 1 ≤ d by omega, show 1 ≤ q + 3 by omega]
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
        have htZ : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
        nlinarith
      omega
    have hAa_nn : (0 : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * (((d - 1 : ℕ) : ℤ) + 2 - (a : ℤ)) +
        ((q - 1 : ℕ) : ℤ) * (d : ℤ) - (((q + 3 - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ)) * (t : ℤ) := by
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      have hrp1 : ((q + 3 - 1 : ℕ) : ℤ) = (q : ℤ) + 2 := by omega
      have ha_le : (a : ℤ) ≤ 6 * (u : ℤ) + 6 := by dsimp only [a, b]; omega
      have ht_le : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
      have hq_lo : 12 * (u : ℤ) ≤ (q : ℤ) := by omega
      have hq_hi : (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by omega
      have hd_eq : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
      rw [hq1, hd1, hrp1]; nlinarith
    have hX_ub : (2 * (s : ℤ)) * (2 * ((d - 1 : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((d - 1 : ℕ) : ℤ) +
        2 * ((q - 1 : ℕ) : ℤ) * (d : ℤ)) ≤ 2 * ((d - 1 : ℕ) : ℤ) * X1 := by
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hs_eq : ((d - 1 : ℕ) : ℤ) = (s : ℤ) := rfl
      rw [hq1, hs_eq]
    have hY_lb : Y1 * ((d - 1 : ℕ) : ℤ) ≤ (2 * (s : ℤ)) * (((q + 3 - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ)) := by
      have hs_eq : ((d - 1 : ℕ) : ℤ) = (s : ℤ) := rfl
      have hrp1 : ((q + 3 - 1 : ℕ) : ℤ) = rp := by dsimp only [rp]; omega
      rw [hs_eq, hrp1]; dsimp only [Y1]; exact le_of_eq (by ring)
    have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := q + 3) (c := 1) (d := d)
      (a := a) (b := b) (t := t) (X_n := X1) (Y_n := Y1) (D_xy := 2 * (s : ℤ))
      (by omega) (by omega) (by omega) (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega)
      (by dsimp only [a, b]; omega) (by dsimp only [b, m2] at htm2 ⊢; omega)
      hM0_le hcap_s (by omega) hAa_nn hX_ub hY_lb
    have hgt := hg t htm2
    have hmul := mul_le_mul_of_nonneg_left hgt (by positivity : (0 : ℤ) ≤ 8 * (s : ℤ) ^ 2)
    set Sdp : ℤ := (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t : ℤ) +
      (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)
    have hdp4 : 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) - (X1 - Y1 * (t : ℤ)) ^ 2 - (s : ℤ) ^ 2 ≤
        8 * (s : ℤ) ^ 2 * Sdp := by
      have hid1 : 8 * (2 * (s : ℤ)) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) - 4 * (X1 - Y1 * (t : ℤ)) ^ 2 -
          (2 * (s : ℤ)) ^ 2 =
          4 * (8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) - (X1 - Y1 * (t : ℤ)) ^ 2 - (s : ℤ) ^ 2) := by ring
      have hid2 : 8 * (2 * (s : ℤ)) ^ 2 * Sdp = 4 * (8 * (s : ℤ) ^ 2 * Sdp) := by ring
      dsimp only [Sdp] at hid2 ⊢; linarith
    have hid_g : 8 * (s : ℤ) ^ 2 * (Sdp - 2 * rp * (t : ℤ) - 2 - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) =
        8 * (s : ℤ) ^ 2 * Sdp - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) -
          8 * (s : ℤ) ^ 2 * (2 + 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) := by ring
    have hid_b8 : b8 = 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) -
        8 * (s : ℤ) ^ 2 * (2 + 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) - (s : ℤ) ^ 2 := by
      dsimp only [b8]; ring
    dsimp only [Sdp, d, a, b, rp] at hmul hid_g ⊢
    linarith
  have hsum2 := sum_Ico_phi8s_q3 hm1_le_m2 hS2
  have hsplit : (∑ t ∈ range m1, g t) + (∑ t ∈ Ico m1 m2, g t) = ∑ t ∈ range m2, g t :=
    sum_range_add_sum_Ico g hm1_le_m2
  have hsum_tot :
      48 * (s : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s : ℤ) - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) -
          (s : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
        (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
          Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
            (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1))) ≤
      48 * (s : ℤ) ^ 2 * ∑ t ∈ range m2, g t := by
    have := add_le_add hsum1 hsum2
    rw [← mul_add, hsplit] at this
    exact this
  have hmul_rp := mul_le_mul_of_nonneg_left hsum_tot (by positivity : (0 : ℤ) ≤ 4 * rp)
  set Lpoly : ℤ := 4 * rp * (48 * (s : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s : ℤ) - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10)) -
          (s : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
        (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
          Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
            (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1))))
  set Rpoly : ℤ := 48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 5) * (2 * r + (q : ℤ) - 5) + 4 * r ^ 2)
  have hstrict : Rpoly < Lpoly := q3_pair_sum_poly_strict hq77 hodd
  have hmul_lt : 48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 5) * (2 * r + (q : ℤ) - 5) + 4 * r ^ 2) <
      48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by
    have hid : 4 * rp * (48 * (s : ℤ) ^ 2 * ∑ t ∈ range m2, g t) =
        48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by ring
    dsimp only [Lpoly, Rpoly] at hstrict; linarith
  exact lt_of_mul_lt_mul_left hmul_lt (by positivity : (0 : ℤ) ≤ 48 * (s : ℤ) ^ 2)

set_option maxHeartbeats 800000 in
/-- Pure-`ℤ` residue-mod-12 polynomial positivity core for `q3_caseC_phi_cert_u`. -/
private theorem q3_caseC_phi_poly_strict {q d : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (hdlo : 3 * (q / 12) ≤ d) (hdhi : d ≤ q / 2) :
    let u := q / 12
    let s := d - 1
    let m2 := 2 * u
    let r : ℤ := ((q + 3 : ℕ) : ℤ)
    let rp : ℤ := ((q + 2 : ℕ) : ℤ)
    let X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
    let Y1 : ℤ := 2 * (rp - (s : ℤ))
    let billC : ℤ := 3 * (d : ℤ) + 3 * (u : ℤ) + 14
    let b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * billC) - (s : ℤ) ^ 2
    48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 5) * (2 * r + (q : ℤ) - 5 + 4 * (s : ℤ)) + 4 * (s : ℤ) * (d : ℤ)) <
      4 * rp * (6 * (m2 : ℤ) * (b8 - X1 ^ 2) +
        3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1)) -
        Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1))) := by
  intro u s m2 r rp X1 Y1 billC b8
  have hu6 : 6 ≤ u := by dsimp only [u]; omega
  set y : ℤ := (d : ℤ) - 3 * (u : ℤ)
  have hy0 : 0 ≤ y := by dsimp only [y]; omega
  have hdZ : (d : ℤ) = 3 * (u : ℤ) + y := by dsimp only [y]; ring
  have hsZ : (s : ℤ) = 3 * (u : ℤ) + y - 1 := by dsimp only [s, y]; omega
  have hm2Z : (m2 : ℤ) = 2 * (u : ℤ) := by dsimp only [m2]; push_cast; ring
  have hrZ : r = (q : ℤ) + 3 := by dsimp only [r]; push_cast; ring
  have hrpZ : rp = (q : ℤ) + 2 := by dsimp only [rp]; push_cast; ring
  have hrem : q % 12 = 1 ∨ q % 12 = 3 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 9 ∨ q % 12 = 11 := by omega
  dsimp only [b8, billC, X1, Y1]
  rw [hdZ, hsZ, hm2Z, hrZ, hrpZ]
  rcases hrem with hr | hr | hr | hr | hr | hr
  · set v : ℤ := (u : ℤ) - 7
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 7) + 1 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 7 := by dsimp only [v]; ring
    set z : ℤ := 3 * (v + 7) - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 44656704 * v ^ 5 + 694900608 * v ^ 4 + 5684124576 * v ^ 3 +
          25670145792 * v ^ 2 + 60306040320 * v + 56993261472) +
        (1257984 * v ^ 5 + 40290432 * v ^ 4 + 511586688 * v ^ 3 + 3213170112 * v ^ 2 +
          9957476832 * v + 12136849440) * y +
        (411648 * v ^ 4 + 10781184 * v ^ 3 + 105240576 * v ^ 2 + 453351264 * v + 726243168) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 888768 * v ^ 2 + 6001344 * v + 13478592) +
        y ^ 3 * (2304 * v ^ 2 + 32832 * v + 117120) * z := by positivity
    dsimp only [z] at hpos
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 7
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 7) + 3 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 7 := by dsimp only [v]; ring
    set z : ℤ := 3 * (v + 7) + 1 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 45074880 * v ^ 5 + 707533056 * v ^ 4 + 5833289376 * v ^ 3 +
          26523099456 * v ^ 2 + 62631612672 * v + 59338844640) +
        (1257984 * v ^ 5 + 40747392 * v ^ 4 + 522915072 * v ^ 3 + 3316731840 * v ^ 2 +
          10369116192 * v + 12732267360) * y +
        (411648 * v ^ 4 + 10932736 * v ^ 3 + 108157440 * v ^ 2 + 471869408 * v + 764931168) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 907584 * v ^ 2 + 6258048 * v + 14352576) +
        y ^ 3 * (2304 * v ^ 2 + 33216 * v + 119808) * z := by positivity
    dsimp only [z] at hpos
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 5 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    set z : ℤ := 3 * (v + 6) + 2 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 38401344 * v ^ 5 + 510492480 * v ^ 4 + 3534040736 * v ^ 3 +
          13316268576 * v ^ 2 + 25488619168 * v + 18764289600) +
        (1257984 * v ^ 5 + 34914432 * v ^ 4 + 382079104 * v ^ 3 + 2053122624 * v ^ 2 +
          5387468384 * v + 5474462208) * y +
        (411648 * v ^ 4 + 9437696 * v ^ 3 + 80314368 * v ^ 2 + 300052192 * v + 414041856) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 795072 * v ^ 2 + 4797120 * v + 9615936) +
        y ^ 3 * (2304 * v ^ 2 + 28992 * v + 91200) * z := by positivity
    dsimp only [z] at hpos
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 7 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    set z : ℤ := 3 * (v + 6) + 3 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 38819520 * v ^ 5 + 521160000 * v ^ 4 + 3638766240 * v ^ 3 +
          13800745056 * v ^ 2 + 26498867616 * v + 19431949248) +
        (1257984 * v ^ 5 + 35371392 * v ^ 4 + 391726080 * v ^ 3 + 2127262656 * v ^ 2 +
          5630229792 * v + 5753546880) * y +
        (411648 * v ^ 4 + 9589248 * v ^ 3 + 82822656 * v ^ 2 + 313602912 * v + 437773440) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 813888 * v ^ 2 + 5023872 * v + 10295040) +
        y ^ 3 * (2304 * v ^ 2 + 29376 * v + 93504) * z := by positivity
    dsimp only [z] at hpos
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 9 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    set z : ℤ := 3 * (v + 6) + 4 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 39237696 * v ^ 5 + 531890496 * v ^ 4 + 3744438048 * v ^ 3 +
          14288671392 * v ^ 2 + 27502773024 * v + 20060119872) +
        (1257984 * v ^ 5 + 35828352 * v ^ 4 + 401446272 * v ^ 3 + 2202306624 * v ^ 2 +
          5875876320 * v + 6033255168) * y +
        (411648 * v ^ 4 + 9740800 * v ^ 3 + 85353984 * v ^ 2 + 327356000 * v + 461872128) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 832704 * v ^ 2 + 5254464 * v + 10995648) +
        y ^ 3 * (2304 * v ^ 2 + 29760 * v + 95808) * z := by positivity
    dsimp only [z] at hpos
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · set v : ℤ := (u : ℤ) - 6
    have hv : 0 ≤ v := by dsimp only [v, u]; omega
    have hqZ : (q : ℤ) = 12 * (v + 6) + 11 := by dsimp only [v, u]; omega
    have huZ : (u : ℤ) = v + 6 := by dsimp only [v]; ring
    set z : ℤ := 3 * (v + 6) + 5 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ, huZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 39655872 * v ^ 5 + 542683968 * v ^ 4 + 3851050784 * v ^ 3 +
          14779879392 * v ^ 2 + 28498930720 * v + 20645260224) +
        (1257984 * v ^ 5 + 36285312 * v ^ 4 + 411239680 * v ^ 3 + 2278249920 * v ^ 2 +
          6124301984 * v + 6313130880) * y +
        (411648 * v ^ 4 + 9892352 * v ^ 3 + 87908352 * v ^ 2 + 341309152 * v + 486317184) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 851520 * v ^ 2 + 5488896 * v + 11717760) +
        y ^ 3 * (2304 * v ^ 2 + 30144 * v + 98112) * z := by positivity
    dsimp only [z] at hpos
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)

set_option maxHeartbeats 800000 in
/-- **Case-C Pure-`Φ` Pair-Sum Certificate (`3 * u ≤ d ≤ q / 2`, `m₂ = 2 * u`):**
Proves `4 * ((q + 2) * ∑ t ∈ range (2 * u), g t) > (q + 3) * (q - 5) * (2 * (q + 3) + q - 5 + 4 * (d - 1)) + 4 * (d - 1) * d`
for ALL odd `q ≥ 77` and ALL `3 * (q / 12) ≤ d ≤ q / 2`. -/
private theorem q3_caseC_phi_cert_u {q d : ℕ} {g : ℕ → ℤ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (hdlo : 3 * (q / 12) ≤ d) (hdhi : d ≤ q / 2)
    (hg : ∀ t < 2 * (q / 12),
      ((dpMonoSubdiag q (q + 3) d (q - q / 2) (pLinC (q + 3) 1) t : ℤ) +
        (dpMonoSubdiag q (q + 3) d (q / 2) (pLinC (q + 3) 1) t : ℤ)) -
        2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
        2 * (3 * (d : ℤ) + 3 * ((q / 12 : ℕ) : ℤ) + 14) ≤ g t) :
    ((q + 3 : ℕ) : ℤ) * ((q : ℤ) - 5) * (2 * ((q + 3 : ℕ) : ℤ) + (q : ℤ) - 5 + 4 * ((d - 1 : ℕ) : ℤ)) +
      4 * ((d - 1 : ℕ) : ℤ) * (d : ℤ) <
      4 * (((q + 2 : ℕ) : ℤ) * ∑ t ∈ range (2 * (q / 12)), g t) := by
  set u := q / 12
  set s := d - 1
  set m2 := 2 * u
  set b := q / 2
  set a := q - b
  set r : ℤ := ((q + 3 : ℕ) : ℤ)
  set rp : ℤ := ((q + 2 : ℕ) : ℤ)
  have hu6 : 6 ≤ u := by dsimp only [u]; omega
  have hd18 : 18 ≤ d := by omega
  have hs17 : 17 ≤ s := by dsimp only [s]; omega
  set X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
  set Y1 : ℤ := 2 * (rp - (s : ℤ))
  set billC : ℤ := 3 * (d : ℤ) + 3 * (u : ℤ) + 14
  set b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * billC) - (s : ℤ) ^ 2
  have hS2 : ∀ t ∈ Ico 0 m2,
      b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) ≤ 8 * (s : ℤ) ^ 2 * g t := by
    intro t ht
    have htm2 : t < m2 := (mem_Ico.mp ht).2
    have hcap_tot : (q + 2) * t + d + (d - 1) * d ≤ q * d := by
      have h1 : (q + 2) * t ≤ (q + 2) * (2 * u - 1) := Nat.mul_le_mul_left _ (by dsimp only [m2] at htm2; omega)
      have h2 : d + (d - 1) * d = d * d := by
        cases d with
        | zero => omega
        | succ d' => simp only [Nat.add_sub_cancel]; ring
      have h3 : (q + 2) * (2 * u - 1) ≤ d * (q - d) := by
        -- Concave quadratic `d * (q - d)` on `[3 * u, q / 2]` attains its minimum at `d = 3 * u`!
        have hq_u : 12 * u ≤ q ∧ q ≤ 12 * u + 11 := by dsimp only [u]; omega
        have hd_min : (3 * u) * (q - 3 * u) ≤ d * (q - d) := by
          zify [show 3 * u ≤ q by omega, show d ≤ q by omega]
          have h1z : (3 * (u : ℤ)) ≤ (d : ℤ) := by exact_mod_cast hdlo
          have h2z : 2 * (d : ℤ) ≤ (q : ℤ) := by omega
          nlinarith
        have hbase : (q + 2) * (2 * u - 1) ≤ (3 * u) * (q - 3 * u) := by
          zify [show 1 ≤ 2 * u by omega, show 3 * u ≤ q by omega]
          have hql : 12 * (u : ℤ) ≤ (q : ℤ) := by omega
          have hqh : (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by omega
          nlinarith
        exact hbase.trans hd_min
      have hqd : d * d + d * (q - d) = q * d := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega : d ≤ q), Nat.mul_comm]
      omega
    have hM0_le : (q + 3 - 1) * t + d ≤ q * d := by
      have : q + 3 - 1 = q + 2 := by omega
      rw [this]; omega
    have hcap_s : (d - 1) * d ≤ q * d - ((q + 3 - 1) * t + d) := by
      have : q + 3 - 1 = q + 2 := by omega
      rw [this]; omega
    have hAa_nn : (0 : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * (((d - 1 : ℕ) : ℤ) + 2 - (a : ℤ)) +
        ((q - 1 : ℕ) : ℤ) * (d : ℤ) - (((q + 3 - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ)) * (t : ℤ) := by
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      have hrp1 : ((q + 3 - 1 : ℕ) : ℤ) = (q : ℤ) + 2 := by omega
      have ha_le : (a : ℤ) = ((q : ℤ) + 1) / 2 ∨ 2 * (a : ℤ) = (q : ℤ) + 1 := by
        right; dsimp only [a, b]; omega
      have ha2 : 2 * (a : ℤ) = (q : ℤ) + 1 := by dsimp only [a, b]; omega
      have ht_le : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) := by dsimp only [u]; omega
      have hqh : (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
      have hdloZ : 3 * (u : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdlo
      have hdhiZ : 2 * (d : ℤ) ≤ (q : ℤ) := by omega
      rw [hq1, hd1, hrp1]
      -- Multiply by 2 to eliminate `a`:
      have h2pos : 0 ≤ 2 * (((d : ℤ) - 1) * ((d : ℤ) + 1 - (a : ℤ)) + ((q : ℤ) - 1) * (d : ℤ) -
          (((q : ℤ) + 2) - ((d : ℤ) - 1)) * (t : ℤ)) := by
        have hstep : 2 * (((d : ℤ) - 1) * ((d : ℤ) + 1 - (a : ℤ)) + ((q : ℤ) - 1) * (d : ℤ) -
              (((q : ℤ) + 2) - ((d : ℤ) - 1)) * (t : ℤ)) =
            2 * (d : ℤ) ^ 2 + ((q : ℤ) - 3) * (d : ℤ) + ((q : ℤ) - 1) -
              2 * ((q : ℤ) - (d : ℤ) + 3) * (t : ℤ) := by
          linear_combination -((d : ℤ) - 1) * ha2
        rw [hstep]
        have ht_bound : 2 * ((q : ℤ) - (d : ℤ) + 3) * (t : ℤ) ≤
            2 * ((q : ℤ) - (d : ℤ) + 3) * (2 * (u : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left ht_le (by linarith)
        have hu6Z : (6 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu6
        nlinarith only [ht_bound, hql, hqh, hdloZ, hdhiZ, hu6Z]
      linarith
    have hX_ub : (2 * (s : ℤ)) * (2 * ((d - 1 : ℕ) : ℤ) ^ 2 + (4 - (q : ℤ)) * ((d - 1 : ℕ) : ℤ) +
        2 * ((q - 1 : ℕ) : ℤ) * (d : ℤ)) ≤ 2 * ((d - 1 : ℕ) : ℤ) * X1 := by
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hs_eq : ((d - 1 : ℕ) : ℤ) = (s : ℤ) := rfl
      rw [hq1, hs_eq]
    have hY_lb : Y1 * ((d - 1 : ℕ) : ℤ) ≤ (2 * (s : ℤ)) * (((q + 3 - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ)) := by
      have hs_eq : ((d - 1 : ℕ) : ℤ) = (s : ℤ) := rfl
      have hrp1 : ((q + 3 - 1 : ℕ) : ℤ) = rp := by dsimp only [rp]; omega
      rw [hs_eq, hrp1]; dsimp only [Y1]; exact le_of_eq (by ring)
    have hdp := dpMonoSubdiag_pLinC_pair_phi (q := q) (r := q + 3) (c := 1) (d := d)
      (a := a) (b := b) (t := t) (X_n := X1) (Y_n := Y1) (D_xy := 2 * (s : ℤ))
      (by omega) (by omega) (by omega) (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega)
      (by dsimp only [a, b]; omega) (by dsimp only [b, m2] at htm2 ⊢; omega)
      hM0_le hcap_s (by omega) hAa_nn hX_ub hY_lb
    have hgt := hg t htm2
    have hmul := mul_le_mul_of_nonneg_left hgt (by positivity : (0 : ℤ) ≤ 8 * (s : ℤ) ^ 2)
    set Sdp : ℤ := (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t : ℤ) +
      (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)
    have hdp4 : 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) - (X1 - Y1 * (t : ℤ)) ^ 2 - (s : ℤ) ^ 2 ≤
        8 * (s : ℤ) ^ 2 * Sdp := by
      have hid1 : 8 * (2 * (s : ℤ)) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) - 4 * (X1 - Y1 * (t : ℤ)) ^ 2 -
          (2 * (s : ℤ)) ^ 2 =
          4 * (8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) - (X1 - Y1 * (t : ℤ)) ^ 2 - (s : ℤ) ^ 2) := by ring
      have hid2 : 8 * (2 * (s : ℤ)) ^ 2 * Sdp = 4 * (8 * (s : ℤ) ^ 2 * Sdp) := by ring
      dsimp only [Sdp] at hid2 ⊢; linarith
    have hid_g : 8 * (s : ℤ) ^ 2 * (Sdp - 2 * rp * (t : ℤ) - 2 - 2 * billC) =
        8 * (s : ℤ) ^ 2 * Sdp - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) -
          8 * (s : ℤ) ^ 2 * (2 + 2 * billC) := by ring
    have hid_b8 : b8 = 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) -
        8 * (s : ℤ) ^ 2 * (2 + 2 * billC) - (s : ℤ) ^ 2 := by dsimp only [b8]; ring
    dsimp only [Sdp, billC, a, b, rp, u] at hmul hid_g ⊢
    linarith
  have hsum2 := sum_Ico_phi8s_q3 (Nat.zero_le m2) hS2
  rw [Nat.Ico_zero_eq_range] at hsum2
  have hsum2' : 6 * (m2 : ℤ) * (b8 - X1 ^ 2) +
      3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1)) -
      Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1)) ≤
      48 * (s : ℤ) ^ 2 * ∑ t ∈ range m2, g t := by simpa using hsum2
  have hmul_rp := mul_le_mul_of_nonneg_left hsum2' (by positivity : (0 : ℤ) ≤ 4 * rp)
  set Lpoly : ℤ := 4 * rp * (6 * (m2 : ℤ) * (b8 - X1 ^ 2) +
    3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1)) -
    Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1)))
  set Rpoly : ℤ := 48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 5) * (2 * r + (q : ℤ) - 5 + 4 * (s : ℤ)) + 4 * (s : ℤ) * (d : ℤ))
  have hstrict : Rpoly < Lpoly := q3_caseC_phi_poly_strict hq77 hodd hdlo hdhi
  have hmul_lt : 48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 5) * (2 * r + (q : ℤ) - 5 + 4 * (s : ℤ)) + 4 * (s : ℤ) * (d : ℤ)) <
      48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by
    have hid : 4 * rp * (48 * (s : ℤ) ^ 2 * ∑ t ∈ range m2, g t) =
        48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by ring
    dsimp only [Lpoly, Rpoly] at hstrict; linarith
  exact lt_of_mul_lt_mul_left hmul_lt (by positivity : (0 : ℤ) ≤ 48 * (s : ℤ) ^ 2)

/-- **Abel Lower-Bound Helper (`2 * u < k`):**
Rewrites `∑ j ∈ Icc 1 k, (L j).card * g j` using Abel summation against the antitone floor
`P_root j = if j = 0 then 0 else (q + 3) * j - shift - fc j`, giving `rp * ∑ t ∈ range m2, (g (k - t) - base t)`
whenever `m2 < k` (so `k - t ≥ 2`, avoiding `j = 1`)! -/
private theorem abel_superQ3_master {L : ℕ → Finset ℕ} {q k shift dTop nCard e x m2 : ℕ}
    {fc : ℕ → ℕ} {g : ℕ → ℕ}
    (hq4 : 4 ≤ q) (hk1 : 1 ≤ k) (hshift : shift ≤ 3) (hdTop : dTop ≤ 1) (hm2k : m2 < k)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j))
    (hfc_mono : ∀ j, j < k → fc j ≤ fc (j + 1))
    (hfc_step : ∀ j, j < k → fc (j + 1) ≤ fc j + 1)
    (hfc_pred : ∀ j, fc j ≤ j - 1)
    (hS_lo : ∀ j, 1 ≤ j → j ≤ k → (q + 3) * j - shift - fc j ≤ ((Icc 1 j).biUnion L).card)
    (hSk_eq : ((Icc 1 k).biUnion L).card = ((q + 3) * k - shift - fc k) + x)
    (hNx : nCard + x = (q + 3 - dTop) + e)
    (hg_anti : ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ≤ k → g j₂ ≤ g j₁)
    (hg_ell : ∀ j, 1 ≤ j → j ≤ k → 2 * (pLinC (q + 3) 1 (k - j + 1) - nCard) ≤ g j)
    (hsum_le : ∑ j ∈ Icc 1 k, (L j).card * g j ≤
      ((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1)) :
    let rp : ℤ := ((q + 2 : ℕ) : ℤ)
    let r : ℤ := ((q + 3 : ℕ) : ℤ)
    rp * (∑ t ∈ range m2, ((g (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (nCard : ℤ)))) ≤
      r * (k : ℤ) * (r + (k : ℤ) - 2 + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - r) * (x : ℤ) := by
  intro rp r
  let P_root : ℕ → ℕ := fun j => if j = 0 then 0 else (q + 3) * j - shift - fc j
  let S : ℕ → ℕ := fun j => if j = 0 then 0 else ((Icc 1 j).biUnion L).card
  have hS_step : ∀ j, 1 ≤ j → j ≤ k → (L j).card = S j - S (j - 1) := by
    intro j hj1 hjk
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero => simp [S]
      | succ j'' =>
        dsimp only [S]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have heq : Icc 1 (j'' + 1 + 1) = insert (j'' + 1 + 1) (Icc 1 (j'' + 1)) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        have hd : Disjoint (L (j'' + 1 + 1)) ((Icc 1 (j'' + 1)).biUnion L) :=
          disjoint_right.mpr fun y hy hy2 => by
            obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
            exact disjoint_left.mp (hdisj (j'' + 1 + 1) a (by omega) hjk (mem_Icc.mp ha).1
              (by have := (mem_Icc.mp ha).2; omega) (by have := (mem_Icc.mp ha).2; omega)) hy2 hya
        rw [heq, biUnion_insert, card_union_of_disjoint hd]; omega
  have hP_le_S : ∀ j ≤ k, P_root j ≤ S j := by
    intro j hjk
    cases j with
    | zero => simp [P_root, S]
    | succ j' => simp only [P_root, S, Nat.succ_ne_zero, ↓reduceIte]; exact hS_lo (j' + 1) (by omega) hjk
  have hS_mono : ∀ j < k, S j ≤ S (j + 1) := by
    intro j hjk
    cases j with
    | zero => simp [S]
    | succ j' =>
      dsimp only [S]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact card_le_card (biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right (Nat.le_succ _)))
  have hP_mono : ∀ j < k, P_root j ≤ P_root (j + 1) := by
    intro j hjk
    cases j with
    | zero =>
      dsimp only [P_root]; simp only [↓reduceIte, Nat.succ_ne_zero]; exact Nat.zero_le _
    | succ j' =>
      dsimp only [P_root]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hst := hfc_step (j' + 1) hjk
      have hmul : (q + 3) * (j' + 1 + 1) = (q + 3) * (j' + 1) + (q + 3) := by ring
      rw [hmul]
      omega
  -- Abel summation in `ℤ`: `∑ (P_j - P_{j-1}) * g_j + x * g_k ≤ ∑ (L j).card * g_j`.
  have habel_S : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (g j : ℤ) =
      (S k : ℤ) * (g k : ℤ) + ∑ j ∈ Icc 1 (k - 1), (S j : ℤ) * ((g j : ℤ) - (g (j + 1) : ℤ)) := by
    have hrewrite : ∀ j ∈ Icc 1 k, ((L j).card : ℤ) * (g j : ℤ) =
        ((S j : ℤ) - (S (j - 1) : ℤ)) * (g j : ℤ) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      rw [hS_step j hj1 hjk, Nat.cast_sub (by
        have := hS_mono (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this)]
    rw [sum_congr rfl hrewrite]
    clear hrewrite hS_step hS_mono hS_lo hSk_eq hsum_le hg_ell hg_anti hP_le_S hP_mono
      hm2k hdisj hfc_mono hfc_step hfc_pred hNx
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), ih (by omega),
          show m + 1 + 1 - 1 = m + 1 by omega, sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      simp only [Nat.add_sub_cancel]; ring
  have habel_P : ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (g j : ℤ) =
      (P_root k : ℤ) * (g k : ℤ) + ∑ j ∈ Icc 1 (k - 1), (P_root j : ℤ) * ((g j : ℤ) - (g (j + 1) : ℤ)) := by
    clear habel_S hS_step hS_mono hS_lo hSk_eq hsum_le hg_ell hg_anti hP_le_S hP_mono
      hm2k hdisj hfc_mono hfc_step hfc_pred hNx
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero => simp [P_root]
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), ih (by omega),
          show m + 1 + 1 - 1 = m + 1 by omega, sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      simp only [Nat.add_sub_cancel]; ring
  have hP_le_L : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (g j : ℤ)) + (x : ℤ) * (g k : ℤ) ≤
      ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (g j : ℤ) := by
    rw [habel_P, habel_S]
    have hSkZ : (S k : ℤ) = (P_root k : ℤ) + (x : ℤ) := by
      dsimp only [S, P_root]; simp only [show k ≠ 0 by omega, ↓reduceIte]; exact_mod_cast hSk_eq
    have hsum_cmp : ∑ j ∈ Icc 1 (k - 1), (P_root j : ℤ) * ((g j : ℤ) - (g (j + 1) : ℤ)) ≤
        ∑ j ∈ Icc 1 (k - 1), (S j : ℤ) * ((g j : ℤ) - (g (j + 1) : ℤ)) :=
      sum_le_sum fun j hj => by
        obtain ⟨hj1, hjk1⟩ := mem_Icc.mp hj
        have h1 : (P_root j : ℤ) ≤ (S j : ℤ) := by exact_mod_cast hP_le_S j (by omega)
        have h2 : (0 : ℤ) ≤ (g j : ℤ) - (g (j + 1) : ℤ) := by
          have := hg_anti j (j + 1) hj1 (Nat.le_succ j) (by omega); omega
        exact mul_le_mul_of_nonneg_right h1 h2
    rw [hSkZ]; linarith
  -- Lower bound `∑ (P_j - P_{j-1}) * g_j` by separating `2 * (pLinC - nCard)` and excess on `k - m2 + 1 .. k`:
  have hsum_split : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
        (2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ)))) +
      rp * (∑ t ∈ range m2, ((g (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (nCard : ℤ)))) ≤
      ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (g j : ℤ) := by
    have hdiff_eq : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (g j : ℤ)) -
        (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
          (2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ)))) =
        ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
          ((g j : ℤ) - 2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ))) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
    have hpt_nn : ∀ j ∈ Icc 1 k, (0 : ℤ) ≤ ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
        ((g j : ℤ) - 2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ))) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have h1 : (0 : ℤ) ≤ (P_root j : ℤ) - (P_root (j - 1) : ℤ) := by
        have := hP_mono (j - 1) (by omega); rw [show j - 1 + 1 = j by omega] at this; omega
      have h2 : (0 : ℤ) ≤ (g j : ℤ) - 2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ)) := by
        have := hg_ell j hj1 hjk; omega
      exact mul_nonneg h1 h2
    have hsub_top : (range m2).image (fun t => k - t) ⊆ Icc 1 k := by
      intro j hj
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
      have htm2 := mem_range.mp ht
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun t : ℕ => k - t) (range m2 : Set ℕ) := fun t₁ ht₁ t₂ ht₂ heq => by
      have h1 := mem_range.mp ht₁; have h2 := mem_range.mp ht₂; dsimp only at heq; omega
    have hstep_ge : ∀ t ∈ range m2, rp ≤ (P_root (k - t) : ℤ) - (P_root (k - t - 1) : ℤ) := by
      intro t ht
      have htm2 := mem_range.mp ht
      have hge2 : 2 ≤ k - t := by omega
      have hst := hfc_step (k - t - 1) (by omega)
      rw [show k - t - 1 + 1 = k - t by omega] at hst
      have h1 : P_root (k - t) = (q + 3) * (k - t) - shift - fc (k - t) := by
        dsimp only [P_root]; simp [show k - t ≠ 0 by omega]
      have h2 : P_root (k - t - 1) = (q + 3) * (k - t - 1) - shift - fc (k - t - 1) := by
        dsimp only [P_root]; simp [show k - t - 1 ≠ 0 by omega]
      have hmul : (q + 3) * (k - t) = (q + 3) * (k - t - 1) + (q + 3) := by
        rw [← Nat.mul_add_one, show k - t - 1 + 1 = k - t by omega]
      have hsub_ok : shift + fc (k - t - 1) ≤ (q + 3) * (k - t - 1) := by
        have := hfc_pred (k - t - 1)
        have : 1 ≤ k - t - 1 := by omega
        have : (q + 3) * 1 ≤ (q + 3) * (k - t - 1) := Nat.mul_le_mul_left _ this
        have : (k - t - 1) ≤ q * (k - t - 1) := Nat.le_mul_of_pos_left _ (by omega)
        have : (q + 3) * (k - t - 1) = q * (k - t - 1) + 3 * (k - t - 1) := by ring
        omega
      rw [h1, h2]; dsimp only [rp]; omega
    have hle1 : ∑ j ∈ (range m2).image (fun t => k - t),
          ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
            ((g j : ℤ) - 2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ))) ≤
        ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
          ((g j : ℤ) - 2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ))) :=
      sum_le_sum_of_subset_of_nonneg hsub_top (fun j hj _ => hpt_nn j hj)
    rw [sum_image hinj] at hle1
    have hle2 : rp * (∑ t ∈ range m2, ((g (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (nCard : ℤ)))) ≤
        ∑ t ∈ range m2, ((P_root (k - t) : ℤ) - (P_root (k - t - 1) : ℤ)) *
          ((g (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (k - (k - t) + 1) : ℤ) - (nCard : ℤ))) := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have htm2 := mem_range.mp ht
      have hkt : k - (k - t) + 1 = t + 1 := by omega
      rw [hkt]
      have hnn : (0 : ℤ) ≤ (g (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (nCard : ℤ)) := by
        have := hg_ell (k - t) (by omega) (by omega)
        rw [hkt] at this; omega
      exact mul_le_mul_of_nonneg_right (hstep_ge t ht) hnn
    linarith
  have hxk_le : (x : ℤ) * (2 * ((pLinC (q + 3) 1 1 : ℤ) - (nCard : ℤ))) ≤ (x : ℤ) * (g k : ℤ) := by
    have h1 := hg_ell k hk1 le_rfl
    rw [Nat.sub_self, Nat.zero_add] at h1
    exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg x)
  have hsum_leZ : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (g j : ℤ) ≤
      ((P_root k : ℤ) + (x : ℤ)) * ((P_root k : ℤ) + (x : ℤ) - 1) := by
    have hUeq : ((Icc 1 k).biUnion L).card = P_root k + x := by
      dsimp only [P_root]; simp only [show k ≠ 0 by omega, ↓reduceIte]; exact hSk_eq
    have hUpos : 1 ≤ P_root k + x := by
      have h1 := hfc_pred k
      dsimp only [P_root]; simp only [show k ≠ 0 by omega, ↓reduceIte]
      have : (q + 3) * k = q * k + 3 * k := by ring
      have : k ≤ q * k := Nat.le_mul_of_pos_left k (by omega)
      omega
    have hZ : (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (g j : ℤ)) ≤
        (((Icc 1 k).biUnion L).card : ℤ) * ((((Icc 1 k).biUnion L).card - 1 : ℕ) : ℤ) := by
      exact_mod_cast hsum_le
    rw [hUeq, Nat.cast_sub hUpos] at hZ
    push_cast at hZ; exact hZ
  have habel_rhs := rootStratDelta_abel_rhs (q := q) (Δ := 3) (k := k) (shift := shift)
    (dTop := dTop) (nCard := nCard) (e := e) (x := x) (fc := fc)
    (by omega) hk1 hshift hdTop hfc_mono hfc_pred hNx
  dsimp only at habel_rhs
  dsimp only [P_root, r] at hP_le_L hsum_split hxk_le hsum_leZ ⊢
  linarith

set_option maxHeartbeats 800000 in
/-- **Excess-Drop Contradiction (`77 ≤ q` odd, `1 ≤ k ≤ q / 2 - 2`, `shift ≤ 3`):**
Under `¬ HasMinFanDelta (L (k + 1)) (L (k + 2))` and `¬ HasWideFan4 (L (k + 1)) (L (k + 2))`,
a strictly positive excess at `k + 1` CANNOT drop back to `0` at `k + 2`! -/
theorem excess_drop_step_contra {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hk1 : 1 ≤ k) (hkb : k ≤ q / 2 - 2)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hIH : ∀ j, 1 ≤ j → j ≤ k + 1 →
      (q + 3) * j - shift - layerFanDeltaCount D V q 3 L j ≤ ((Icc 1 j).biUnion L).card)
    (hnoFan : ¬ HasMinFanDelta D V q 3 (L (k + 1)) (L (k + 2)))
    (hnoWide : ¬ HasWideFan4 D V q (L (k + 1)) (L (k + 2)))
    (hstrict_prev : (q + 3) * (k + 1) - shift - layerFanDeltaCount D V q 3 L (k + 1) <
      ((Icc 1 (k + 1)).biUnion L).card)
    (heq_next : ((Icc 1 (k + 2)).biUnion L).card =
      (q + 3) * (k + 2) - shift - layerFanDeltaCount D V q 3 L (k + 2)) :
    False := by
  classical
  set U := (Icc 1 k).biUnion L
  set N := L (k + 1)
  set T := L (k + 2)
  set fc : ℕ → ℕ := layerFanDeltaCount D V q 3 L
  have hfc_k2 : fc (k + 2) = fc (k + 1) := layerFanDeltaCount_succ_of_not_fan D V q 3 L (by omega) hnoFan
  have hfc_k1_le : fc (k + 1) ≤ k := layerFanDeltaCount_le_pred D V q 3 L (k + 1)
  have hfc_k_le : fc k ≤ k - 1 := layerFanDeltaCount_le_pred D V q 3 L k
  have hfc_mono : ∀ j, j < k + 1 → fc j ≤ fc (j + 1) := fun j _ =>
    layerFanDeltaCount_mono D V q 3 L (Nat.le_succ j)
  have hfc_step : ∀ j, j < k + 1 → fc (j + 1) ≤ fc j + 1 := fun j _ =>
    layerFanDeltaCount_succ_le D V q 3 L j
  have hdisj_k1 : Disjoint N U := disjoint_right.mpr fun y hy hyN => by
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (disj (k + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
      (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyN hyi
  have hdisj_k2 : Disjoint T ((Icc 1 (k + 1)).biUnion L) := disjoint_right.mpr fun y hy hyT => by
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (disj (k + 2) i (by omega) le_rfl (mem_Icc.mp hi).1
      (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyT hyi
  have hcard_k1 : ((Icc 1 (k + 1)).biUnion L).card = U.card + N.card := by
    have heq : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [heq, biUnion_insert, card_union_of_disjoint hdisj_k1]; omega
  have hcard_k2 : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + T.card := by
    have heq : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [heq, biUnion_insert, card_union_of_disjoint hdisj_k2]; omega
  set e := ((Icc 1 (k + 1)).biUnion L).card - ((q + 3) * (k + 1) - shift - fc (k + 1))
  have he1 : 1 ≤ e := by dsimp only [e]; omega
  set loss := e - 1
  have he_eq : e = loss + 1 := by dsimp only [loss]; omega
  have hmul_k2 : (q + 3) * (k + 2) = (q + 3) * (k + 1) + (q + 3) := by ring
  have hsub_k1 : shift + fc (k + 1) ≤ (q + 3) * (k + 1) := by
    have : (q + 3) * (k + 1) = q * (k + 1) + 3 * (k + 1) := by ring
    have : k + 1 ≤ q * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hT_eq : T.card + e = q + 3 := by
    rw [hcard_k2, hfc_k2, hmul_k2] at heq_next
    dsimp only [e]; omega
  have hshort : T.card + loss < q + 3 := by omega
  have he_le : e ≤ q + 3 := by omega
  have hloss_le : loss ≤ q + 2 := by omega
  set x := U.card - ((q + 3) * k - shift - fc k)
  have hU_eq : U.card = ((q + 3) * k - shift - fc k) + x := by
    have h1 := hIH k hk1 (by omega); dsimp only [x]; dsimp only [U, fc] at h1 ⊢; omega
  set dTop := fc (k + 1) - fc k
  have hdTop_le : dTop ≤ 1 := by have := hfc_step k (by omega); dsimp only [dTop]; omega
  have hmul_k1 : (q + 3) * (k + 1) = (q + 3) * k + (q + 3) := by ring
  have hsub_k : shift + fc k ≤ (q + 3) * k := by
    have : (q + 3) * k = q * k + 3 * k := by ring
    have : k ≤ q * k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hNx : N.card + x = (q + 3 - dTop) + e := by
    have hfk_le : fc k ≤ fc (k + 1) := hfc_mono k (by omega)
    dsimp only [e, x, dTop] at hcard_k1 hU_eq ⊢; omega
  have hNpos : 1 ≤ N.card := by
    by_contra h0
    have hNemp : N = ∅ := card_eq_zero.mp (by omega)
    have hUV : U ⊆ V := biUnion_subset.mpr fun i hi =>
      sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
    have hUne : U.Nonempty := card_pos.mp (by omega)
    have hUdeg : ∀ v ∈ U, q ≤ (outN D U v).card := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      have hcl : outN D V v ⊆ U := fun y hy => by
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1
          (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
        by_cases hak : a ≤ k
        · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩
        · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
          have : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
          rw [hNemp] at this; exact (notMem_empty y this).elim
      have hsubU : outN D V v ⊆ outN D U v := fun y hy => mem_outN.mpr ⟨hcl hy, (mem_outN.mp hy).2⟩
      have := (reg v (hUV hv)).ge.trans (card_le_card hsubU); omega
    have hbig := above_diagonal_all (q := q) (r := q) le_rfl D U hUne hUdeg (free.mono_set hUV)
    have hUle : U.card ≤ (q + 3) * (q / 2 - 1) + (q + 3) := by
      have h1 : U.card ≤ ((Icc 1 (k + 1)).biUnion L).card := by omega
      have h2 : ((Icc 1 (k + 1)).biUnion L).card ≤ (q + 3) * (k + 1) + (q + 3) := by omega
      have h3 : (q + 3) * (k + 1) ≤ (q + 3) * (q / 2 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have : (q + 3) * (q / 2 - 1) + (q + 3) ≤ q * q := by
      set b0 := q / 2
      zify [show 1 ≤ b0 by dsimp only [b0]; omega]
      have h1 : 2 * (b0 : ℤ) ≤ (q : ℤ) := by dsimp only [b0]; omega
      have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
      nlinarith only [h1, hq77Z]
    omega
  have hN_le_e : N.card ≤ q + 3 + e := by omega
  have hnq : N.card ≤ q * q := by
    have h1 : N.card ≤ 2 * q + 6 := by omega
    zify at h1 ⊢
    have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
    nlinarith only [h1, hq77Z]
  have hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ q + 4) := by
    by_cases hloss0 : loss = 0
    · right; exact ⟨hloss0, by omega⟩
    · left
      by_cases hloss1 : loss = 1
      · rw [hloss1]; exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      · have hdiv2 : (N.card - 1) / q ≤ 2 :=
          (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
        omega
  have hdeg_ge : ∀ v ∈ V, q + 3 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  -- Global `pLinC (q + 3) 1` collar floor for `77 ≤ q`:
  have hlow_global : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pLinC (q + 3) 1 s ≤ (puncture D V v s).card := by
    have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
      have hqZ : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
      set v : ℤ := (q : ℤ) - 77
      have hv : 0 ≤ v := by dsimp only [v]; linarith
      have hid : (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 =
          v ^ 3 + 161 * v ^ 2 + 6587 * v + 8533 := by dsimp only [v]; ring
      have hpos : (0 : ℤ) < (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 := by rw [hid]; positivity
      exact_mod_cast (show 70 * ((q : ℤ) + 3) ^ 2 < (q : ℤ) ^ 3 by linarith)
    have hraw := subdiag_pLin_collar_floor_70 (q := q) (r := q + 3) (by omega) (by omega) hwedge free reg
    intro v hv s hs
    cases s with
    | zero => simp [pLinC_zero]
    | succ s' =>
      have h := hraw (s' + 1) (by omega) (by omega) v hv
      unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
      exact h
  set u := q / 12
  have hu6 : 6 ≤ u := by dsimp only [u]; omega
  -- ==================== CASE D (`q / 2 ≤ loss`): 15-Line Low-Depth Kill ====================
  by_cases hCaseD : q / 2 ≤ loss
  · set dL := min (loss + 1) q
    have hbud : U.card + billQ3 q loss N.card dL ≤ q * dL := by
      have hne0 : loss ≠ 0 := by omega
      unfold billQ3; dsimp only
      rw [ite_eq_right (by omega : ¬ (loss = 0 ∧ q < N.card))]
      have hdL_sub : dL - (loss + 1) = 0 := by dsimp only [dL]; omega
      rw [hdL_sub, Nat.mul_zero, Nat.add_zero]
      have hSk1_le : U.card + N.card ≤ (q + 3) * (k + 1) + (loss + 1) := by omega
      by_cases hsm : N.card + dL ≤ q + 3
      · have hh1 : max 1 (N.card + dL - (q + 3)) = 1 := by omega
        have hNq : N.card ≤ q := by dsimp only [dL] at hsm; omega
        have hpeel0 : peelCap q N.card - peelCap q (N.card - 1) = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
        rw [hh1, hpeel0, Nat.add_zero]
        have h1 : U.card + 1 ≤ (q + 3) * (q / 2 - 1) + (loss + 1) := by
          have : (q + 3) * (k + 1) ≤ (q + 3) * (q / 2 - 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        by_cases hltq : loss + 1 ≤ q
        · have hdLeq : dL = loss + 1 := by dsimp only [dL]; omega
          rw [hdLeq]
          suffices (q + 3) * (q / 2 - 1) + (loss + 1) ≤ q * (loss + 1) by omega
          set b0 := q / 2
          zify [show 1 ≤ b0 by dsimp only [b0]; omega]
          have hqZ : (q : ℤ) = 2 * (b0 : ℤ) + 1 := by dsimp only [b0]; omega
          have hLge : (b0 : ℤ) ≤ (loss : ℤ) := by dsimp only [b0]; exact_mod_cast hCaseD
          have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
          nlinarith only [hqZ, hLge, hq77Z]
        · have hdLeq : dL = q := by dsimp only [dL]; omega
          rw [hdLeq]
          suffices (q + 3) * (q / 2 - 1) + (loss + 1) ≤ q * q by omega
          set b0 := q / 2
          zify [show 1 ≤ b0 by dsimp only [b0]; omega]
          have hqZ : (q : ℤ) = 2 * (b0 : ℤ) + 1 := by dsimp only [b0]; omega
          have hLle : (loss : ℤ) ≤ (q : ℤ) + 2 := by omega
          have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
          nlinarith only [hqZ, hLle, hq77Z]
      · have hh_eq : max 1 (N.card + dL - (q + 3)) = N.card + dL - (q + 3) := by omega
        rw [hh_eq]
        have hUh : U.card + (N.card + dL - (q + 3)) ≤ (q + 3) * k + (loss + 1) + dL := by omega
        by_cases h2q : N.card ≤ 2 * q
        · have hpeel : peelCap q N.card ≤ loss + 4 := by
            have := peelCap_le_of_le_two_q h2q; omega
          have h1 : (q + 3) * k ≤ (q + 3) * (q / 2 - 2) := Nat.mul_le_mul_left _ hkb
          by_cases hltq : loss + 1 ≤ q
          · have hdLeq : dL = loss + 1 := by dsimp only [dL]; omega
            rw [hdLeq]
            suffices (q + 3) * (q / 2 - 2) + (loss + 1) + (loss + 1) + (loss + 4) ≤ q * (loss + 1) by omega
            set b0 := q / 2
            zify [show 2 ≤ b0 by dsimp only [b0]; omega]
            have hqZ : (q : ℤ) = 2 * (b0 : ℤ) + 1 := by dsimp only [b0]; omega
            have hLge : (b0 : ℤ) ≤ (loss : ℤ) := by dsimp only [b0]; exact_mod_cast hCaseD
            have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
            nlinarith only [hqZ, hLge, hq77Z]
          · have hdLeq : dL = q := by dsimp only [dL]; omega
            rw [hdLeq]
            suffices (q + 3) * (q / 2 - 2) + (loss + 1) + q + (loss + 4) ≤ q * q by omega
            set b0 := q / 2
            zify [show 2 ≤ b0 by dsimp only [b0]; omega]
            have hqZ : (q : ℤ) = 2 * (b0 : ℤ) + 1 := by dsimp only [b0]; omega
            have hLle : (loss : ℤ) ≤ (q : ℤ) + 2 := by omega
            have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
            nlinarith only [hqZ, hLle, hq77Z]
        · have hloss_hi : q - 3 ≤ loss := by omega
          have hN3q : N.card ≤ 2 * q + 6 := by omega
          have hpeel : peelCap q N.card ≤ 2 * q := by
            have hsq := peelCap_le_sq_sub (q := q) (M := N.card) (by omega) (by omega)
            have hle : N.card * N.card - q * q ≤ 4 * q * q := by
              zify [Nat.mul_le_mul (show q ≤ N.card by omega) (show q ≤ N.card by omega)]
              have hNleZ : (N.card : ℤ) ≤ 2 * (q : ℤ) + 6 := by omega
              have hN0Z : (0 : ℤ) ≤ (N.card : ℤ) := Nat.cast_nonneg _
              have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
              nlinarith only [hNleZ, hN0Z, hq77Z]
            have hmul : 2 * q * peelCap q N.card ≤ 2 * q * (2 * q) := by
              have : 4 * q * q = 2 * q * (2 * q) := by ring
              omega
            exact Nat.le_of_mul_le_mul_left hmul (by omega)
          have hdL_ge : q - 2 ≤ dL := by dsimp only [dL]; omega
          have h1 : (q + 3) * k ≤ (q + 3) * (q / 2 - 2) := Nat.mul_le_mul_left _ hkb
          suffices (q + 3) * (q / 2 - 2) + (loss + 1) + dL + 2 * q ≤ q * dL by omega
          set b0 := q / 2
          zify [show 2 ≤ b0 by dsimp only [b0]; omega]
          have hqZ : (q : ℤ) = 2 * (b0 : ℤ) + 1 := by dsimp only [b0]; omega
          have hLle : (loss : ℤ) ≤ (q : ℤ) + 2 := by omega
          have hdLgeZ : (q : ℤ) - 2 ≤ (dL : ℤ) := by omega
          have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
          nlinarith only [hqZ, hLle, hdLgeZ, hq77Z]
    have hcontra := low_depth_q3_noWideFan4_step free (by omega) hk1 sub disj stepL hdeg_ge
      hnoFan hnoWide (by dsimp only [dL]; omega) (by dsimp only [dL]; omega)
      hNpos hnq hsafe_or hbud
    dsimp only [T] at hshort; omega
  -- Now `loss ≤ q / 2 - 1`!
  have hloss_lt_b : loss ≤ q / 2 - 1 := by omega
  set b := q / 2
  set a := q - b
  -- ==================== CASE A + B1 (`loss ≤ 3 * u - 2`, `d = 3 * u`) ====================
  by_cases hAB1 : loss ≤ 3 * u - 2
  · set d := 3 * u
    have hd18 : 18 ≤ d := by dsimp only [d]; omega
    have hN2q : N.card ≤ 2 * q := by omega
    have hbill_Z : (billQ3 q loss N.card d : ℤ) + ((q + 3 : ℤ) - (N.card : ℤ)) ≤
        (d : ℤ) * ((d : ℤ) + 1) + 10 - (loss : ℤ) ^ 2 := by
      unfold billQ3; dsimp only
      by_cases hsm : N.card + d ≤ q + 3
      · have hh1 : max 1 (N.card + d - (q + 3)) = 1 := by omega
        have hNq : N.card ≤ q := by omega
        have hnot0 : ¬ (loss = 0 ∧ q < N.card) := by omega
        have hpeel0 : peelCap q N.card - peelCap q (N.card - 1) = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
        rw [hh1, ite_eq_right hnot0, hpeel0, Nat.add_zero]
        have hsub : 1 + 1 * (d - (loss + 1)) = d - loss := by omega
        rw [hsub]
        have hd_loss : ((d - loss : ℕ) : ℤ) = (d : ℤ) - (loss : ℤ) := Nat.cast_sub (by omega)
        rw [hd_loss]
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
        have hlossZ : (loss : ℤ) ≤ (d : ℤ) - 2 := by omega
        have hloss0Z : (0 : ℤ) ≤ (loss : ℤ) := Nat.cast_nonneg _
        have hN1Z : (1 : ℤ) ≤ (N.card : ℤ) := by exact_mod_cast hNpos
        have hu6Z : (6 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu6
        nlinarith only [hql.1, hql.2, hdZ, hlossZ, hloss0Z, hN1Z, hu6Z]
      · have hh_eq : max 1 (N.card + d - (q + 3)) = N.card + d - (q + 3) := by omega
        rw [hh_eq]
        set h := N.card + d - (q + 3)
        have hhZ : (h : ℤ) = (d : ℤ) + (loss : ℤ) + 1 - (dTop : ℤ) - (x : ℤ) := by dsimp only [h]; omega
        have hmul : h + h * (d - (loss + 1)) = h * (d - loss) := by
          have : 1 + (d - (loss + 1)) = d - loss := by omega
          calc h + h * (d - (loss + 1)) = h * (1 + (d - (loss + 1))) := by ring
            _ = h * (d - loss) := by rw [this]
        rw [hmul]
        have hdlZ : ((d - loss : ℕ) : ℤ) = (d : ℤ) - (loss : ℤ) := Nat.cast_sub (by omega)
        have hprodZ : ((h * (d - loss) : ℕ) : ℤ) =
            ((d : ℤ) + (loss : ℤ) + 1 - (dTop : ℤ) - (x : ℤ)) * ((d : ℤ) - (loss : ℤ)) := by
          rw [Nat.cast_mul, hhZ, hdlZ]
        have hqN : (q + 3 : ℤ) - (N.card : ℤ) = (x : ℤ) + (dTop : ℤ) - (loss : ℤ) - 1 := by omega
        by_cases hloss0 : loss = 0
        · have hpeel_le : ((if loss = 0 ∧ q < N.card then 10 else peelCap q N.card - peelCap q (N.card - h) : ℕ) : ℤ) ≤ 10 := by
            split_ifs with hc
            · exact le_rfl
            · have : N.card ≤ q := by omega
              have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
          have hloss0Z : (loss : ℤ) = 0 := by exact_mod_cast hloss0
          rw [Nat.cast_add, hprodZ, hqN, hloss0Z]
          have hxd : (0 : ℤ) ≤ ((x : ℤ) + (dTop : ℤ)) * ((d : ℤ) - 1) :=
            mul_nonneg (by positivity) (by omega)
          nlinarith only [hpeel_le, hxd]
        · have hnot0 : ¬ (loss = 0 ∧ q < N.card) := by omega
          rw [ite_eq_right hnot0, Nat.cast_add, hprodZ, hqN]
          have hpeel_le : ((peelCap q N.card - peelCap q (N.card - h) : ℕ) : ℤ) ≤ 4 + (loss : ℤ) := by
            have := peelCap_le_of_le_two_q hN2q; omega
          have hxd : (0 : ℤ) ≤ ((x : ℤ) + (dTop : ℤ)) * ((d : ℤ) - (loss : ℤ) - 1) :=
            mul_nonneg (by positivity) (by omega)
          have hloss0Z : (0 : ℤ) ≤ (loss : ℤ) := Nat.cast_nonneg _
          nlinarith only [hpeel_le, hxd, hloss0Z]
    -- Low-depth kills `k ≤ 2 * u`:
    by_cases hk_sm : k ≤ 2 * u
    · have hbud : U.card + billQ3 q loss N.card d ≤ q * d := by
        have h1 : (U.card : ℤ) + (billQ3 q loss N.card d : ℤ) ≤
            ((q + 3 : ℤ) * (k : ℤ) + (x : ℤ)) + ((d : ℤ) * ((d : ℤ) + 1) + 10 - ((q + 3 : ℤ) - (N.card : ℤ))) := by
          have hUnat : U.card ≤ (q + 3) * k + x := by rw [hU_eq]; omega
          have hUZ : (U.card : ℤ) ≤ ((q : ℤ) + 3) * (k : ℤ) + (x : ℤ) := by exact_mod_cast hUnat
          have hlsq : (0 : ℤ) ≤ (loss : ℤ) ^ 2 := sq_nonneg _
          linarith
        have hNxZ : (N.card : ℤ) + (x : ℤ) ≤ (q + 3 : ℤ) + (loss : ℤ) + 1 := by omega
        have hkZ : (k : ℤ) ≤ 2 * (u : ℤ) := by exact_mod_cast hk_sm
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
        have hlossZ : (loss : ℤ) ≤ 3 * (u : ℤ) - 2 := by omega
        have hu6Z : (6 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu6
        -- Wait: notice `(x) - (q + 3 - N.card) = N.card + x - (q + 3) <= loss + 1`!
        have htot : (U.card : ℤ) + (billQ3 q loss N.card d : ℤ) ≤ (q : ℤ) * (d : ℤ) := by
          nlinarith only [h1, hNxZ, hkZ, hql.1, hql.2, hdZ, hlossZ, hu6Z]
        exact_mod_cast htot
      have hcontra := low_depth_q3_noWideFan4_step free (by omega) hk1 sub disj stepL hdeg_ge
        hnoFan hnoWide (by omega) (by omega) hNpos hnq hsafe_or hbud
      dsimp only [T] at hshort; omega
    · -- `2 * u < k`: `SuperRelV` + `abel_superQ3_master` + `q3_pair_sum_cert_u`!
      have hsum := closed_layer_super_relV_sum_q3_noWideFan4 (b := b) (d := d) (P := pLinC (q + 3) 1)
        free (by omega) hk1 (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        (by omega) (by omega) sub disj stepL hdeg_ge hnoFan hnoWide
        (pLinC_mono (q + 3) 1) hlow_global hshort hNpos hnq hsafe_or
      set gNat : ℕ → ℕ := gSuperQ3 q k b N.card loss d (pLinC (q + 3) 1)
      have hg_ell : ∀ j, 1 ≤ j → j ≤ k → 2 * (pLinC (q + 3) 1 (k - j + 1) - N.card) ≤ gNat j := by
        intro j hj1 hjk
        have hR_ell : ∀ R, k - j + 1 ≤ R → pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            ellTrue (q + 3) k R N.card loss (pLinC (q + 3) 1) j := by
          intro R hR
          unfold ellTrue; dsimp only
          by_cases hRt : R ≤ k - j
          · omega
          · rw [ite_eq_right hRt]
            rw [ite_eq_left hR]
            split_ifs
            · exact (le_max_right _ _).trans (le_max_left _ _)
            · exact le_max_right _ _
        unfold gNat gSuperQ3
        have ha_le : pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            max (ellTrue (q + 3) k (q - b) N.card loss (pLinC (q + 3) 1) j)
              (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) j) :=
          (hR_ell (q - b) (by dsimp only [b]; omega)).trans (le_max_left _ _)
        have hb_le : pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            max (ellTrue (q + 3) k b N.card loss (pLinC (q + 3) 1) j)
              (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) j) :=
          (hR_ell b (by dsimp only [b]; omega)).trans (le_max_left _ _)
        omega
      have habel := abel_superQ3_master (L := L) (q := q) (k := k) (shift := shift) (dTop := dTop)
        (nCard := N.card) (e := e) (x := x) (m2 := 2 * u) (fc := fc) (g := gNat)
        (by omega) hk1 hshift hdTop_le (by omega)
        (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
        (fun j hjk => hfc_mono j (by omega)) (fun j hjk => hfc_step j (by omega))
        (fun j => layerFanDeltaCount_le_pred D V q 3 L j)
        (fun j hj1 hjk => hIH j hj1 (by omega)) hU_eq hNx
        (fun j₁ j₂ _ hle _ => gSuperQ3_antitone_j (pLinC_mono (q + 3) 1) (by omega) hle)
        hg_ell hsum
      dsimp only at habel
      set g_ex : ℕ → ℤ := fun t => (gNat (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (N.card : ℤ))
      set g_shift : ℕ → ℤ := fun t => g_ex t - 2 * (loss : ℤ) ^ 2
      have hg_pt : ∀ t < 2 * u,
          ((dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) +
            (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)) -
            2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
            2 * ((d : ℤ) * ((d : ℤ) + 1) + 10) ≤ g_shift t := by
        intro t ht
        have hkt : k - (k - t) = t := by omega
        have hg_dp : (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) +
            (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) ≤ (gNat (k - t) : ℤ) := by
          unfold gNat gSuperQ3
          have : deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) +
              deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t) ≤
              max (ellTrue (q + 3) k (q - b) N.card loss (pLinC (q + 3) 1) (k - t))
                (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t)) +
              max (ellTrue (q + 3) k b N.card loss (pLinC (q + 3) 1) (k - t))
                (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t)) :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
          exact_mod_cast this
        have hsub1 : (dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) -
            (billQ3 q loss N.card d : ℤ) ≤
            (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3R; rw [hkt]; omega
        have hsub2 : (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ) -
            (billQ3 q loss N.card d : ℤ) ≤
            (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3R; rw [hkt]; omega
        have hp_eq : (pLinC (q + 3) 1 (t + 1) : ℤ) = ((q + 2 : ℕ) : ℤ) * (t : ℤ) + (q + 3 : ℤ) := by
          unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
          push_cast; ring
        dsimp only [g_shift, g_ex]
        rw [hp_eq]
        linarith
      have hcert := q3_pair_sum_cert_u hq77 hodd (g := g_shift) hg_pt
      -- Express `∑ g_shift = (∑ g_ex) - 2 * (2 * u) * loss^2`:
      have hsum_shift : ∑ t ∈ range (2 * u), g_shift t =
          (∑ t ∈ range (2 * u), g_ex t) - ((2 * u : ℕ) : ℤ) * (2 * (loss : ℤ) ^ 2) := by
        dsimp only [g_shift]
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      -- Bound `x * (x - 1) + 2 * (N.card - r) * x ≤ loss * (loss + 1)`:
      have hx_quad : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤
          (loss : ℤ) * ((loss : ℤ) + 1) := by
        have hNle : (N.card : ℤ) - ((q + 3 : ℕ) : ℤ) ≤ (loss : ℤ) + 1 - (x : ℤ) := by omega
        have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
        have h1 : 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤ 2 * ((loss : ℤ) + 1 - (x : ℤ)) * (x : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
        have hsq : (0 : ℤ) ≤ ((x : ℤ) - (loss : ℤ)) * ((x : ℤ) - (loss : ℤ) - 1) := by
          have : (x : ℤ) ≤ (loss : ℤ) ∨ (loss : ℤ) + 1 ≤ (x : ℤ) := by omega
          rcases this with h | h
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · exact mul_nonneg (by linarith) (by linarith)
        nlinarith only [h1, hsq]
      -- Bound `2 * r * k * loss + loss * (loss + 1) - 2 * rp * (2 * u) * loss^2 ≤ r^2` via `q3_peak_bound_u`!
      set rZ : ℤ := ((q + 3 : ℕ) : ℤ)
      set rpZ : ℤ := ((q + 2 : ℕ) : ℤ)
      have h2k_le : 2 * (k : ℤ) ≤ (q : ℤ) - 5 := by omega
      have hloss_debt : 2 * rZ * (k : ℤ) * (loss : ℤ) + (loss : ℤ) * ((loss : ℤ) + 1) -
          2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 ≤ rZ ^ 2 := by
        have hpeak := q3_peak_bound_u hq77 hodd
        dsimp only at hpeak
        have h1 : 2 * rZ * (k : ℤ) * (loss : ℤ) ≤ rZ * ((q : ℤ) - 5) * (loss : ℤ) := by
          have h := mul_le_mul_of_nonneg_left h2k_le (by positivity : (0 : ℤ) ≤ rZ)
          have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg loss)
          have hid : rZ * (2 * (k : ℤ)) * (loss : ℤ) = 2 * rZ * (k : ℤ) * (loss : ℤ) := by ring
          linarith
        set A : ℤ := 2 * rpZ * ((2 * u : ℕ) : ℤ) - 1
        have hApos : 0 < A := by
          have hu12 : (12 : ℤ) ≤ ((2 * u : ℕ) : ℤ) := by omega
          have hrp79 : (79 : ℤ) ≤ rpZ := by dsimp only [rpZ]; omega
          dsimp only [A]; nlinarith only [hu12, hrp79]
        have hsq : 0 ≤ (2 * A * (loss : ℤ) - (rZ * ((q : ℤ) - 5) + 1)) ^ 2 := sq_nonneg _
        have h4A : 4 * A * ((rZ * ((q : ℤ) - 5) + 1) * (loss : ℤ) - A * (loss : ℤ) ^ 2) ≤
            (rZ * ((q : ℤ) - 5) + 1) ^ 2 := by
          have hid : (rZ * ((q : ℤ) - 5) + 1) ^ 2 -
              4 * A * ((rZ * ((q : ℤ) - 5) + 1) * (loss : ℤ) - A * (loss : ℤ) ^ 2) =
              (2 * A * (loss : ℤ) - (rZ * ((q : ℤ) - 5) + 1)) ^ 2 := by ring
          linarith
        have hle_r2 : 4 * A * (2 * rZ * (k : ℤ) * (loss : ℤ) + (loss : ℤ) * ((loss : ℤ) + 1) -
            2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2) ≤ 4 * A * rZ ^ 2 := by
          have hid : (rZ * ((q : ℤ) - 5) + 1) * (loss : ℤ) - A * (loss : ℤ) ^ 2 =
              rZ * ((q : ℤ) - 5) * (loss : ℤ) + (loss : ℤ) * ((loss : ℤ) + 1) -
                2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 := by dsimp only [A]; ring
          have hmulA := mul_le_mul_of_nonneg_left (show 2 * rZ * (k : ℤ) * (loss : ℤ) +
              (loss : ℤ) * ((loss : ℤ) + 1) - 2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 ≤
              (rZ * ((q : ℤ) - 5) + 1) * (loss : ℤ) - A * (loss : ℤ) ^ 2 by linarith)
              (by linarith : 0 ≤ 4 * A)
          dsimp only [A, rpZ, rZ] at hpeak h4A hmulA ⊢
          linarith
        exact le_of_mul_le_mul_left hle_r2 (by linarith : 0 < 4 * A)
      have hrk_le : 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ))) ≤ rZ * ((q : ℤ) - 5) * (2 * rZ + (q : ℤ) - 5) := by
        have h1 : 2 * (rZ * (k : ℤ)) ≤ rZ * ((q : ℤ) - 5) := by
          have := mul_le_mul_of_nonneg_left h2k_le (by positivity : (0 : ℤ) ≤ rZ)
          have hid : rZ * (2 * (k : ℤ)) = 2 * (rZ * (k : ℤ)) := by ring
          linarith
        have h2 : 2 * (rZ + (k : ℤ)) ≤ 2 * rZ + (q : ℤ) - 5 := by linarith
        have hp := mul_le_mul h1 h2 (by dsimp only [rZ]; omega) (mul_nonneg (by positivity) (by omega))
        have hid : 2 * (rZ * (k : ℤ)) * (2 * (rZ + (k : ℤ))) = 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ))) := by ring
        linarith
      have heZ : (e : ℤ) = (loss : ℤ) + 1 := by exact_mod_cast he_eq
      have habel_ex : rpZ * ∑ t ∈ range (2 * u), g_ex t ≤
          rZ * (k : ℤ) * (rZ + (k : ℤ)) + 2 * rZ * (k : ℤ) * (loss : ℤ) + (loss : ℤ) * ((loss : ℤ) + 1) := by
        have hid : rZ * (k : ℤ) * (rZ + (k : ℤ) - 2 + 2 * ((loss : ℤ) + 1)) =
            rZ * (k : ℤ) * (rZ + (k : ℤ)) + 2 * rZ * (k : ℤ) * (loss : ℤ) := by ring
        dsimp only [g_ex, rpZ, rZ] at habel hx_quad ⊢
        rw [heZ] at habel; linarith
      have hshift_eq : rpZ * ∑ t ∈ range (2 * u), g_shift t =
          rpZ * ∑ t ∈ range (2 * u), g_ex t - 2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 := by
        rw [hsum_shift]; ring
      dsimp only [rZ, rpZ, u] at hcert hshift_eq habel_ex hloss_debt hrk_le
      linarith
  -- ==================== CASE C (`3 * u - 1 ≤ loss ≤ b - 1`, `d = loss + 1`) ====================
  · set d := loss + 1
    have hdlo : 3 * u ≤ d := by dsimp only [d]; omega
    have hdhi : d ≤ q / 2 := by dsimp only [d]; omega
    have hN2q : N.card ≤ 2 * q := by omega
    have hbill_Z : (billQ3 q loss N.card d : ℤ) + ((q + 3 : ℤ) - (N.card : ℤ)) ≤
        3 * (d : ℤ) + 3 * (u : ℤ) + 14 := by
      unfold billQ3; dsimp only
      have hnot0 : ¬ (loss = 0 ∧ q < N.card) := by omega
      rw [ite_eq_right hnot0]
      have hd_sub : d - (loss + 1) = 0 := by dsimp only [d]; omega
      rw [hd_sub, Nat.mul_zero, Nat.add_zero]
      by_cases hsm : N.card + d ≤ q + 3
      · have hh1 : max 1 (N.card + d - (q + 3)) = 1 := by omega
        have hNq : N.card ≤ q := by omega
        have hpeel0 : peelCap q N.card - peelCap q (N.card - 1) = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
        rw [hh1, hpeel0, Nat.add_zero]
        have hql : (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        omega
      · have hh_eq : max 1 (N.card + d - (q + 3)) = N.card + d - (q + 3) := by omega
        rw [hh_eq]
        have hpeel_le : peelCap q N.card - peelCap q (N.card - (N.card + d - (q + 3))) ≤ 4 + loss := by
          have := peelCap_le_of_le_two_q hN2q; omega
        omega
    -- Low-depth kills `k ≤ 2 * u`:
    by_cases hk_sm : k ≤ 2 * u
    · have hbud : U.card + billQ3 q loss N.card d ≤ q * d := by
        have h1 : (U.card : ℤ) + (billQ3 q loss N.card d : ℤ) ≤
            ((q + 3 : ℤ) * (k : ℤ) + (x : ℤ)) + (3 * (d : ℤ) + 3 * (u : ℤ) + 14 - ((q + 3 : ℤ) - (N.card : ℤ))) := by
          have hUnat : U.card ≤ (q + 3) * k + x := by rw [hU_eq]; omega
          have hUZ : (U.card : ℤ) ≤ ((q : ℤ) + 3) * (k : ℤ) + (x : ℤ) := by exact_mod_cast hUnat
          linarith
        have hNxZ : (N.card : ℤ) + (x : ℤ) ≤ (q + 3 : ℤ) + (d : ℤ) := by omega
        have hkZ : (k : ℤ) ≤ 2 * (u : ℤ) := by exact_mod_cast hk_sm
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdloZ : 3 * (u : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdlo
        have hdhiZ : 2 * (d : ℤ) ≤ (q : ℤ) := by omega
        have hu6Z : (6 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu6
        have htot : (U.card : ℤ) + (billQ3 q loss N.card d : ℤ) ≤ (q : ℤ) * (d : ℤ) := by
          nlinarith only [h1, hNxZ, hkZ, hql.1, hql.2, hdloZ, hdhiZ, hu6Z]
        exact_mod_cast htot
      have hcontra := low_depth_q3_noWideFan4_step free (by omega) hk1 sub disj stepL hdeg_ge
        hnoFan hnoWide (by omega) (by omega) hNpos hnq hsafe_or hbud
      dsimp only [T] at hshort; omega
    · -- `2 * u < k`: `SuperRelV` + `abel_superQ3_master` + `q3_caseC_phi_cert_u`!
      have hsum := closed_layer_super_relV_sum_q3_noWideFan4 (b := b) (d := d) (P := pLinC (q + 3) 1)
        free (by omega) hk1 (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        (by omega) (by omega) sub disj stepL hdeg_ge hnoFan hnoWide
        (pLinC_mono (q + 3) 1) hlow_global hshort hNpos hnq hsafe_or
      set gNat : ℕ → ℕ := gSuperQ3 q k b N.card loss d (pLinC (q + 3) 1)
      have hg_ell : ∀ j, 1 ≤ j → j ≤ k → 2 * (pLinC (q + 3) 1 (k - j + 1) - N.card) ≤ gNat j := by
        intro j hj1 hjk
        have hR_ell : ∀ R, k - j + 1 ≤ R → pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            ellTrue (q + 3) k R N.card loss (pLinC (q + 3) 1) j := by
          intro R hR
          unfold ellTrue; dsimp only
          by_cases hRt : R ≤ k - j
          · omega
          · rw [ite_eq_right hRt]
            rw [ite_eq_left hR]
            split_ifs
            · exact (le_max_right _ _).trans (le_max_left _ _)
            · exact le_max_right _ _
        unfold gNat gSuperQ3
        have ha_le : pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            max (ellTrue (q + 3) k (q - b) N.card loss (pLinC (q + 3) 1) j)
              (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) j) :=
          (hR_ell (q - b) (by dsimp only [b]; omega)).trans (le_max_left _ _)
        have hb_le : pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            max (ellTrue (q + 3) k b N.card loss (pLinC (q + 3) 1) j)
              (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) j) :=
          (hR_ell b (by dsimp only [b]; omega)).trans (le_max_left _ _)
        omega
      have habel := abel_superQ3_master (L := L) (q := q) (k := k) (shift := shift) (dTop := dTop)
        (nCard := N.card) (e := e) (x := x) (m2 := 2 * u) (fc := fc) (g := gNat)
        (by omega) hk1 hshift hdTop_le (by omega)
        (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
        (fun j hjk => hfc_mono j (by omega)) (fun j hjk => hfc_step j (by omega))
        (fun j => layerFanDeltaCount_le_pred D V q 3 L j)
        (fun j hj1 hjk => hIH j hj1 (by omega)) hU_eq hNx
        (fun j₁ j₂ _ hle _ => gSuperQ3_antitone_j (pLinC_mono (q + 3) 1) (by omega) hle)
        hg_ell hsum
      dsimp only at habel
      set g_ex : ℕ → ℤ := fun t => (gNat (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (N.card : ℤ))
      have hg_pt : ∀ t < 2 * u,
          ((dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) +
            (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)) -
            2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
            2 * (3 * (d : ℤ) + 3 * (u : ℤ) + 14) ≤ g_ex t := by
        intro t ht
        have hkt : k - (k - t) = t := by omega
        have hg_dp : (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) +
            (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) ≤ (gNat (k - t) : ℤ) := by
          unfold gNat gSuperQ3
          have : deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) +
              deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t) ≤
              max (ellTrue (q + 3) k (q - b) N.card loss (pLinC (q + 3) 1) (k - t))
                (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t)) +
              max (ellTrue (q + 3) k b N.card loss (pLinC (q + 3) 1) (k - t))
                (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t)) :=
            Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
          exact_mod_cast this
        have hsub1 : (dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) -
            (billQ3 q loss N.card d : ℤ) ≤
            (deltaQ3R q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3R; rw [hkt]; omega
        have hsub2 : (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ) -
            (billQ3 q loss N.card d : ℤ) ≤
            (deltaQ3R q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3R; rw [hkt]; omega
        have hp_eq : (pLinC (q + 3) 1 (t + 1) : ℤ) = ((q + 2 : ℕ) : ℤ) * (t : ℤ) + (q + 3 : ℤ) := by
          unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
          push_cast; ring
        dsimp only [g_ex]; rw [hp_eq]; linarith
      have hcert := q3_caseC_phi_cert_u hq77 hodd hdlo hdhi (g := g_ex) hg_pt
      have hx_quad : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤
          ((d - 1 : ℕ) : ℤ) * (d : ℤ) := by
        have hNle : (N.card : ℤ) - ((q + 3 : ℕ) : ℤ) ≤ (d : ℤ) - (x : ℤ) := by omega
        have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
        have h1 : 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤ 2 * ((d : ℤ) - (x : ℤ)) * (x : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
        have hsq : (0 : ℤ) ≤ ((x : ℤ) - (loss : ℤ)) * ((x : ℤ) - (loss : ℤ) - 1) := by
          have : (x : ℤ) ≤ (loss : ℤ) ∨ (loss : ℤ) + 1 ≤ (x : ℤ) := by omega
          rcases this with h | h
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · exact mul_nonneg (by linarith) (by linarith)
        have hd1Z : ((d - 1 : ℕ) : ℤ) = (loss : ℤ) := by dsimp only [d]; omega
        have hdZ : (d : ℤ) = (loss : ℤ) + 1 := by dsimp only [d]; omega
        rw [hdZ] at h1
        rw [hd1Z, hdZ]
        nlinarith only [h1, hsq]
      set rZ : ℤ := ((q + 3 : ℕ) : ℤ)
      have h2k_le : 2 * (k : ℤ) ≤ (q : ℤ) - 5 := by omega
      have heZ : (e : ℤ) = ((d - 1 : ℕ) : ℤ) + 1 := by dsimp only [d]; omega
      have hrk_le : 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ))) ≤
          rZ * ((q : ℤ) - 5) * (2 * rZ + (q : ℤ) - 5 + 4 * ((d - 1 : ℕ) : ℤ)) := by
        have h1 : 2 * (rZ * (k : ℤ)) ≤ rZ * ((q : ℤ) - 5) := by
          have := mul_le_mul_of_nonneg_left h2k_le (by positivity : (0 : ℤ) ≤ rZ)
          have hid : rZ * (2 * (k : ℤ)) = 2 * (rZ * (k : ℤ)) := by ring
          linarith
        have h2 : 2 * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ)) ≤ 2 * rZ + (q : ℤ) - 5 + 4 * ((d - 1 : ℕ) : ℤ) := by
          rw [heZ]; linarith
        have hp := mul_le_mul h1 h2 (by dsimp only [rZ]; omega) (mul_nonneg (by positivity) (by omega))
        have hid : 2 * (rZ * (k : ℤ)) * (2 * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ))) =
            4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ))) := by ring
        linarith
      dsimp only [rZ, g_ex, u] at habel hcert hx_quad hrk_le
      linarith

open Classical in
/-- **Strict Layer Exactness Trichotomy (`strict_layer_exactness`):**
If `|S(b_lim)| = (q + 3) * b_lim - shift - fc(b_lim)` (`1 ≤ b_lim ≤ q / 2`, `|L 1| = q + 3 - shift`)
AND `∀ i ∈ Icc 1 (b_lim - 1), ¬ HasWideFan4 (L i) (L (i + 1))`, then:
1. `|S(s)| = (q + 3) * s - shift - fc(s)` for EVERY `1 ≤ s ≤ b_lim`, and
2. `(L i).card = if HasMinFanDelta D V q 3 (L (i - 1)) (L i) then q + 2 else q + 3` for EVERY `2 ≤ i ≤ b_lim`! -/
theorem strict_layer_exactness {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift b_lim : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hb1 : 1 ≤ b_lim) (hblim : b_lim ≤ q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ b_lim + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ b_lim + 1 → 1 ≤ j → j ≤ b_lim + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ b_lim → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hfloor : ∀ s, 1 ≤ s → s ≤ b_lim →
      (q + 3) * s - shift - layerFanDeltaCount D V q 3 L s ≤ ((Icc 1 s).biUnion L).card)
    (hnoWide : ∀ i, 1 ≤ i → i < b_lim → ¬ HasWideFan4 D V q (L i) (L (i + 1)))
    (hexact_top : ((Icc 1 b_lim).biUnion L).card =
      (q + 3) * b_lim - shift - layerFanDeltaCount D V q 3 L b_lim) :
    (∀ s, 1 ≤ s → s ≤ b_lim →
      ((Icc 1 s).biUnion L).card = (q + 3) * s - shift - layerFanDeltaCount D V q 3 L s) ∧
    (∀ i, 2 ≤ i → i ≤ b_lim →
      (L i).card = if HasMinFanDelta D V q 3 (L (i - 1)) (L i) then q + 2 else q + 3) := by
  classical
  have hall_eq : ∀ s, 1 ≤ s → s ≤ b_lim →
      ((Icc 1 s).biUnion L).card = (q + 3) * s - shift - layerFanDeltaCount D V q 3 L s := by
    -- Downward induction on `b_lim - s`:
    intro s hs1 hsl
    suffices ∀ d, d ≤ b_lim - 1 →
        ((Icc 1 (b_lim - d)).biUnion L).card =
          (q + 3) * (b_lim - d) - shift - layerFanDeltaCount D V q 3 L (b_lim - d) by
      have h := this (b_lim - s) (by omega)
      rwa [show b_lim - (b_lim - s) = s by omega] at h
    intro d
    induction d with
    | zero => intro _; simpa using hexact_top
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      set m := b_lim - (d + 1)
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hmb : m < b_lim := by dsimp only [m]; omega
      have hm_succ : b_lim - d = m + 1 := by dsimp only [m]; omega
      rw [hm_succ] at hnext
      have hlo := hfloor m hm1 (by omega)
      by_contra hne
      have hstrict : (q + 3) * m - shift - layerFanDeltaCount D V q 3 L m < ((Icc 1 m).biUnion L).card := by
        omega
      by_cases hm_eq1 : m = 1
      · rw [hm_eq1, layerFanDeltaCount_one, Nat.mul_one, Nat.sub_zero, Icc_self, singleton_biUnion, hL1_eq] at hstrict
        omega
      · have hm2 : 2 ≤ m := by omega
        by_cases hfan : HasMinFanDelta D V q 3 (L m) (L (m + 1))
        · obtain ⟨N', _, hN'fan⟩ := hfan
          have hTcard : (L (m + 1)).card = q + 2 := by have := hN'fan.2.2.2.2.2.1; omega
          have hfc_next := layerFanDeltaCount_succ_of_fan D V q 3 L hm1 ⟨N', ‹_›, hN'fan⟩
          have hdisj_m1 : Disjoint (L (m + 1)) ((Icc 1 m).biUnion L) :=
            disjoint_right.mpr fun y hy hym => by
              obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
              exact disjoint_left.mp (disj (m + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
                (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hym hyi
          have hcard_m1 : ((Icc 1 (m + 1)).biUnion L).card = ((Icc 1 m).biUnion L).card + (L (m + 1)).card := by
            have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
              ext i; simp only [mem_Icc, mem_insert]; omega
            rw [heq, biUnion_insert, card_union_of_disjoint hdisj_m1]; omega
          have hfc_le : layerFanDeltaCount D V q 3 L m ≤ m - 1 := layerFanDeltaCount_le_pred D V q 3 L m
          have hmul : (q + 3) * (m + 1) = (q + 3) * m + (q + 3) := by ring
          have hsub_le : shift + layerFanDeltaCount D V q 3 L m ≤ (q + 3) * m := by
            have : (q + 3) * m = q * m + 3 * m := by ring
            have : m ≤ q * m := Nat.le_mul_of_pos_left _ (by omega)
            omega
          rw [hcard_m1, hTcard, hfc_next, hmul] at hnext; omega
        · set k := m - 1
          have hkm : k + 1 = m := by dsimp only [k]; omega
          have hkm2 : k + 2 = m + 1 := by omega
          exact excess_drop_step_contra (L := L) (q := q) (shift := shift) (k := k)
            hq77 hodd free reg hshift (by omega) (by omega)
            (fun i hi1 hik => sub i hi1 (by omega))
            (fun i j hi1 hik hj1 hjk hne' => disj i j hi1 (by omega) hj1 (by omega) hne')
            (fun i hi1 hik => stepL i hi1 (by omega))
            (fun j hj1 hjk => hfloor j hj1 (by omega))
            (by rw [hkm, hkm2]; exact hfan)
            (by rw [hkm, hkm2]; exact hnoWide m hm1 hmb)
            (by rw [hkm]; exact hstrict)
            (by rw [hkm2]; exact hnext)
  refine ⟨hall_eq, fun i hi2 hib => ?_⟩
  have hi_eq := hall_eq i (by omega) hib
  have hp_eq := hall_eq (i - 1) (by omega) (by omega)
  have hdisj_i : Disjoint (L i) ((Icc 1 (i - 1)).biUnion L) :=
    disjoint_right.mpr fun y hy hyi => by
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
      exact disjoint_left.mp (disj i a (by omega) (by omega) (mem_Icc.mp ha).1
        (by have := (mem_Icc.mp ha).2; omega) (by have := (mem_Icc.mp ha).2; omega)) hyi hya
  have hcard_i : ((Icc 1 i).biUnion L).card = ((Icc 1 (i - 1)).biUnion L).card + (L i).card := by
    have heq : Icc 1 i = insert i (Icc 1 (i - 1)) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    rw [heq, biUnion_insert, card_union_of_disjoint hdisj_i]; omega
  have hmul : (q + 3) * i = (q + 3) * (i - 1) + (q + 3) := by
    rw [← Nat.mul_add_one, show i - 1 + 1 = i by omega]
  have hsub_le : shift + layerFanDeltaCount D V q 3 L (i - 1) ≤ (q + 3) * (i - 1) := by
    have := layerFanDeltaCount_le_pred D V q 3 L (i - 1)
    have : (q + 3) * (i - 1) = q * (i - 1) + 3 * (i - 1) := by ring
    have : (i - 1) ≤ q * (i - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  split_ifs with hfan
  · have hfc := layerFanDeltaCount_succ_of_fan D V q 3 L (s := i - 1) (by omega) (by
      rwa [show i - 1 + 1 = i by omega])
    rw [show i - 1 + 1 = i by omega] at hfc
    rw [hcard_i, hp_eq, hfc, hmul] at hi_eq; omega
  · have hfc := layerFanDeltaCount_succ_of_not_fan D V q 3 L (s := i - 1) (by omega) (by
      rwa [show i - 1 + 1 = i by omega])
    rw [show i - 1 + 1 = i by omega] at hfc
    rw [hcard_i, hp_eq, hfc, hmul] at hi_eq; omega

/-! ### 3. Pillar 1 — Interior Drop-Base Annihilation & Universal Backward-Ball Disjointness -/

/-- Pure-`ℕ` 3-term binomial lower bound on `6 * q ^ m` (`1 ≤ q`, `3 ≤ m`):
`(q - 1) ^ (m - 3) * (6 (q - 1)^3 + 6 m (q - 1)^2 + 3 m (m - 1) (q - 1) + m (m - 1) (m - 2)) ≤ 6 * q ^ m`. -/
private theorem binomial_three_term_nat {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ m, 3 ≤ m →
      (q - 1) ^ (m - 3) *
        (6 * (q - 1) ^ 3 + 6 * m * (q - 1) ^ 2 + 3 * m * (m - 1) * (q - 1) + m * (m - 1) * (m - 2)) ≤
        6 * q ^ m := by
  intro m hm3
  induction m, hm3 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul]
    set a := q - 1
    have hq_eq : q = a + 1 := by dsimp only [a]; omega
    rw [hq_eq]; ring_nf; exact le_rfl
  | succ m hm3 ih =>
    set a := q - 1
    have hq_eq : q = a + 1 := by dsimp only [a]; omega
    have hstep_poly :
        a * (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
              (m + 1) * (m + 1 - 1) * (m + 1 - 2)) ≤
          q * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2)) := by
      have hm1 : m + 1 - 1 = m := by omega
      have hm2 : m + 1 - 2 = m - 1 := by omega
      rw [hm1, hm2, hq_eq]
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
      have hmnn : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
        have h1 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have h2 : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
        have h3 : (0 : ℤ) ≤ (m : ℤ) - 2 := by omega
        positivity
      have hid : ((a : ℤ) + 1) * (6 * (a : ℤ) ^ 3 + 6 * (m : ℤ) * (a : ℤ) ^ 2 +
            3 * (m : ℤ) * ((m : ℤ) - 1) * (a : ℤ) + (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)) -
          (a : ℤ) * (6 * (a : ℤ) ^ 3 + 6 * ((m : ℤ) + 1) * (a : ℤ) ^ 2 +
            3 * ((m : ℤ) + 1) * (m : ℤ) * (a : ℤ) + ((m : ℤ) + 1) * (m : ℤ) * ((m : ℤ) - 1)) =
          (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by ring
      linarith
    have hpow : a ^ (m + 1 - 3) = a ^ (m - 3) * a := by
      rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]
    calc a ^ (m + 1 - 3) *
          (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
            (m + 1) * (m + 1 - 1) * (m + 1 - 2))
        = a ^ (m - 3) * (a * (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
            (m + 1) * (m + 1 - 1) * (m + 1 - 2))) := by rw [hpow, Nat.mul_assoc]
      _ ≤ a ^ (m - 3) * (q * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2))) :=
          Nat.mul_le_mul_left _ hstep_poly
      _ = q * (a ^ (m - 3) * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2))) := by ring
      _ ≤ q * (6 * q ^ m) := Nat.mul_le_mul_left q ih
      _ = 6 * q ^ (m + 1) := by rw [pow_succ]; ring

/-- Pure `AboveDiagonalAll` exponential contraction of `D_t := q * q - |puncture D W u₀ (t + 1)|`:
if every `x ∈ ball D W u₀ s` (`s < t_max`, `t_max < q`) has `q + 1 ≤ (outN D W x).card`, then
`q ^ t * (q * q - (puncture D W u₀ (t + 1)).card) ≤ (q - 1) ^ t * ((q - 1) * q)`
for all `t < t_max`. -/
private theorem above_diag_ball_recurrence {D : CH.Digraph} {W : Finset ℕ} {q u₀ t_max : ℕ}
    (hq2 : 2 ≤ q) (htq : t_max < q) (free : QFree D W q) (hu₀ : u₀ ∈ W)
    (hdeg : ∀ s < t_max, ∀ x ∈ ball D W u₀ s, q + 1 ≤ (outN D W x).card) :
    ∀ t < t_max,
      q ^ t * (q * q - (puncture D W u₀ (t + 1)).card) ≤
        (q - 1) ^ t * ((q - 1) * q) := by
  classical
  intro t
  induction t with
  | zero =>
    intro h0
    simp only [pow_zero, one_mul, Nat.zero_add]
    have h1 : (puncture D W u₀ 1).card = (outN D W u₀).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu₀]
    have hdu := hdeg 0 h0 u₀ (self_mem_ball hu₀)
    have hmul : (q - 1) * q + q = q * q := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.add_sub_cancel]; ring
    rw [h1]; omega
  | succ t ih =>
    intro ht1
    have ih' := ih (by omega)
    set S := puncture D W u₀ (t + 1)
    set Lnxt := bfs D W u₀ (t + 2)
    have hcard_next : (puncture D W u₀ (t + 2)).card = S.card + Lnxt.card :=
      puncture_next_card D W u₀ (t + 1)
    by_cases hfull : q * q ≤ (puncture D W u₀ (t + 2)).card
    · have h0 : q * q - (puncture D W u₀ (t + 2)).card = 0 := by omega
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · have hstep_ineq : q * (q * q - (S.card + Lnxt.card)) ≤
          (q - 1) * (q * q - S.card) := by
        by_cases ha_big : q ≤ Lnxt.card
        · zify [show S.card + Lnxt.card ≤ q * q by omega,
                show S.card ≤ q * q by omega, show 1 ≤ q by omega]
          have h1 : (q : ℤ) ≤ (Lnxt.card : ℤ) := by exact_mod_cast ha_big
          have hS0 : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg _
          have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg _
          nlinarith only [h1, hS0, hq0]
        · have ha_lt : Lnxt.card < q := by omega
          have hSne : S.Nonempty := by
            have h1 : (puncture D W u₀ 1).card ≤ S.card := card_le_card (puncture_mono (by omega))
            have h2 : (puncture D W u₀ 1).card = (outN D W u₀).card := by
              rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu₀]
            have h3 := hdeg 0 (by omega) u₀ (self_mem_ball hu₀)
            exact card_pos.mp (by omega)
          have hSV : S ⊆ W := fun x hx => puncture_sub hu₀ hx
          have hpu : puncture D W u₀ (t + 2) = S ∪ Lnxt := by
            dsimp only [S, Lnxt]; unfold puncture
            have hIcc : Icc 1 (t + 2) = insert (t + 2) (Icc 1 (t + 1)) := by
              ext i; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, biUnion_insert, union_comm]
          have hSdeg : ∀ x ∈ S, q - Lnxt.card ≤ (outN D S x).card := by
            intro x hx
            have hxB : x ∈ ball D W u₀ (t + 1) := by
              rw [ball_eq_insert_puncture hu₀ (t + 1)]; exact mem_insert_of_mem hx
            have hdx := hdeg (t + 1) ht1 x hxB
            have hsplit : outN D W x ⊆ outN D S x ∪ Lnxt := by
              intro y hy
              have hy2 : y ∈ puncture D W u₀ (t + 2) :=
                puncture_step (k := t + 1) free hu₀ (by omega) hx hy
              rw [hpu] at hy2
              rcases mem_union.mp hy2 with hyS | hyL
              · exact mem_union_left _ (mem_outN.mpr ⟨hyS, (mem_outN.mp hy).2⟩)
              · exact mem_union_right _ hyL
            have hc := hdx.trans ((card_le_card hsplit).trans (card_union_le _ _))
            omega
          have hbig := above_diagonal_all (q := q) (r := q - Lnxt.card) (by omega)
            D S hSne hSdeg (free.mono_set hSV)
          zify [show S.card + Lnxt.card ≤ q * q by omega,
                show S.card ≤ q * q by omega, show 1 ≤ q by omega,
                show Lnxt.card ≤ q by omega] at hbig ⊢
          nlinarith only [hbig]
      calc q ^ (t + 1) * (q * q - (puncture D W u₀ (t + 2)).card)
          = q ^ t * (q * (q * q - (S.card + Lnxt.card))) := by rw [hcard_next, pow_succ]; ring
        _ ≤ q ^ t * ((q - 1) * (q * q - S.card)) := Nat.mul_le_mul_left _ hstep_ineq
        _ = (q - 1) * (q ^ t * (q * q - S.card)) := by ring
        _ ≤ (q - 1) * ((q - 1) ^ t * ((q - 1) * q)) := Nat.mul_le_mul_left _ ih'
        _ = (q - 1) ^ (t + 1) * ((q - 1) * q) := by rw [pow_succ]; ring

/-- **Pillar 1 — Interior Drop-Base Back-Arc Annihilation (`interior_no_backarc_q3_ge_77`):**
At ANY interior drop-base `L j` (`2 ≤ j ≤ q / 2`, `|U_{j - 1}| ≤ (q / 2 - 2) * (q + 3)`,
`|L (j - 1)| ≤ q + 3`, `HasMinFanDelta (L (j - 1)) (L j)`, `|L j| = q + 2`, `M_j ⊆ L j` of size
`q + 1`, `z₀ ∈ L j \ M_j`), `z₀` sends **ZERO** arcs into `U_j = (Icc 1 (j - 1)).biUnion L`! -/
theorem interior_no_backarc_q3_ge_77 {D : CH.Digraph} {V M_j : Finset ℕ} {L : ℕ → Finset ℕ}
    {q j z0 : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hj2 : 2 ≤ j) (_hjb : j ≤ q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ j + 1 → L i ⊆ V)
    (_disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ j + 1 → 1 ≤ i₂ → i₂ ≤ j + 1 → i₁ ≠ i₂ → Disjoint (L i₁) (L i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ j → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 3))
    (hprev_card : (L (j - 1)).card ≤ q + 3)
    (hprev_fan : HasMinFanDelta D V q 3 (L (j - 1)) (L j))
    (hLj_card : (L j).card = q + 2)
    (hMj_sub : M_j ⊆ L j) (hMj_card : M_j.card = q + 1)
    (hz0 : z0 ∈ L j \ M_j) :
    Disjoint (outN D V z0) ((Icc 1 (j - 1)).biUnion L) := by
  classical
  obtain ⟨Nprev, hNprev_sub, hNprev_fan⟩ := hprev_fan
  have hz0_Lj : z0 ∈ L j := (mem_sdiff.mp hz0).1
  have hz0_V : z0 ∈ V := sub j (by omega) (by omega) hz0_Lj
  have hLj_eq : L j = insert z0 M_j := by
    have hsub_ins : insert z0 M_j ⊆ L j := insert_subset hz0_Lj hMj_sub
    have hcard_ins : (insert z0 M_j).card = q + 2 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hz0).2, hMj_card]
    exact (eq_of_subset_of_card_le hsub_ins (by omega)).symm
  -- No short walk (`≤ q - 7`) from `z0` can reach `Nprev`!
  have hno_hit_Nprev : ∀ x ∈ Nprev, ∀ m, m + 7 ≤ q → ¬ Walk D V z0 x m := by
    intro x hx m hm wk
    exact minFan3_no_short_walk_T_to_N' (by omega) free reg hNprev_fan hz0_Lj hx (by omega) wk
  set U_prev := (Icc 1 (j - 2)).biUnion L
  set R_prev := L (j - 1) \ Nprev
  have hR_le2 : R_prev.card ≤ 2 := by
    have := card_sdiff_add_card_eq_card hNprev_sub
    have := hNprev_fan.2.2.2.1
    dsimp only [R_prev]; omega
  refine disjoint_left.mpr fun u1 hu1_out hu1_Uj => ?_
  have hz0_u1 : D z0 u1 = true := (mem_outN.mp hu1_out).2
  have hu1_V : u1 ∈ V := (mem_outN.mp hu1_out).1
  have hu1_not_Nprev : u1 ∉ Nprev := fun hm =>
    hno_hit_Nprev u1 hm 1 (by omega) (.step hu1_V hz0_u1 (.refl u1))
  -- Step 1: Produce `uStar ∈ U_prev` reachable from `z0` in `≤ 2` steps!
  have hex_uStar : ∃ uStar ∈ U_prev, ∃ l ≤ 2, Walk D V z0 uStar l := by
    obtain ⟨i, hi, hu1i⟩ := mem_biUnion.mp hu1_Uj
    obtain ⟨hi1, hij1⟩ := mem_Icc.mp hi
    by_cases hi_lt : i ≤ j - 2
    · exact ⟨u1, mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hi_lt⟩, hu1i⟩, 1, by omega,
        .step hu1_V hz0_u1 (.refl u1)⟩
    · have hi_eq : i = j - 1 := by omega
      have hu1_Lprev : u1 ∈ L (j - 1) := hi_eq ▸ hu1i
      have hu1_R : u1 ∈ R_prev := mem_sdiff.mpr ⟨hu1_Lprev, hu1_not_Nprev⟩
      have hsub_out : outN D V u1 \ U_prev ⊆ R_prev.erase u1 ∪ M_j := by
        intro y hy
        obtain ⟨hy_out, hy_notU⟩ := mem_sdiff.mp hy
        have hyV : y ∈ V := (mem_outN.mp hy_out).1
        have hu1y : D u1 y = true := (mem_outN.mp hy_out).2
        have hy_step := stepL (j - 1) (by omega) (by omega) u1 hu1_Lprev hy_out
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy_step
        obtain ⟨ha1, haj⟩ := mem_Icc.mp ha
        have haj' : a ≤ j := by omega
        by_cases ha_prev : a ≤ j - 2
        · exact (hy_notU (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩)).elim
        · by_cases ha_j1 : a = j - 1
          · have hyL : y ∈ L (j - 1) := ha_j1 ▸ hya
            have hyne : y ≠ u1 := fun he => loopfree free (by omega) hu1_V (he ▸ hu1y)
            have hyNotN : y ∉ Nprev := fun hm =>
              hno_hit_Nprev y hm 2 (by omega) (.step hu1_V hz0_u1 (.step hyV hu1y (.refl y)))
            exact mem_union_left _ (mem_erase.mpr ⟨hyne, mem_sdiff.mpr ⟨hyL, hyNotN⟩⟩)
          · have ha_j : a = j := by omega
            have hyLj : y ∈ L j := ha_j ▸ hya
            rw [hLj_eq, mem_insert] at hyLj
            rcases hyLj with hy_eq | hyM
            · rw [hy_eq] at hu1y
              exact (free z0 2 (by omega) (by omega)
                (.step hu1_V hz0_u1 (.step hz0_V hu1y (.refl z0)))).elim
            · exact mem_union_right _ hyM
      have hcard_diff := card_le_card hsub_out
      have hcard_rhs : (R_prev.erase u1 ∪ M_j).card ≤ q + 2 := by
        have h1 := card_union_le (R_prev.erase u1) M_j
        have h2 : (R_prev.erase u1).card = R_prev.card - 1 := card_erase_of_mem hu1_R
        omega
      have hreg_u1 := reg u1 hu1_V
      have hex_in : (outN D V u1 ∩ U_prev).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        have hsub_s : outN D V u1 ⊆ outN D V u1 \ U_prev := fun y hy =>
          mem_sdiff.mpr ⟨hy, fun hU => by
            have : y ∈ outN D V u1 ∩ U_prev := mem_inter.mpr ⟨hy, hU⟩
            rw [h0] at this; exact notMem_empty y this⟩
        have := card_le_card hsub_s; omega
      obtain ⟨uStar, huStar⟩ := hex_in
      obtain ⟨huStar_out, huStar_U⟩ := mem_inter.mp huStar
      exact ⟨uStar, huStar_U, 2, le_rfl,
        .step hu1_V hz0_u1 (.step (mem_outN.mp huStar_out).1 (mem_outN.mp huStar_out).2 (.refl uStar))⟩
  obtain ⟨uStar, huStar_U, lStar, hlStar, wkStar⟩ := hex_uStar
  have hU_sub_V : U_prev ⊆ V := biUnion_subset.mpr fun i hi =>
    sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  -- Step 2: Every `x ∈ ball D U_prev uStar s` (`s < q - 10`) has `(outN D U_prev x).card ≥ q + 1`!
  have hdeg_U : ∀ s < q - 10, ∀ x ∈ ball D U_prev uStar s, q + 1 ≤ (outN D U_prev x).card := by
    intro s hs x hxB
    obtain ⟨hxU, m, hms, wk_x⟩ := mem_ball.mp hxB
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    have hxV : x ∈ V := hU_sub_V hxU
    have hsplit : outN D V x ⊆ outN D U_prev x ∪ R_prev := by
      intro y hy
      have hyV : y ∈ V := (mem_outN.mp hy).1
      have hxy : D x y = true := (mem_outN.mp hy).2
      have hst := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) x hxi hy
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hst
      obtain ⟨ha1, hai1⟩ := mem_Icc.mp ha
      by_cases ha_prev : a ≤ j - 2
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩, hxy⟩)
      · have ha_eq : a = j - 1 := by have := (mem_Icc.mp hi).2; omega
        have hyL : y ∈ L (j - 1) := ha_eq ▸ hya
        have hyNotN : y ∉ Nprev := fun hm =>
          hno_hit_Nprev y hm (lStar + m + 1) (by omega)
            ((wkStar.append (wk_x.mono hU_sub_V)).snoc hyV hxy)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hyL, hyNotN⟩)
    have hc := (reg x hxV).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  -- Step 3: Apply `above_diag_ball_recurrence` at `t = q - 11` (`t + 1 = q - 10`) + `binomial_three_term_nat`!
  have hrec := above_diag_ball_recurrence (D := D) (W := U_prev) (q := q) (u₀ := uStar) (t_max := q - 10)
    (by omega) (by omega) (free.mono_set hU_sub_V) huStar_U hdeg_U (q - 11) (by omega)
  rw [show q - 11 + 1 = q - 10 by omega] at hrec
  have hSp_le : (puncture D U_prev uStar (q - 10)).card ≤ U_prev.card :=
    card_le_card (fun x hx => puncture_sub huStar_U hx)
  set m := q - 11
  set Den := 6 * (q - 1) ^ 3 + 6 * m * (q - 1) ^ 2 + 3 * m * (m - 1) * (q - 1) + m * (m - 1) * (m - 2)
  have hbin := binomial_three_term_nat (q := q) (by omega) m (by dsimp only [m]; omega)
  have hD_le : q * q - U_prev.card ≤ q * q - (puncture D U_prev uStar (q - 10)).card :=
    Nat.sub_le_sub_left hSp_le _
  have hmul_D := Nat.mul_le_mul_left (q ^ m) hD_le
  have hrec' : q ^ m * (q * q - U_prev.card) ≤ (q - 1) ^ m * ((q - 1) * q) :=
    hmul_D.trans hrec
  have hmul6 : (q - 1) ^ (m - 3) * (Den * (q * q - U_prev.card)) ≤
      (q - 1) ^ (m - 3) * (6 * (q - 1) ^ 3 * ((q - 1) * q)) := by
    calc (q - 1) ^ (m - 3) * (Den * (q * q - U_prev.card))
        = ((q - 1) ^ (m - 3) * Den) * (q * q - U_prev.card) := by ring
      _ ≤ (6 * q ^ m) * (q * q - U_prev.card) := Nat.mul_le_mul_right _ hbin
      _ = 6 * (q ^ m * (q * q - U_prev.card)) := by ring
      _ ≤ 6 * ((q - 1) ^ m * ((q - 1) * q)) := Nat.mul_le_mul_left 6 hrec'
      _ = (q - 1) ^ (m - 3) * (6 * (q - 1) ^ 3 * ((q - 1) * q)) := by
          have hp : (q - 1) ^ m = (q - 1) ^ (m - 3) * (q - 1) ^ 3 := by
            rw [← pow_add, Nat.sub_add_cancel (by dsimp only [m]; omega)]
          rw [hp]; ring
  have hpow_pos : 0 < (q - 1) ^ (m - 3) := pow_pos (by omega) _
  have hDen_le : Den * (q * q - U_prev.card) ≤ 6 * (q - 1) ^ 3 * ((q - 1) * q) :=
    Nat.le_of_mul_le_mul_left hmul6 hpow_pos
  -- Plug in `2 * U_prev.card ≤ (q - 5) * (q + 3)` and evaluate our degree-5 positive polynomial in `v = q - 77`!
  have h2U_le : 2 * U_prev.card ≤ (q - 5) * (q + 3) := by
    have : 2 * (q / 2 - 2) = q - 5 := by omega
    calc 2 * U_prev.card ≤ 2 * ((q / 2 - 2) * (q + 3)) := Nat.mul_le_mul_left 2 hU_prev_card
      _ = (2 * (q / 2 - 2)) * (q + 3) := by ring
      _ = (q - 5) * (q + 3) := by rw [this]
  have h2UZ : 2 * (U_prev.card : ℤ) ≤ ((q : ℤ) - 5) * ((q : ℤ) + 3) := by
    have hZ : ((2 * U_prev.card : ℕ) : ℤ) ≤ (((q - 5) * (q + 3) : ℕ) : ℤ) := by exact_mod_cast h2U_le
    push_cast at hZ
    rw [Nat.cast_sub (by omega : 5 ≤ q)] at hZ
    push_cast at hZ; exact hZ
  have hU_lt : U_prev.card ≤ q * q := by
    have hq77Z : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
    zify; nlinarith only [h2UZ, hq77Z]
  have hDenZ : (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 5) * ((q : ℤ) + 3)) ≤
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by
    have h1 : (Den : ℤ) * (2 * ((q * q - U_prev.card : ℕ) : ℤ)) ≤
        12 * (((q - 1 : ℕ) : ℤ) ^ 3 * (((q - 1 : ℕ) : ℤ) * (q : ℤ))) := by
      have hZ : ((Den * (q * q - U_prev.card) : ℕ) : ℤ) ≤
          ((6 * (q - 1) ^ 3 * ((q - 1) * q) : ℕ) : ℤ) := by exact_mod_cast hDen_le
      push_cast at hZ; linarith
    have h2 : 2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 5) * ((q : ℤ) + 3) ≤
        2 * ((q * q - U_prev.card : ℕ) : ℤ) := by
      rw [Nat.cast_sub hU_lt]; push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Den)
    have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hq1Z] at h1
    have hid : 12 * (((q : ℤ) - 1) ^ 3 * (((q : ℤ) - 1) * (q : ℤ))) =
        12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by ring
    linarith
  set v : ℤ := (q : ℤ) - 77
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hDen_cast : (Den : ℤ) = 6 * ((q : ℤ) - 1) ^ 3 + 6 * ((q : ℤ) - 11) * ((q : ℤ) - 1) ^ 2 +
      3 * ((q : ℤ) - 11) * ((q : ℤ) - 12) * ((q : ℤ) - 1) +
      ((q : ℤ) - 11) * ((q : ℤ) - 12) * ((q : ℤ) - 13) := by
    dsimp only [Den, m]
    have h1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have h2 : ((q - 11 : ℕ) : ℤ) = (q : ℤ) - 11 := Nat.cast_sub (by omega)
    have h3 : ((q - 11 - 1 : ℕ) : ℤ) = (q : ℤ) - 12 := by omega
    have h4 : ((q - 11 - 2 : ℕ) : ℤ) = (q : ℤ) - 13 := by omega
    push_cast [h1, h2, h3, h4]; ring
  have hqZ : (q : ℤ) = v + 77 := by dsimp only [v]; ring
  have hpoly : (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 5) * ((q : ℤ) + 3)) -
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) =
      4 * v ^ 5 + 1416 * v ^ 4 + 199780 * v ^ 3 + 14034624 * v ^ 2 + 490598728 * v + 6821376912 := by
    rw [hDen_cast, hqZ]; ring
  have hpos : (0 : ℤ) < (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 5) * ((q : ℤ) + 3)) -
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by rw [hpoly]; positivity
  linarith

/-- **Universal Backward-Ball Disjointness (`setBall2_L2_disj_PU`):**
For ANY `w ∈ U_j ∪ {z_other}` reached from `z` in `≤ b + 1` steps (`b = q / 2`), where
`|U_j| ≤ (b - 2) * (q + 3)`, `IsMinFanDelta M_j L1` (`|M_j| = q + 1`), `N1 ⊆ L1` with
`IsMinFanDelta N1 L2`, and `∀ x ∈ L1, x ∉ N1 → outN D V x ⊆ N1 ∪ L2`,
`w` CANNOT lie in `setBall2 D V L2 (b - 1)`! -/
theorem setBall2_L2_disj_PU {D : CH.Digraph} {V U_j M_j L1 L2 N1 : Finset ℕ}
    {q z z_other w : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hUV : U_j ⊆ V) (hUcard : U_j.card ≤ (q / 2 - 2) * (q + 3))
    (hfanM : IsMinFanDelta D V q 3 M_j L1) (hMcard : M_j.card = q + 1)
    (hN1L1 : N1 ⊆ L1) (hfan1 : IsMinFanDelta D V q 3 N1 L2)
    (hL1_cl : ∀ x ∈ L1, x ∉ N1 → outN D V x ⊆ N1 ∪ L2)
    (hU_out : ∀ x ∈ U_j, outN D V x ⊆ U_j ∪ M_j ∪ {z, z_other})
    (hzo_out : outN D V z_other ⊆ U_j ∪ M_j ∪ {z, z_other} ∪ L1)
    (hzV : z ∈ V) (hzoV : z_other ∈ V) (hw : w ∈ U_j ∪ {z_other})
    (hwalk_zw : ∃ l ≤ q / 2 + 1, Walk D V z w l) :
    w ∉ setBall2 D V L2 (q / 2 - 1) := by
  classical
  set b := q / 2
  have hq_eq : q = 2 * b + 1 := by dsimp only [b]; omega
  have hwV : w ∈ V := by
    rcases mem_union.mp hw with hU | hzo
    · exact hUV hU
    · rw [mem_singleton.mp hzo]; exact hzoV
  intro hw_ball
  obtain ⟨t2, ht2L2, m0, hm0, wk_t2w⟩ := setBall2_walk hfan1.2.1 (b - 1) w hw_ball
  obtain ⟨lzw, hlzw, wk_zw⟩ := hwalk_zw
  have hL1card : L1.card = q + 2 := by have := hfanM.2.2.2.2.2.1; omega
  have hN1card_le : N1.card ≤ q + 2 := (card_le_card hN1L1).trans hL1card.le
  let V1 := N1.filter (fun v => (outN D N1 v).card = 1)
  obtain ⟨hV1ge, _⟩ : q - 1 ≤ V1.card ∧ (N1 \ V1).card ≤ 3 :=
    minFan3_V1_card_ge_of_card_le_q2 (by omega) free hfan1 hN1card_le
  -- Every `x ∈ L1` reaches `V1(N1)` in `≤ 2` steps inside `V`!
  have hL1_to_V1 : ∀ x ∈ L1, ∃ v₁ ∈ V1, ∃ r ≤ 2, Walk D V x v₁ r := by
    intro x hx
    by_cases hN1_eq1 : N1.card = q + 1
    · have hmin1 := minFan3_sinkFree (by omega) hfan1
      have hd1_all := qfree_card_succ_outdeg_one (by omega) (free.mono_set hfan1.1) hN1_eq1 hmin1
      by_cases hxN1 : x ∈ N1
      · exact ⟨x, mem_filter.mpr ⟨hxN1, hd1_all x hxN1⟩, 0, by omega, .refl x⟩
      · have hclx := hL1_cl x hx hxN1
        have hL2card : L2.card = q + 2 := by have := hfan1.2.2.2.2.2.1; omega
        have hexN1 : (outN D N1 x).Nonempty := by
          by_contra h0
          rw [not_nonempty_iff_eq_empty] at h0
          have hsub2 : outN D V x ⊆ L2 := fun y hy => by
            rcases mem_union.mp (hclx hy) with hyN1 | hyL2
            · have : y ∈ outN D N1 x := mem_outN.mpr ⟨hyN1, (mem_outN.mp hy).2⟩
              rw [h0] at this; exact (notMem_empty y this).elim
            · exact hyL2
          have := (reg x (hfanM.2.1 hx)).ge.trans (card_le_card hsub2); omega
        obtain ⟨y, hy⟩ := hexN1
        obtain ⟨hyN1, hxy⟩ := mem_outN.mp hy
        exact ⟨y, mem_filter.mpr ⟨hyN1, hd1_all y hyN1⟩, 1, by omega,
          .step (hfan1.1 hyN1) hxy (.refl y)⟩
    · have hN1_eq2 : N1.card = q + 2 := by have := hfan1.2.2.2.1; omega
      have hN1_eq_L1 : N1 = L1 := eq_of_subset_of_card_le hN1L1 (by omega)
      have hxN1 : x ∈ N1 := hN1_eq_L1.symm ▸ hx
      obtain ⟨v₁, hv₁N1, hd1, r, hr2, wkr⟩ :=
        minFan3_dist_V1_le_two_of_card_le_q2 (by omega) free hfan1 hN1card_le hxN1
      exact ⟨v₁, mem_filter.mpr ⟨hv₁N1, hd1⟩, r, hr2, wkr.mono hfan1.1⟩
  -- Pick any `v1_0 ∈ V1(N1)` (complete to `L2`, and `M_j` is complete to `L1 ⊇ V1`!):
  obtain ⟨v1_0, hv1_0⟩ := card_pos.mp (by omega : 0 < V1.card)
  have hv1_0N1 : v1_0 ∈ N1 := (mem_filter.mp hv1_0).1
  have hv1_0d1 : (outN D N1 v1_0).card = 1 := (mem_filter.mp hv1_0).2
  have hv1_0_t2 : D v1_0 t2 = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv1_0N1 hv1_0d1 ht2L2)).2
  have hM_deg1 : ∀ y ∈ M_j, (outN D M_j y).card = 1 :=
    qfree_card_succ_outdeg_one (by omega) (free.mono_set hfanM.1) hMcard (minFan3_sinkFree (by omega) hfanM)
  -- No `y ∈ M_j` lies in `ball D V w (b - 1)`:
  have hno_M : ∀ y ∈ M_j, y ∉ ball D V w (b - 1) := by
    intro y hyM hyB
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp hyB
    have hy_v1 : D y v1_0 = true :=
      (mem_outN.mp (minFan3_V1_complete_T hfanM reg hyM (hM_deg1 y hyM) (hN1L1 hv1_0N1))).2
    exact free y (m0 + s + 1 + 1) (by omega) (by omega)
      (.step (hfan1.1 hv1_0N1) hy_v1 (.step (hfan1.2.1 ht2L2) hv1_0_t2 (wk_t2w.append wks)))
  -- No arc `u → z` from `u ∈ ball D V w (b - 2)`!
  have hno_arc_z : ∀ u ∈ ball D V w (b - 2), D u z ≠ true := by
    intro u huB huz
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp huB
    exact free z (lzw + s + 1) (by omega) (by omega) ((wk_zw.append wks).snoc hzV huz)
  -- Also no arc `z_other → x ∈ L1` if `z_other ∈ ball D V w (b - 3)`:
  have hno_zo_L1_early : z_other ∈ ball D V w (b - 3) → ∀ x ∈ L1, D z_other x ≠ true := by
    intro hzoB x hxL1 hzox
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp hzoB
    obtain ⟨v₁, hv₁V1, r, hr2, wkr⟩ := hL1_to_V1 x hxL1
    have hv₁N1 : v₁ ∈ N1 := (mem_filter.mp hv₁V1).1
    have hv₁d1 : (outN D N1 v₁).card = 1 := (mem_filter.mp hv₁V1).2
    have hv₁t2 : D v₁ t2 = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv₁N1 hv₁d1 ht2L2)).2
    have hcyc := ((wk_t2w.append wks).snoc (hfanM.2.1 hxL1) hzox).append (wkr.snoc (hfan1.2.1 ht2L2) hv₁t2)
    exact free t2 (m0 + s + 1 + (r + 1)) (by omega) (by omega) hcyc
  -- And if `z_other ∈ ball D V w (b - 2)`, `z_other` cannot hit `V1`:
  have hno_zo_V1 : z_other ∈ ball D V w (b - 2) → ∀ v₁ ∈ V1, D z_other v₁ ≠ true := by
    intro hzoB v₁ hv₁V1 hzov1
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp hzoB
    have hv₁N1 : v₁ ∈ N1 := (mem_filter.mp hv₁V1).1
    have hv₁d1 : (outN D N1 v₁).card = 1 := (mem_filter.mp hv₁V1).2
    have hv₁t2 : D v₁ t2 = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv₁N1 hv₁d1 ht2L2)).2
    exact free t2 (m0 + s + 1 + 1) (by omega) (by omega)
      (((wk_t2w.append wks).snoc (hfan1.1 hv₁N1) hzov1).snoc (hfan1.2.1 ht2L2) hv₁t2)
  -- Induction on `s ≤ b - 1`: `ball D V w s ⊆ U_j ∪ {z_other} ∪ (if s = b - 1 then L1 \ V1 else ∅)`!
  have hball_sub : ∀ s ≤ b - 1,
      ball D V w s ⊆ U_j ∪ {z_other} ∪ (if s = b - 1 then L1 \ V1 else ∅) := by
    intro s
    induction s with
    | zero =>
      intro _ x hx
      obtain ⟨_, l, hl, wk⟩ := mem_ball.mp hx
      have hl0 : l = 0 := by omega
      subst hl0; cases wk
      exact mem_union_left _ hw
    | succ s ih =>
      intro hs1 x hx
      obtain ⟨hxV, l, hl, wk⟩ := mem_ball.mp hx
      by_cases hls : l ≤ s
      · have hxPrev : x ∈ ball D V w s := mem_ball.mpr ⟨hxV, l, hls, wk⟩
        have hprev := ih (by omega) hxPrev
        rw [ite_eq_right (by omega : s ≠ b - 1), union_empty] at hprev
        exact mem_union_left _ hprev
      · have hleq : l = s + 1 := by omega
        subst hleq
        obtain ⟨u, wku, _, hux⟩ := wk.unsnoc
        have huV : u ∈ V := by
          rcases wku.end_mem_or with rfl | hu
          · exact hwV
          · exact hu
        have huB : u ∈ ball D V w s := mem_ball.mpr ⟨huV, s, le_rfl, wku⟩
        have hu_in := ih (by omega) huB
        rw [ite_eq_right (by omega : s ≠ b - 1), union_empty] at hu_in
        have hxNotM : x ∉ M_j := fun hm => hno_M x hm (ball_mono hs1 hx)
        have hxNeZ : x ≠ z := fun he => hno_arc_z u (ball_mono (by omega) huB) (he ▸ hux)
        rcases mem_union.mp hu_in with huU | huzo
        · have hout := hU_out u huU (mem_outN.mpr ⟨hxV, hux⟩)
          rcases mem_union.mp hout with hun | hpair
          · rcases mem_union.mp hun with hxU | hxM
            · exact mem_union_left _ (mem_union_left _ hxU)
            · exact (hxNotM hxM).elim
          · simp only [mem_insert, mem_singleton] at hpair
            rcases hpair with rfl | rfl
            · exact (hxNeZ rfl).elim
            · exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
        · rw [mem_singleton.mp huzo] at huB hux
          have hout := hzo_out (mem_outN.mpr ⟨hxV, hux⟩)
          rcases mem_union.mp hout with hrest | hxL1
          · rcases mem_union.mp hrest with hun | hpair
            · rcases mem_union.mp hun with hxU | hxM
              · exact mem_union_left _ (mem_union_left _ hxU)
              · exact (hxNotM hxM).elim
            · simp only [mem_insert, mem_singleton] at hpair
              rcases hpair with rfl | rfl
              · exact (hxNeZ rfl).elim
              · exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
          · by_cases hs_top : s + 1 = b - 1
            · rw [ite_eq_left hs_top]
              have hxNotV1 : x ∉ V1 := fun hm => hno_zo_V1 (ball_mono (by omega) huB) x hm hux
              exact mem_union_right _ (mem_sdiff.mpr ⟨hxL1, hxNotV1⟩)
            · exact (hno_zo_L1_early (ball_mono (by omega) huB) x hxL1 hux).elim
  have hpunc_sub : puncture D V w (b - 1) ⊆ U_j ∪ {z_other} ∪ (L1 \ V1) := by
    intro x hx
    have hxB : x ∈ ball D V w (b - 1) := by
      rw [ball_eq_insert_puncture hwV (b - 1)]; exact mem_insert_of_mem hx
    have h := hball_sub (b - 1) le_rfl hxB
    simpa only [↓reduceIte] using h
  have hL1_sdiff_le : (L1 \ V1).card ≤ 3 := by
    have hV1_sub_L1 : V1 ⊆ L1 := (filter_subset _ N1).trans hN1L1
    have := card_sdiff_add_card_eq_card hV1_sub_L1
    omega
  have hpunc_ub : (puncture D V w (b - 1)).card ≤ (b - 2) * (q + 3) + 4 := by
    have h1 := card_le_card hpunc_sub
    have h2 := card_union_le (U_j ∪ {z_other}) (L1 \ V1)
    have h3 := card_union_le U_j {z_other}
    rw [card_singleton] at h3
    omega
  -- Contradict `subdiag_pLin_collar_floor_70` at radius `b - 1`:
  have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
    have hqZ : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
    set v : ℤ := (q : ℤ) - 77
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hid : (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 =
        v ^ 3 + 161 * v ^ 2 + 6587 * v + 8533 := by dsimp only [v]; ring
    have hpos : (0 : ℤ) < (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 := by rw [hid]; positivity
    exact_mod_cast (show 70 * ((q : ℤ) + 3) ^ 2 < (q : ℤ) ^ 3 by linarith)
  have hlow := subdiag_pLin_collar_floor_70 (q := q) (r := q + 3) (by omega) (by omega) hwedge free reg
    (b - 1) (by omega) (by omega) w hwV
  have hcontr : (b - 2) * (q + 3) + 4 < (q + 3 - 1) * (b - 1) + 1 := by
    rw [hq_eq, show 2 * b + 1 + 3 - 1 = 2 * b + 3 by omega, show 2 * b + 1 + 3 = 2 * b + 4 by omega]
    zify [show 2 ≤ b by omega, show 1 ≤ b by omega]
    nlinarith
  omega

/-- Corollary of `setBall2_L2_disj_PU`: `w ∉ setBall2 D V L1 (b - 1)` whenever `w ∉ L1`! -/
theorem setBall2_L1_disj_PU {D : CH.Digraph} {V U_j M_j L1 L2 N1 : Finset ℕ}
    {q z z_other w : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hUV : U_j ⊆ V) (hUcard : U_j.card ≤ (q / 2 - 2) * (q + 3))
    (hfanM : IsMinFanDelta D V q 3 M_j L1) (hMcard : M_j.card = q + 1)
    (hN1L1 : N1 ⊆ L1) (hfan1 : IsMinFanDelta D V q 3 N1 L2)
    (hL1_cl : ∀ x ∈ L1, x ∉ N1 → outN D V x ⊆ N1 ∪ L2)
    (hU_out : ∀ x ∈ U_j, outN D V x ⊆ U_j ∪ M_j ∪ {z, z_other})
    (hzo_out : outN D V z_other ⊆ U_j ∪ M_j ∪ {z, z_other} ∪ L1)
    (hzV : z ∈ V) (hzoV : z_other ∈ V) (hw : w ∈ U_j ∪ {z_other}) (hwNotL1 : w ∉ L1)
    (hwalk_zw : ∃ l ≤ q / 2 + 1, Walk D V z w l) :
    w ∉ setBall2 D V L1 (q / 2 - 1) := by
  intro hmem
  have hsub : setBall2 D V L1 (q / 2 - 1) ⊆ L1 ∪ setBall2 D V L2 (q / 2 - 2) := by
    have hL1_out : ∀ x ∈ L1, outN D V x ⊆ L1 ∪ L2 := by
      intro x hx y hy
      by_cases hxN1 : x ∈ N1
      · rcases mem_union.mp (hfan1.2.2.2.2.2.2.2 x hxN1 hy) with hyN1 | hyL2
        · exact mem_union_left _ (hN1L1 hyN1)
        · exact mem_union_right _ hyL2
      · rcases mem_union.mp (hL1_cl x hx hxN1 hy) with hyN1 | hyL2
        · exact mem_union_left _ (hN1L1 hyN1)
        · exact mem_union_right _ hyL2
    suffices ∀ m, setBall2 D V L1 m ⊆ L1 ∪ (if m = 0 then ∅ else setBall2 D V L2 (m - 1)) by
      have h := this (q / 2 - 1)
      rw [ite_eq_right (by omega : q / 2 - 1 ≠ 0), show q / 2 - 1 - 1 = q / 2 - 2 by omega] at h
      exact h
    intro m
    induction m with
    | zero => intro x hx; exact mem_union_left _ hx
    | succ m ih =>
      classical
      intro x hx
      unfold setBall2 at hx
      rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
      rcases mem_union.mp hx with hprev | hnew
      · rcases mem_union.mp (ih hprev) with hxL1 | hx2
        · exact mem_union_left _ hxL1
        · split_ifs at hx2 with hm0
          · exact (notMem_empty x hx2).elim
          · exact mem_union_right _ (setBall2_mono D V L2 (by omega) hx2)
      · obtain ⟨hxV, u, hu, hux⟩ := mem_filter.mp hnew
        rcases mem_union.mp (ih hu) with huL1 | hu2
        · rcases mem_union.mp (hL1_out u huL1 (mem_outN.mpr ⟨hxV, hux⟩)) with hxL1 | hxL2
          · exact mem_union_left _ hxL1
          · exact mem_union_right _ (setBall2_mono D V L2 (Nat.zero_le m) hxL2)
        · split_ifs at hu2 with hm0
          · exact (notMem_empty u hu2).elim
          · have hm_pos : 1 ≤ m := by omega
            have hstep : x ∈ setBall2 D V L2 m := by
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              rw [Nat.add_sub_cancel] at hu2
              unfold setBall2
              exact mem_union_right _ (mem_filter.mpr ⟨hxV, u, hu2, hux⟩)
            exact mem_union_right _ hstep
  rcases mem_union.mp (hsub hmem) with hxL1 | hx2
  · exact hwNotL1 hxL1
  · exact setBall2_L2_disj_PU hq77 hodd free reg hUV hUcard hfanM hMcard hN1L1 hfan1
      hL1_cl hU_out hzo_out hzV hzoV hw hwalk_zw (setBall2_mono D V L2 (by omega) hx2)

/-! ### 4. Pillar 2 — Unconditional Impossibility of Double Back-Arc (`ALL 1 ≤ j ≤ b - 1`) -/

/-- Case `j = 2` of Double Back-Arc (`CHdegAt q 2` in 4 lines, allowing `z₁, z₂ → t₀`!). -/
private theorem double_backarc_j2_contra {D : CH.Digraph} {V L1 M2 L2 T1 N1 : Finset ℕ}
    {q z1 z2 : ℕ}
    (hq4 : 4 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hL1V : L1 ⊆ V) (hL2V : L2 ⊆ V) (hL1le : L1.card ≤ q + 3)
    (hL2_eq : L2 = M2 ∪ {z1, z2}) (hM2card : M2.card = q + 1)
    (hz1_ne : z1 ≠ z2) (hz1M : z1 ∉ M2) (hz2M : z2 ∉ M2)
    (_hdisj12 : Disjoint L1 L2) (_hdisj1T : Disjoint L1 T1) (_hdisj2T : Disjoint L2 T1)
    (hT1card : T1.card = q + 2) (hN1T1 : N1 ⊆ T1) (hN1ge : q + 1 ≤ N1.card)
    (hL1_out : ∀ x ∈ L1, outN D V x ⊆ L1 ∪ L2)
    (hz1_par : ∃ p1 ∈ L1, D p1 z1 = true) (hz2_par : ∃ p2 ∈ L1, D p2 z2 = true)
    (hz1_out : outN D V z1 ⊆ L1 ∪ {z1, z2} ∪ (T1 \ N1))
    (hz2_out : outN D V z2 ⊆ L1 ∪ {z1, z2} ∪ (T1 \ N1)) :
    False := by
  classical
  have hz1V : z1 ∈ V := hL2V (by rw [hL2_eq]; exact mem_union_right _ (mem_insert_self _ _))
  have hz2V : z2 ∈ V := hL2V (by rw [hL2_eq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
  have hTdiff_le1 : (T1 \ N1).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hN1T1; omega
  have hno2 : ¬ (D z1 z2 = true ∧ D z2 z1 = true) := by
    rintro ⟨h12, h21⟩
    exact free z1 2 (by omega) (by omega) (.step hz2V h12 (.step hz1V h21 (.refl z1)))
  -- WLOG `D z1 z2 ≠ true` (by swapping `z1, z2` if needed):
  suffices hmain : ∀ a b : ℕ, a ∈ ({z1, z2} : Finset ℕ) → b ∈ ({z1, z2} : Finset ℕ) → a ≠ b →
      D a b ≠ true →
      (∃ pa ∈ L1, D pa a = true) → (∃ pb ∈ L1, D pb b = true) →
      outN D V a ⊆ L1 ∪ {z1, z2} ∪ (T1 \ N1) →
      outN D V b ⊆ L1 ∪ {z1, z2} ∪ (T1 \ N1) → False by
    by_cases h12 : D z1 z2 = true
    · exact hmain z2 z1 (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
        hz1_ne.symm (fun h21 => hno2 ⟨h12, h21⟩) hz2_par hz1_par hz2_out hz1_out
    · exact hmain z1 z2 (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        hz1_ne h12 hz1_par hz2_par hz1_out hz2_out
  intro a b ha hb hab hnab ⟨pa, hpaL1, hpa_a⟩ ⟨pb, hpbL1, hpb_b⟩ ha_out hb_out
  have haV : a ∈ V := by
    simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> assumption
  have hbV : b ∈ V := by
    simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl <;> assumption
  have hpair_eq : ({z1, z2} : Finset ℕ) = {a, b} := by
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · ext x; simp only [mem_insert, mem_singleton]; exact or_comm
    · exact absurd rfl hab
  -- `a` skips `a`, `b`, and `pa`, so `outN D V a ⊆ L1.erase pa ∪ (T1 \ N1)`:
  have ha_sub : outN D V a ⊆ L1.erase pa ∪ (T1 \ N1) := by
    intro y hy
    have hyV : y ∈ V := (mem_outN.mp hy).1
    have hay : D a y = true := (mem_outN.mp hy).2
    rcases mem_union.mp (ha_out hy) with hun | hyT
    · rcases mem_union.mp hun with hyL1 | hyab
      · have hyne : y ≠ pa := fun he =>
          free a 2 (by omega) (by omega) (.step (hL1V hpaL1) (he ▸ hay) (.step haV hpa_a (.refl a)))
        exact mem_union_left _ (mem_erase.mpr ⟨hyne, hyL1⟩)
      · rw [hpair_eq] at hyab
        simp only [mem_insert, mem_singleton] at hyab
        rcases hyab with rfl | rfl
        · exact (loopfree free (by omega) haV hay).elim
        · exact (hnab hay).elim
    · exact mem_union_right _ hyT
  have ha_card := (reg a haV).ge.trans ((card_le_card ha_sub).trans (card_union_le _ _))
  have herase_a : (L1.erase pa).card = L1.card - 1 := card_erase_of_mem hpaL1
  have hL1eq : L1.card = q + 3 := by omega
  -- Hence `L1.erase pa ⊆ outN D V a`!
  have ha_all : ∀ x ∈ L1.erase pa, D a x = true := by
    intro x hx
    by_contra hnot
    have hsub' : outN D V a ⊆ (L1.erase pa).erase x ∪ (T1 \ N1) := fun y hy => by
      rcases mem_union.mp (ha_sub hy) with hy1 | hy2
      · exact mem_union_left _ (mem_erase.mpr ⟨fun he => hnot (he ▸ (mem_outN.mp hy).2), hy1⟩)
      · exact mem_union_right _ hy2
    have hc := (reg a haV).ge.trans ((card_le_card hsub').trans (card_union_le _ _))
    rw [card_erase_of_mem hx] at hc; omega
  -- Subcase `D b a = true`: every `x ∈ L1.erase pa` skips `pa, a, b`, forcing `d^+_{L1.erase pa}(x) ≥ 2`!
  by_cases hba : D b a = true
  · set S := L1.erase pa
    have hSV : S ⊆ V := (erase_subset _ _).trans hL1V
    have hScard : S.card = q + 2 := by dsimp only [S]; rw [card_erase_of_mem hpaL1]; omega
    have hSdeg : ∀ x ∈ S, 2 ≤ (outN D S x).card := by
      intro x hx
      have hxL1 : x ∈ L1 := mem_of_mem_erase hx
      have hax : D a x = true := ha_all x hx
      have hsplit : outN D V x ⊆ outN D S x ∪ M2 := by
        intro y hy
        have hyV : y ∈ V := (mem_outN.mp hy).1
        have hxy : D x y = true := (mem_outN.mp hy).2
        rcases mem_union.mp (hL1_out x hxL1 hy) with hyL1 | hyL2
        · have hyne : y ≠ pa := fun he =>
            free a 3 (by omega) (by omega)
              (.step (hL1V hxL1) hax (.step (hL1V hpaL1) (he ▸ hxy) (.step haV hpa_a (.refl a))))
          exact mem_union_left _ (mem_outN.mpr ⟨mem_erase.mpr ⟨hyne, hyL1⟩, hxy⟩)
        · rw [hL2_eq, hpair_eq] at hyL2
          rcases mem_union.mp hyL2 with hyM | hyab
          · exact mem_union_right _ hyM
          · simp only [mem_insert, mem_singleton] at hyab
            rcases hyab with hy_eq | hy_eq
            · rw [hy_eq] at hxy
              exact (free a 2 (by omega) (by omega) (.step (hL1V hxL1) hax (.step haV hxy (.refl a)))).elim
            · rw [hy_eq] at hxy
              exact (free a 3 (by omega) (by omega)
                (.step (hL1V hxL1) hax (.step hbV hxy (.step haV hba (.refl a))))).elim
      have hc := (reg x (hSV hx)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
      omega
    have hbig := above_diagonal_all (q := q) (r := 2) (by omega) D S (card_pos.mp (by omega))
      hSdeg (free.mono_set hSV)
    omega
  -- Subcase `D b a ≠ true`: symmetrically `L1.erase pb ⊆ outN D V b`, so `S := (L1.erase pa).erase pb` has `d^+_S ≥ 2`!
  · have hb_sub : outN D V b ⊆ L1.erase pb ∪ (T1 \ N1) := by
      intro y hy
      have hby : D b y = true := (mem_outN.mp hy).2
      rcases mem_union.mp (hb_out hy) with hun | hyT
      · rcases mem_union.mp hun with hyL1 | hyab
        · have hyne : y ≠ pb := fun he =>
            free b 2 (by omega) (by omega) (.step (hL1V hpbL1) (he ▸ hby) (.step hbV hpb_b (.refl b)))
          exact mem_union_left _ (mem_erase.mpr ⟨hyne, hyL1⟩)
        · rw [hpair_eq] at hyab
          simp only [mem_insert, mem_singleton] at hyab
          rcases hyab with hy_eq | hy_eq
          · rw [hy_eq] at hby; exact (hba hby).elim
          · rw [hy_eq] at hby; exact (loopfree free (by omega) hbV hby).elim
      · exact mem_union_right _ hyT
    have hb_all : ∀ x ∈ L1.erase pb, D b x = true := by
      intro x hx
      by_contra hnot
      have hsub' : outN D V b ⊆ (L1.erase pb).erase x ∪ (T1 \ N1) := fun y hy => by
        rcases mem_union.mp (hb_sub hy) with hy1 | hy2
        · exact mem_union_left _ (mem_erase.mpr ⟨fun he => hnot (he ▸ (mem_outN.mp hy).2), hy1⟩)
        · exact mem_union_right _ hy2
      have hc := (reg b hbV).ge.trans ((card_le_card hsub').trans (card_union_le _ _))
      rw [card_erase_of_mem hx, card_erase_of_mem hpbL1] at hc; omega
    set S := (L1.erase pa).erase pb
    have hSV : S ⊆ V := (erase_subset _ _).trans ((erase_subset _ _).trans hL1V)
    have hSge : q + 1 ≤ S.card := by
      have h1 : (L1.erase pa).card = q + 2 := by rw [card_erase_of_mem hpaL1]; omega
      have h2 := card_erase_le (s := L1.erase pa) (a := pb)
      by_cases hp : pb ∈ L1.erase pa
      · dsimp only [S]; rw [card_erase_of_mem hp]; omega
      · dsimp only [S]; rw [erase_eq_of_notMem hp]; omega
    have hSle : S.card ≤ q + 2 := by
      have h1 := card_le_card (erase_subset pb (L1.erase pa))
      rw [card_erase_of_mem hpaL1] at h1; dsimp only [S]; omega
    have hSdeg : ∀ x ∈ S, 2 ≤ (outN D S x).card := by
      intro x hx
      have hx_ne_pb : x ≠ pb := (mem_erase.mp hx).1
      have hx_er : x ∈ L1.erase pa := mem_of_mem_erase hx
      have hxL1 : x ∈ L1 := mem_of_mem_erase hx_er
      have hax : D a x = true := ha_all x hx_er
      have hbx : D b x = true := hb_all x (mem_erase.mpr ⟨hx_ne_pb, hxL1⟩)
      have hsplit : outN D V x ⊆ outN D S x ∪ M2 := by
        intro y hy
        have hxy : D x y = true := (mem_outN.mp hy).2
        rcases mem_union.mp (hL1_out x hxL1 hy) with hyL1 | hyL2
        · have hyne_a : y ≠ pa := fun he =>
            free a 3 (by omega) (by omega)
              (.step (hL1V hxL1) hax (.step (hL1V hpaL1) (he ▸ hxy) (.step haV hpa_a (.refl a))))
          have hyne_b : y ≠ pb := fun he =>
            free b 3 (by omega) (by omega)
              (.step (hL1V hxL1) hbx (.step (hL1V hpbL1) (he ▸ hxy) (.step hbV hpb_b (.refl b))))
          exact mem_union_left _ (mem_outN.mpr ⟨mem_erase.mpr ⟨hyne_b, mem_erase.mpr ⟨hyne_a, hyL1⟩⟩, hxy⟩)
        · rw [hL2_eq, hpair_eq] at hyL2
          rcases mem_union.mp hyL2 with hyM | hyab
          · exact mem_union_right _ hyM
          · simp only [mem_insert, mem_singleton] at hyab
            rcases hyab with hy_eq | hy_eq
            · rw [hy_eq] at hxy
              exact (free a 2 (by omega) (by omega) (.step (hL1V hxL1) hax (.step haV hxy (.refl a)))).elim
            · rw [hy_eq] at hxy
              exact (free b 2 (by omega) (by omega) (.step (hL1V hxL1) hbx (.step hbV hxy (.refl b)))).elim
      have hc := (reg x (hSV hx)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
      omega
    have hbig := above_diagonal_all (q := q) (r := 2) (by omega) D S (card_pos.mp (by omega))
      hSdeg (free.mono_set hSV)
    omega

/-- Pure-`ℤ` Abel weighted-sum identity: `∑_{i=1}^k (S i - S (i - 1)) * (2 * rpZ * (k - i)) = 2 * rpZ * ∑_{i=1}^{k-1} S i`. -/
private theorem abel_weighted_sum_q3 (S : ℕ → ℕ) (rpZ : ℤ) (k : ℕ) (hk1 : 1 ≤ k) (hS0 : S 0 = 0) :
    ∑ i ∈ Icc 1 k, ((S i : ℤ) - (S (i - 1) : ℤ)) * (2 * rpZ * ((k : ℤ) - (i : ℤ))) =
      2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp [hS0]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    have htele : ∑ i ∈ Icc 1 (m + 1), ((S i : ℤ) - (S (i - 1) : ℤ)) = (S (m + 1) : ℤ) := by
      clear ih hk1
      induction m with
      | zero => simp [hS0]
      | succ n ihn =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1), ihn]
        simp only [Nat.add_sub_cancel]; ring
    have hsh : ∑ i ∈ Icc 1 (m + 1), ((S i : ℤ) - (S (i - 1) : ℤ)) * (2 * rpZ * (((m + 1 + 1 : ℕ) : ℤ) - (i : ℤ))) =
        (∑ i ∈ Icc 1 (m + 1), ((S i : ℤ) - (S (i - 1) : ℤ)) * (2 * rpZ * (((m + 1 : ℕ) : ℤ) - (i : ℤ)))) +
        2 * rpZ * (S (m + 1) : ℤ) := by
      rw [← htele, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => by push_cast; ring
    rw [hsh, ih (by omega), show m + 1 + 1 - 1 = m + 1 by omega,
        sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add]
    push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Pillar 2 — Unconditional Impossibility of Double Back-Arc (`double_backarc_impossible_q3_ge_77`):**
For ALL odd `q ≥ 77` and ALL `1 ≤ j ≤ q / 2 - 1` under exact layer sizes `|L i| ∈ {q + 2, q + 3}`
(`2 ≤ i ≤ j`) and `|L 1| = q + 3 - shift` (`shift ≤ 3`), if `L j = M_j ⊔ {z1, z2}` with
`M_j.card = q + 1` and `N1 ⊆ L (j + 1)` (`|L (j + 1) \ N1| ≤ 1`), then it is **IMPOSSIBLE** for
BOTH `z1` and `z2` to have `outN D V z_i ⊆ (Icc 1 (j - 1)).biUnion L ∪ {z1, z2} ∪ (L (j + 1) \ N1)`! -/
theorem double_backarc_impossible_q3_ge_77 {D : CH.Digraph} {V M_j N1 : Finset ℕ}
    {L : ℕ → Finset ℕ} {q shift j z1 z2 : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hj1 : 1 ≤ j) (hjb : j ≤ q / 2 - 1)
    (sub : ∀ i, 1 ≤ i → i ≤ j + 1 → L i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ j + 1 → 1 ≤ i₂ → i₂ ≤ j + 1 → i₁ ≠ i₂ → Disjoint (L i₁) (L i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ j → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hL_exact : ∀ i, 2 ≤ i → i ≤ j → q + 2 ≤ (L i).card ∧ (L i).card ≤ q + 3)
    (hLj_eq : L j = M_j ∪ {z1, z2}) (hMcard : M_j.card = q + 1)
    (hz1_ne : z1 ≠ z2) (hz1M : z1 ∉ M_j) (hz2M : z2 ∉ M_j)
    (hT1card : (L (j + 1)).card = q + 2) (hN1sub : N1 ⊆ L (j + 1)) (hN1ge : q + 1 ≤ N1.card)
    (hpar2 : j = 2 → (∃ p1 ∈ L 1, D p1 z1 = true) ∧ (∃ p2 ∈ L 1, D p2 z2 = true))
    (hz1_out : outN D V z1 ⊆ (Icc 1 (j - 1)).biUnion L ∪ {z1, z2} ∪ (L (j + 1) \ N1))
    (hz2_out : outN D V z2 ⊆ (Icc 1 (j - 1)).biUnion L ∪ {z1, z2} ∪ (L (j + 1) \ N1)) :
    False := by
  classical
  have hz1_Lj : z1 ∈ L j := by rw [hLj_eq]; exact mem_union_right _ (mem_insert_self _ _)
  have hz2_Lj : z2 ∈ L j := by rw [hLj_eq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  have hz1V : z1 ∈ V := sub j hj1 (by omega) hz1_Lj
  have hz2V : z2 ∈ V := sub j hj1 (by omega) hz2_Lj
  have hTdiff_le1 : (L (j + 1) \ N1).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hN1sub; omega
  -- Case `j = 1`: `U_1 = ∅`, so `|outN(z1)| ≤ 3 < q + 3`!
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    have hemp : Icc 1 0 = ∅ := by decide
    rw [show 1 - 1 = 0 by omega, hemp, biUnion_empty, empty_union] at hz1_out
    have hc := (reg z1 hz1V).ge.trans ((card_le_card hz1_out).trans (card_union_le _ _))
    have hpair : ({z1, z2} : Finset ℕ).card ≤ 2 := card_le_two
    omega
  -- Case `j = 2`: delegate to `double_backarc_j2_contra`!
  by_cases hj_eq2 : j = 2
  · subst hj_eq2
    rw [show 2 - 1 = 1 by omega, Icc_self, singleton_biUnion] at hz1_out hz2_out
    obtain ⟨hp1, hp2⟩ := hpar2 rfl
    exact double_backarc_j2_contra (by omega) free reg (sub 1 le_rfl (by omega))
      (sub 2 (by omega) (by omega)) (by omega) hLj_eq hMcard hz1_ne hz1M hz2M
      (disj 1 2 le_rfl (by omega) (by omega) (by omega) (by decide))
      (disj 1 3 le_rfl (by omega) (by omega) le_rfl (by decide))
      (disj 2 3 (by omega) (by omega) (by omega) le_rfl (by decide))
      hT1card hN1sub hN1ge
      (fun x hx y hy => by
        have h := stepL 1 le_rfl (by omega) x hx hy
        rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h)
      hp1 hp2 hz1_out hz2_out
  -- Case `3 ≤ j ≤ q / 2 - 1`: `SuperRelV(loss = 1)` on `U' = (Icc 1 k).biUnion L ∪ {z1, z2}`, `N = L (k + 1)`, `T = M_j`!
  set k := j - 2
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hkb3 : k ≤ q / 2 - 3 := by dsimp only [k]; omega
  have hjk2 : j = k + 2 := by dsimp only [k]; omega
  set U := (Icc 1 k).biUnion L
  set Z2 : Finset ℕ := {z1, z2}
  set U' := U ∪ Z2
  set N := L (k + 1)
  set T := M_j
  set u := q / 12
  set d := 3 * u
  have hu6 : 6 ≤ u := by dsimp only [u]; omega
  have hd18 : 18 ≤ d := by dsimp only [d]; omega
  have hUV : U ⊆ V := biUnion_subset.mpr fun i hi =>
    sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hZ2V : Z2 ⊆ V := by
    intro x hx; simp only [Z2, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hU'V : U' ⊆ V := union_subset hUV hZ2V
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hZ2card : Z2.card = 2 := card_pair hz1_ne
  have hUZ2 : Disjoint U Z2 := disjoint_left.mpr fun x hxU hxZ => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    have hxLj : x ∈ L j := by
      rw [hLj_eq]; exact mem_union_right _ hxZ
    exact disjoint_left.mp (disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      hj1 (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxLj
  have hU'card : U'.card = U.card + 2 := by rw [card_union_of_disjoint hUZ2, hZ2card]
  have hU'N : Disjoint U' N := disjoint_left.mpr fun x hxU' hxN => by
    rcases mem_union.mp hxU' with hxU | hxZ
    · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
      exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
        (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
    · have hxLj : x ∈ L j := by rw [hLj_eq]; exact mem_union_right _ hxZ
      exact disjoint_left.mp (disj j (k + 1) hj1 (by omega) (by omega) (by omega) (by omega)) hxLj hxN
  have hNcard_lo : q + 2 ≤ N.card := (hL_exact (k + 1) (by omega) (by omega)).1
  have hNcard_hi : N.card ≤ q + 3 := (hL_exact (k + 1) (by omega) (by omega)).2
  -- Peel `S ⊆ N` of size `h = max 1 (N.card + d - (q + 3))` using `cheap_segment_le_sq`:
  set h := max 1 (N.card + d - (q + 3))
  have hh_le_d : h ≤ d := by dsimp only [h]; omega
  have hh_le_N : h ≤ N.card := by dsimp only [h]; omega
  obtain ⟨S, hSN, hScard, hSpt, hStot⟩ :=
    cheap_segment_le_sq (by omega) (free.mono_set hNV)
      (by have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega); omega : N.card ≤ q * q) h hh_le_N
  have hNdiv1 : (N.card - 1) / q ≤ 1 :=
    (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hpeel_le3 : peelCap q N.card - peelCap q (N.card - h) ≤ 3 := by
    have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
  have hNS_le : (N \ S).card ≤ q + 3 - d := by
    have := card_sdiff_add_card_eq_card hSN; dsimp only [h] at hScard; omega
  have hUS_disj : Disjoint U' S := hU'N.mono_right hSN
  have hU'SV : U' ∪ S ⊆ V := union_subset hU'V (hSN.trans hNV)
  -- Closure & deficiency budget on `U' ∪ S`:
  have hU_deg_d : ∀ v ∈ U, d ≤ (outN D (U' ∪ S) v).card := by
    intro v hvU
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    have hsplit : outN D V v ⊆ outN D (U' ∪ S) v ∪ (N \ S) := by
      intro y hy
      have hst := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hst
      by_cases hak : a ≤ k
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ (mem_union_left _
          (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)), (mem_outN.mp hy).2⟩)
      · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
        have hyN : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
        by_cases hyS : y ∈ S
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hyN, hyS⟩)
    have hc := (reg v (hUV hvU)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  have hZ2_deg : ∀ v ∈ Z2, d - 1 ≤ (outN D (U' ∪ S) v).card := by
    intro v hvZ
    have hout : outN D V v ⊆ (Icc 1 (j - 1)).biUnion L ∪ Z2 ∪ (L (j + 1) \ N1) := by
      simp only [Z2, mem_insert, mem_singleton] at hvZ
      rcases hvZ with rfl | rfl
      · exact hz1_out
      · exact hz2_out
    have hsplit : outN D V v ⊆ outN D (U' ∪ S) v ∪ ((N \ S) ∪ (L (j + 1) \ N1)) := by
      intro y hy
      rcases mem_union.mp (hout hy) with hun | hyT
      · rcases mem_union.mp hun with hyUj | hyZ
        · obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hyUj
          by_cases hak : a ≤ k
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ (mem_union_left _
              (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)), (mem_outN.mp hy).2⟩)
          · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
            have hyN : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
            by_cases hyS : y ∈ S
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hyN, hyS⟩))
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ (mem_union_right _ hyZ), (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ (mem_union_right _ hyT)
    have hc1 := (reg v (hZ2V hvZ)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    have hc2 := card_union_le (N \ S) (L (j + 1) \ N1)
    omega
  have hS_deg : ∀ v ∈ S, 2 ≤ (outN D (U' ∪ S) v).card + (outN D (N \ S) v).card := by
    intro v hvS
    have hsplit : outN D V v ⊆ outN D (U' ∪ S) v ∪ (outN D (N \ S) v ∪ T) := by
      intro y hy
      have hst := stepL (k + 1) (by omega) (by omega) v (hSN hvS) hy
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hst
      by_cases hak : a ≤ k
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ (mem_union_left _
          (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)), (mem_outN.mp hy).2⟩)
      · by_cases hak1 : a = k + 1
        · have hyN : y ∈ N := show y ∈ L (k + 1) from hak1 ▸ hya
          by_cases hyS : y ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ (mem_union_left _
              (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyN, hyS⟩, (mem_outN.mp hy).2⟩))
        · have haeq : a = j := by have := (mem_Icc.mp ha).2; omega
          have hyLj : y ∈ L j := haeq ▸ hya
          rw [hLj_eq] at hyLj
          rcases mem_union.mp hyLj with hyM | hyZ
          · exact mem_union_right _ (mem_union_right _ hyM)
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ (mem_union_right _ hyZ), (mem_outN.mp hy).2⟩)
    have hc1 := (reg v (hNV (hSN hvS))).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    have hc2 := card_union_le (outN D (N \ S) v) T
    omega
  have hpos_U'S : ∀ v ∈ U' ∪ S, 1 ≤ (outN D (U' ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with hvU' | hvS
    · rcases mem_union.mp hvU' with hvU | hvZ
      · have := hU_deg_d v hvU; omega
      · have := hZ2_deg v hvZ; omega
    · have h1 := hS_deg v hvS; have h2 := hSpt v hvS; omega
  have hcost_U'S : (U' ∪ S).card + ∑ v ∈ U' ∪ S, (d - (outN D (U' ∪ S) v).card) ≤
      U'.card + d * (d - 1) + 5 := by
    rw [card_union_of_disjoint hUS_disj, hScard, sum_union hUS_disj, sum_union hUZ2]
    have hU0 : ∑ v ∈ U, (d - (outN D (U' ∪ S) v).card) = 0 :=
      sum_eq_zero fun v hv => by have := hU_deg_d v hv; omega
    have hZ2_sum : ∑ v ∈ Z2, (d - (outN D (U' ∪ S) v).card) ≤ 2 := by
      calc ∑ v ∈ Z2, (d - (outN D (U' ∪ S) v).card)
          ≤ ∑ _v ∈ Z2, 1 := sum_le_sum fun v hv => by have := hZ2_deg v hv; omega
        _ = 2 := by rw [sum_const, hZ2card, smul_eq_mul, mul_one]
    have hS_sum : ∑ v ∈ S, (d - (outN D (U' ∪ S) v).card) ≤ h * (d - 2) + 3 := by
      calc ∑ v ∈ S, (d - (outN D (U' ∪ S) v).card)
          ≤ ∑ v ∈ S, ((d - 2) + (outN D (N \ S) v).card) := sum_le_sum fun v hv => by
              have := hS_deg v hv; omega
        _ = h * (d - 2) + ∑ v ∈ S, (outN D (N \ S) v).card := by
              rw [sum_add_distrib, sum_const, hScard, smul_eq_mul]
        _ ≤ h * (d - 2) + 3 := by omega
    have hmul : h + h * (d - 2) = h * (d - 1) := by
      have : 1 + (d - 2) = d - 1 := by omega
      calc h + h * (d - 2) = h * (1 + (d - 2)) := by ring
        _ = h * (d - 1) := by rw [this]
    have hhd : h * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right _ hh_le_d
    omega
  -- Deficiency completion `(F, Uc)` on `U' ∪ S`:
  obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
    exists_deficiency_completion_proj (d := d) (free.mono_set hU'SV) hpos_U'S
  have hUc_le : Uc.card ≤ U'.card + d * (d - 1) + 5 := by omega
  -- Low-depth kills `k ≤ 2 * u` immediately!
  have hU_le_rk : U.card ≤ (q + 3) * k := by
    have hdisj_Icc : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i₁ hi₁ i₂ hi₂ hne =>
      disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
        (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
    rw [show U.card = ∑ i ∈ Icc 1 k, (L i).card from card_biUnion hdisj_Icc]
    calc ∑ i ∈ Icc 1 k, (L i).card
        ≤ ∑ _i ∈ Icc 1 k, (q + 3) := sum_le_sum fun i hi => by
            obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
            by_cases hi_eq1 : i = 1
            · subst hi_eq1; omega
            · exact (hL_exact i (by omega) (by omega)).2
      _ = (q + 3) * k := by rw [sum_const, Nat.card_Icc, smul_eq_mul, show k + 1 - 1 = k by omega, Nat.mul_comm]
  by_cases hk_sm : k ≤ 2 * u
  · obtain ⟨s0, hs0⟩ := card_pos.mp (by dsimp only [h] at hScard; omega : 0 < S.card)
    have hbig := above_diagonal_all (q := q) (r := d) (by omega) F Uc
      ⟨eMap s0, heMem s0 (mem_union_right _ hs0)⟩ hFdeg hFfree
    have h1 : (q + 3) * k ≤ (q + 3) * (2 * u) := Nat.mul_le_mul_left _ hk_sm
    have : U'.card + d * (d - 1) + 5 ≤ q * d := by
      zify [show 1 ≤ d by omega]
      have h1z : (U'.card : ℤ) ≤ ((q : ℤ) + 3) * (2 * (u : ℤ)) + 2 := by
        have : U'.card ≤ (q + 3) * (2 * u) + 2 := by omega
        exact_mod_cast this
      have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) := by dsimp only [u]; omega
      have hu6Z : (6 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu6
      nlinarith only [h1z, hdZ, hql, hu6Z]
    omega
  -- `2 * u < k`: `SuperRelV` on `U'` + `q3_pair_sum_cert_u`!
  set b := q / 2
  set a := q - b
  have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
    have hqZ : (77 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq77
    set v : ℤ := (q : ℤ) - 77
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hid : (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 =
        v ^ 3 + 161 * v ^ 2 + 6587 * v + 8533 := by dsimp only [v]; ring
    have hpos : (0 : ℤ) < (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 := by rw [hid]; positivity
    exact_mod_cast (show 70 * ((q : ℤ) + 3) ^ 2 < (q : ℤ) ^ 3 by linarith)
  have hlow_raw := subdiag_pLin_collar_floor_70 (q := q) (r := q + 3) (by omega) (by omega) hwedge free reg
  have hlow : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pLinC (q + 3) 1 s ≤ (puncture D V v s).card := by
    intro v hv s hs
    cases s with
    | zero => simp [pLinC_zero]
    | succ s' =>
      have h := hlow_raw (s' + 1) (by omega) (by omega) v hv
      unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
      exact h
  have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hU'SV (hpUS x hx)
  have hFarc_e : ∀ x y, F (eMap x) (eMap y) = D x y := fun x y => by rw [hFarc, hpe, hpe]
  -- Pointwise lower bounds on `(U'.filter (fun x => RelV D V R z x)).card` for regular `z ∈ L i` (`1 ≤ i ≤ k`):
  have houtR_ell : ∀ R, 1 ≤ R → R < q → ∀ i ∈ Icc 1 k, ∀ z ∈ L i,
      k - i + 1 ≤ R → pLinC (q + 3) 1 (k - i + 1) - (q + 3) ≤
        (U'.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq i hi z hz hfit
    obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
    have hzV : z ∈ V := sub i hi1 (by omega) hz
    have hz_in : z ∈ (Icc 1 i).biUnion L := mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hz⟩
    have hsub : puncture D V z (k - i + 1) \ N ⊆ U'.filter (fun x => RelV D V R z x) := by
      intro x hx
      obtain ⟨hxp, hxN⟩ := mem_sdiff.mp hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hwk := bfs_depth m x hxm
      have hx_in := (walk_in_layers_q3 (k := k) (fun a ha1 hak => stepL a ha1 (by omega))
        m i z x hi1 (by omega) hz_in hwk).1
      have hxU' : x ∈ U' := by
        obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx_in
        by_cases hck : c ≤ k
        · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hxc⟩)
        · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
          exact (hxN (show x ∈ L (k + 1) from hceq ▸ hxc)).elim
      have hne : z ≠ x := fun he => root_not_mem_puncture (he ▸ hxp)
      exact mem_filter.mpr ⟨hxU', hne, m, by omega, hwk⟩
    have hc1 := hlow z hzV (k - i + 1) (by omega)
    have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (k - i + 1)) (t := N)
    have hc3 := card_le_card hsub
    omega
  have houtR_dp : ∀ R, 1 ≤ R → R < q → ∀ i ∈ Icc 1 k, ∀ z ∈ L i,
      dpMonoSubdiag q (q + 3) d R (pLinC (q + 3) 1) (k - i) - (d * (d - 1) + 5) ≤
        (U'.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq i hi z hz
    obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
    have hzU : z ∈ U := mem_biUnion.mpr ⟨i, hi, hz⟩
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ (mem_union_left _ hzU))
    have hz_in : z ∈ (Icc 1 i).biUnion L := mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hz⟩
    set t := k - i
    have hpref : ∀ s ≤ min t R, pLinC (q + 3) 1 s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hw_in, hwkU⟩ := walk_in_layers_q3 (k := k) (fun a ha1 hak => stepL a ha1 (by omega))
          m i z w hi1 (by omega) hz_in hwk
        have hwkUS : Walk D (U' ∪ S) z w m :=
          (hwkU (by omega)).mono fun y hy => by
            obtain ⟨c, hc, hyc⟩ := mem_biUnion.mp hy
            exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, hyc⟩))
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_q3 heMem hFarc_e hwkUS
        have hene : eMap w ≠ eMap z := fun he => root_not_mem_puncture ((heInj he) ▸ hw)
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ (mem_union_left _ hwU)), m, hms, hlift⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hene
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (hlow z (hUV hzU) s (by omega)).trans hc
    have hjump : t + 1 ≤ R → pLinC (q + 3) 1 (t + 1) + d - (q + 3) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hfit
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hmem := (walk_in_layers_q3 (k := k) (fun a ha1 hak => stepL a ha1 (by omega))
          m i z w hi1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hmem
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS : Walk D (U' ∪ S) z w m := (walk_into_US_q3 (k := k) (fun a ha1 hak => stepL a ha1 (by omega))
          hi1 (by omega) hz_in hwUS hwk).mono (fun y hy => by
            rcases mem_union.mp hy with hyU | hyS
            · exact mem_union_left _ (mem_union_left _ hyU)
            · exact mem_union_right _ hyS)
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_q3 heMem hFarc_e hwkUS
        have hene : eMap w ≠ eMap z := fun he => root_not_mem_puncture ((heInj he) ▸ hwp)
        have hw_in : w ∈ U' ∪ S := by
          rcases mem_union.mp hwUS with h1 | h2
          · exact mem_union_left _ (mem_union_left _ h1)
          · exact mem_union_right _ h2
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) :=
          mem_ball.mpr ⟨heMem w hw_in, m, hms, hlift⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hene
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      have hc1 := hlow z (hUV hzU) (t + 1) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      omega
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg (pLinC_mono (q + 3) 1) (by omega : d ≤ q + 3) hpref hjump
      (by omega) (by omega) (by omega)
    let eU' := U'.image eMap
    have heU'_sub : eU' ⊆ Uc := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
      exact heMem w (mem_union_left _ hw)
    have hproj_sub : (puncture F Uc (eMap z) R ∩ eU') ⊆ (U'.filter (fun x => RelV D V R z x)).image eMap := by
      intro x hx
      obtain ⟨hxp, hxe⟩ := mem_inter.mp hx
      obtain ⟨w, hwU', rfl⟩ := mem_image.mp hxe
      obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hxp
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hwk := proj_walk_q3 hpV hFarc (bfs_depth m (eMap w) hwm)
      rw [hpe, hpe] at hwk
      have hne : z ≠ w := fun he => root_not_mem_puncture (he ▸ hxp)
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hwU', hne, m, by omega, hwk⟩, rfl⟩
    have hc_inter := card_le_card hproj_sub
    rw [card_image_of_injective _ heInj] at hc_inter
    have hc_union := card_union_add_card_inter (puncture F Uc (eMap z) R) eU'
    have hU'_card_e : eU'.card = U'.card := card_image_of_injective U' heInj
    have hunion_sub : puncture F Uc (eMap z) R ∪ eU' ⊆ Uc :=
      union_subset (fun x hx => puncture_sub hez hx) heU'_sub
    have hunion_card := card_le_card hunion_sub
    omega
  -- Symmetric `RelV` double counting on `U'`:
  have hsym_le : ∑ z ∈ U', ((U'.filter (fun x => RelV D V a z x)).card +
      (U'.filter (fun x => RelV D V b z x)).card) ≤ U'.card * (U'.card - 1) := by
    have hrel_disj : ∀ z ∈ U', Disjoint (U'.filter (fun x => RelV D V b x z))
        (U'.filter (fun x => RelV D V a z x)) := by
      intro z _
      refine disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨hxz, m1, hm1, w1⟩ := (mem_filter.mp h1).2
      obtain ⟨_, m2, hm2, w2⟩ := (mem_filter.mp h2).2
      have hm1_pos : 1 ≤ m1 := by cases w1 with | refl => exact (hxz rfl).elim | step _ _ _ => omega
      exact free z (m2 + m1) (by omega) (by omega) (w2.append w1)
    have hsum1 : ∑ z ∈ U', ((U'.filter (fun x => RelV D V b x z)).card +
        (U'.filter (fun x => RelV D V a z x)).card) ≤ U'.card * (U'.card - 1) := by
      calc ∑ z ∈ U', ((U'.filter (fun x => RelV D V b x z)).card +
              (U'.filter (fun x => RelV D V a z x)).card)
          ≤ ∑ _z ∈ U', (U'.card - 1) := sum_le_sum fun z hz => by
              have hunion : U'.filter (fun x => RelV D V b x z) ∪ U'.filter (fun x => RelV D V a z x) ⊆
                  U'.erase z := by
                intro x hx
                rcases mem_union.mp hx with h1 | h2
                · exact mem_erase.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).1⟩
                · exact mem_erase.mpr ⟨(mem_filter.mp h2).2.1.symm, (mem_filter.mp h2).1⟩
              have hc := card_le_card hunion
              rw [card_union_of_disjoint (hrel_disj z hz), card_erase_of_mem hz] at hc
              exact hc
        _ = U'.card * (U'.card - 1) := by rw [sum_const, smul_eq_mul]
    have hswap : ∑ z ∈ U', (U'.filter (fun x => RelV D V b x z)).card =
        ∑ z ∈ U', (U'.filter (fun x => RelV D V b z x)).card := by
      have h1 : ∀ z ∈ U', (U'.filter (fun x => RelV D V b x z)).card =
          ∑ x ∈ U', if RelV D V b x z then 1 else 0 := fun _ _ => by rw [card_filter]
      have h2 : ∀ z ∈ U', (U'.filter (fun x => RelV D V b z x)).card =
          ∑ x ∈ U', if RelV D V b z x then 1 else 0 := fun _ _ => by rw [card_filter]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl h2]
    rw [sum_add_distrib, ← hswap, ← sum_add_distrib]
    have hcomm : ∀ z ∈ U', (U'.filter (fun x => RelV D V a z x)).card +
        (U'.filter (fun x => RelV D V b x z)).card =
        (U'.filter (fun x => RelV D V b x z)).card +
        (U'.filter (fun x => RelV D V a z x)).card := fun _ _ => Nat.add_comm _ _
    rw [sum_congr rfl hcomm]; exact hsum1
  -- Drop the `Z2` terms (`≥ 0`) and combine `ell` + `dp` on `U = (Icc 1 k).biUnion L`:
  set g_reg : ℕ → ℕ := fun i =>
    max (pLinC (q + 3) 1 (k - i + 1) - (q + 3)) (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) (k - i) - (d * (d - 1) + 5)) +
    max (pLinC (q + 3) 1 (k - i + 1) - (q + 3)) (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) (k - i) - (d * (d - 1) + 5))
  have hsum_reg : ∑ i ∈ Icc 1 k, (L i).card * g_reg i ≤ (U.card + 2) * (U.card + 1) := by
    have hdisj_Icc : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i₁ hi₁ i₂ hi₂ hne =>
      disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
        (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
    have h1 : ∑ i ∈ Icc 1 k, (L i).card * g_reg i ≤
        ∑ z ∈ U, ((U'.filter (fun x => RelV D V a z x)).card +
          (U'.filter (fun x => RelV D V b z x)).card) := by
      calc ∑ i ∈ Icc 1 k, (L i).card * g_reg i
          = ∑ i ∈ Icc 1 k, ∑ _z ∈ L i, g_reg i := sum_congr rfl fun i _ => by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ Icc 1 k, ∑ z ∈ L i, ((U'.filter (fun x => RelV D V a z x)).card +
              (U'.filter (fun x => RelV D V b z x)).card) :=
            sum_le_sum fun i hi => sum_le_sum fun z hz => Nat.add_le_add
              (max_le (houtR_ell a (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) i hi z hz (by dsimp only [a, b]; omega))
                (houtR_dp a (by dsimp only [a, b]; omega) (by dsimp only [a, b]; omega) i hi z hz))
              (max_le (houtR_ell b (by dsimp only [b]; omega) (by dsimp only [b]; omega) i hi z hz (by dsimp only [b]; omega))
                (houtR_dp b (by dsimp only [b]; omega) (by dsimp only [b]; omega) i hi z hz))
        _ = ∑ z ∈ U, ((U'.filter (fun x => RelV D V a z x)).card +
              (U'.filter (fun x => RelV D V b z x)).card) := (sum_biUnion hdisj_Icc).symm
    have h2 : ∑ z ∈ U, ((U'.filter (fun x => RelV D V a z x)).card +
          (U'.filter (fun x => RelV D V b z x)).card) ≤
        ∑ z ∈ U', ((U'.filter (fun x => RelV D V a z x)).card +
          (U'.filter (fun x => RelV D V b z x)).card) := by
      rw [show U' = U ∪ Z2 from rfl, sum_union hUZ2]; exact Nat.le_add_right _ _
    have h3 : U'.card * (U'.card - 1) = (U.card + 2) * (U.card + 1) := by rw [hU'card]; simp
    omega
  -- Exact Abel summation against `S i := ((Icc 1 i).biUnion L).card` (`|L i| = S i - S (i - 1)`, `2 * u < k`):
  set S : ℕ → ℕ := fun i => if i = 0 then 0 else ((Icc 1 i).biUnion L).card
  set rZ : ℤ := ((q + 3 : ℕ) : ℤ)
  set rpZ : ℤ := ((q + 2 : ℕ) : ℤ)
  have hS_step : ∀ i, 1 ≤ i → i ≤ k → ((L i).card : ℤ) = (S i : ℤ) - (S (i - 1) : ℤ) := by
    intro i hi1 hik
    cases i with
    | zero => omega
    | succ i' =>
      cases i' with
      | zero => simp [S]
      | succ i'' =>
        dsimp only [S]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have heq : Icc 1 (i'' + 1 + 1) = insert (i'' + 1 + 1) (Icc 1 (i'' + 1)) := by
          ext c; simp only [mem_Icc, mem_insert]; omega
        have hd : Disjoint (L (i'' + 1 + 1)) ((Icc 1 (i'' + 1)).biUnion L) :=
          disjoint_right.mpr fun y hy hy2 => by
            obtain ⟨c, hc, hyc⟩ := mem_biUnion.mp hy
            exact disjoint_left.mp (disj (i'' + 1 + 1) c (by omega) (by omega) (mem_Icc.mp hc).1
              (by have := (mem_Icc.mp hc).2; omega) (by have := (mem_Icc.mp hc).2; omega)) hy2 hyc
        rw [heq, biUnion_insert, card_union_of_disjoint hd]; push_cast; ring
  have hS_lower : ∀ i, 1 ≤ i → i ≤ k → rZ * (i : ℤ) - (rZ * (k : ℤ) - (U.card : ℤ)) ≤ (S i : ℤ) := by
    intro i hi1 hik
    -- `U.card - S i = ∑_{m = i + 1}^k |L m| ≤ (k - i) * r`!
    have htail : U.card - S i ≤ (k - i) * (q + 3) := by
      have hsplit_Icc : Icc 1 k = Icc 1 i ∪ Icc (i + 1) k := by
        ext c; simp only [mem_Icc, mem_union]; omega
      have hdisj_Icc : Disjoint (Icc 1 i) (Icc (i + 1) k) :=
        disjoint_left.mpr fun c h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
      have hdisj_U : Disjoint ((Icc 1 i).biUnion L) ((Icc (i + 1) k).biUnion L) :=
        disjoint_left.mpr fun y h1 h2 => by
          obtain ⟨c1, hc1, hy1⟩ := mem_biUnion.mp h1
          obtain ⟨c2, hc2, hy2⟩ := mem_biUnion.mp h2
          exact disjoint_left.mp (disj c1 c2 (mem_Icc.mp hc1).1 (by have := (mem_Icc.mp hc1).2; omega)
            (by have := (mem_Icc.mp hc2).1; omega) (by have := (mem_Icc.mp hc2).2; omega)
            (by have := (mem_Icc.mp hc1).2; have := (mem_Icc.mp hc2).1; omega)) hy1 hy2
      have hU_eq : U.card = S i + ((Icc (i + 1) k).biUnion L).card := by
        dsimp only [U, S]; simp only [show i ≠ 0 by omega, ↓reduceIte]
        rw [hsplit_Icc, union_biUnion, card_union_of_disjoint hdisj_U]
      have hdisj_tail : Set.PairwiseDisjoint (Icc (i + 1) k : Set ℕ) L := fun c1 hc1 c2 hc2 hne =>
        disj c1 c2 (by have := (mem_Icc.mp hc1).1; omega) (by have := (mem_Icc.mp hc1).2; omega)
          (by have := (mem_Icc.mp hc2).1; omega) (by have := (mem_Icc.mp hc2).2; omega) hne
      have htail_le : ((Icc (i + 1) k).biUnion L).card ≤ (k - i) * (q + 3) := by
        rw [card_biUnion hdisj_tail]
        calc ∑ c ∈ Icc (i + 1) k, (L c).card
            ≤ ∑ _c ∈ Icc (i + 1) k, (q + 3) := sum_le_sum fun c hc =>
                (hL_exact c (by have := (mem_Icc.mp hc).1; omega) (by have := (mem_Icc.mp hc).2; omega)).2
          _ = (k - i) * (q + 3) := by rw [sum_const, Nat.card_Icc, smul_eq_mul, show k + 1 - (i + 1) = k - i by omega]
      omega
    have hS_le_U : S i ≤ U.card := by
      dsimp only [U, S]; simp only [show i ≠ 0 by omega, ↓reduceIte]
      exact card_le_card (biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right hik))
    zify [hS_le_U, hik] at htail
    dsimp only [rZ]; push_cast; nlinarith
  -- Compute exact Abel identity: `∑_{i=1}^k |L i| * (2 * rp * (k - i)) = 2 * rp * ∑_{i=1}^{k-1} S i`!
  have hsum_ell : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (2 * rpZ * ((k - i : ℕ) : ℤ)) =
      2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by
    have hrew : ∀ i ∈ Icc 1 k, ((L i).card : ℤ) * (2 * rpZ * ((k - i : ℕ) : ℤ)) =
        ((S i : ℤ) - (S (i - 1) : ℤ)) * (2 * rpZ * ((k : ℤ) - (i : ℤ))) := by
      intro i hi
      obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
      rw [hS_step i hi1 hik, Nat.cast_sub hik]
    rw [sum_congr rfl hrew]
    exact abel_weighted_sum_q3 S rpZ k hk1 (by simp [S])
  -- Lower bound `∑_{i=1}^{k-1} S i` via `hS_lower` with `Dk := r * k - U.card ≤ k + 2`:
  set Dk : ℤ := rZ * (k : ℤ) - (U.card : ℤ)
  have hDk_nn : 0 ≤ Dk := by
    have hUZ : (U.card : ℤ) ≤ rZ * (k : ℤ) := by dsimp only [rZ]; exact_mod_cast hU_le_rk
    dsimp only [Dk]; linarith
  have hDk_le : Dk ≤ (k : ℤ) + 2 := by
    have hU_ge : (q + 2) * k - 2 ≤ U.card := by
      have hdisj_Icc : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i₁ hi₁ i₂ hi₂ hne =>
        disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
          (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
      rw [show U.card = ∑ i ∈ Icc 1 k, (L i).card from card_biUnion hdisj_Icc]
      have h1mem : 1 ∈ Icc 1 k := mem_Icc.mpr ⟨le_rfl, hk1⟩
      rw [← add_sum_erase _ _ h1mem]
      have hrest : (k - 1) * (q + 2) ≤ ∑ i ∈ (Icc 1 k).erase 1, (L i).card := by
        calc (k - 1) * (q + 2)
            = ∑ _i ∈ (Icc 1 k).erase 1, (q + 2) := by
                rw [sum_const, card_erase_of_mem h1mem, Nat.card_Icc, smul_eq_mul,
                  show k + 1 - 1 - 1 = k - 1 by omega]
          _ ≤ ∑ i ∈ (Icc 1 k).erase 1, (L i).card := sum_le_sum fun i hi => by
                have hne1 : i ≠ 1 := (mem_erase.mp hi).1
                have hiI := mem_Icc.mp (mem_of_mem_erase hi)
                exact (hL_exact i (by omega) (by omega)).1
      have hmul : (q + 2) * k = (q + 2) + (k - 1) * (q + 2) := by
        zify [hk1]; ring
      omega
    have hdiff : (q + 3) * k = (q + 2) * k + k := by ring
    have hleN : (q + 3) * k ≤ U.card + k + 2 := by omega
    have hleZ : (((q + 3) * k : ℕ) : ℤ) ≤ ((U.card + k + 2 : ℕ) : ℤ) := by exact_mod_cast hleN
    dsimp only [Dk, rZ]; push_cast at hleZ ⊢; linarith
  have hsum_S_lb : rZ * (k : ℤ) * ((k : ℤ) - 1) - 2 * ((k : ℤ) - 1) * Dk ≤
      2 * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by
    have h1 : ∑ i ∈ Icc 1 (k - 1), (rZ * (i : ℤ) - Dk) ≤ ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) :=
      sum_le_sum fun i hi => hS_lower i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
    rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul] at h1
    have hmul2 := mul_le_mul_of_nonneg_left h1 (by omega : (0 : ℤ) ≤ 2)
    have hlin : 2 * ∑ i ∈ Icc 1 (k - 1), (i : ℤ) = ((k : ℤ) - 1) * (k : ℤ) := by
      have hid : ∀ m : ℕ, 2 * ∑ i ∈ Icc 1 m, (i : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring
      have h := hid (k - 1)
      have hkZ : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
      rw [hkZ] at h; linarith
    have hcard : ((k - 1 + 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hcard] at hmul2
    linear_combination hmul2 - rZ * hlin
  -- Split `∑ |L i| * g_reg i` into `∑ |L i| * 2 * rp * (k - i)` + `rp * ∑_{t ∈ range (2*u)} g_ex t`:
  set g_ex : ℕ → ℤ := fun t => (g_reg (k - t) : ℤ) - 2 * rpZ * (t : ℤ)
  have hsplit_ex : rpZ * ∑ t ∈ range (2 * u), g_ex t ≤
      ((U.card : ℤ) + 2) * ((U.card : ℤ) + 1) - 2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by
    have hdiff_nn : ∀ i ∈ Icc 1 k, (0 : ℤ) ≤ ((L i).card : ℤ) * ((g_reg i : ℤ) - 2 * rpZ * ((k - i : ℕ) : ℤ)) := by
      intro i hi
      have h1 : 2 * (pLinC (q + 3) 1 (k - i + 1) - (q + 3)) ≤ g_reg i := by
        have hsum2 := Nat.add_le_add (le_max_left (pLinC (q + 3) 1 (k - i + 1) - (q + 3))
          (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) (k - i) - (d * (d - 1) + 5)))
          (le_max_left (pLinC (q + 3) 1 (k - i + 1) - (q + 3))
          (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) (k - i) - (d * (d - 1) + 5)))
        dsimp only [g_reg]; omega
      have hp_eq : pLinC (q + 3) 1 (k - i + 1) - (q + 3) = (q + 2) * (k - i) := by
        unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
        rw [Nat.mul_succ]; omega
      rw [hp_eq] at h1
      have h2 : 2 * rpZ * ((k - i : ℕ) : ℤ) ≤ (g_reg i : ℤ) := by
        have hZ : ((2 * ((q + 2) * (k - i)) : ℕ) : ℤ) ≤ (g_reg i : ℤ) := by exact_mod_cast h1
        dsimp only [rpZ]; push_cast at hZ ⊢; linarith
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hsub_top : (range (2 * u)).image (fun t => k - t) ⊆ Icc 1 k := by
      intro i hi; obtain ⟨t, ht, rfl⟩ := mem_image.mp hi; have := mem_range.mp ht
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun t : ℕ => k - t) (range (2 * u) : Set ℕ) := fun t₁ ht₁ t₂ ht₂ he => by
      have := mem_range.mp ht₁; have := mem_range.mp ht₂; dsimp only at he; omega
    have hle1 : ∑ i ∈ (range (2 * u)).image (fun t => k - t),
          ((L i).card : ℤ) * ((g_reg i : ℤ) - 2 * rpZ * ((k - i : ℕ) : ℤ)) ≤
        ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * ((g_reg i : ℤ) - 2 * rpZ * ((k - i : ℕ) : ℤ)) :=
      sum_le_sum_of_subset_of_nonneg hsub_top (fun i hi _ => hdiff_nn i hi)
    rw [sum_image hinj] at hle1
    have hle2 : rpZ * ∑ t ∈ range (2 * u), g_ex t ≤
        ∑ t ∈ range (2 * u), ((L (k - t)).card : ℤ) * ((g_reg (k - t) : ℤ) - 2 * rpZ * ((k - (k - t) : ℕ) : ℤ)) := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have htm := mem_range.mp ht
      have hkt : k - (k - t) = t := by omega
      rw [hkt]
      have hLge : rpZ ≤ ((L (k - t)).card : ℤ) := by
        dsimp only [rpZ]; exact_mod_cast (hL_exact (k - t) (by omega) (by omega)).1
      have hnn : 0 ≤ g_ex t := by
        have h1 : 2 * (pLinC (q + 3) 1 (k - (k - t) + 1) - (q + 3)) ≤ g_reg (k - t) := by
          have hsum2 := Nat.add_le_add (le_max_left (pLinC (q + 3) 1 (k - (k - t) + 1) - (q + 3))
            (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) (k - (k - t)) - (d * (d - 1) + 5)))
            (le_max_left (pLinC (q + 3) 1 (k - (k - t) + 1) - (q + 3))
            (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) (k - (k - t)) - (d * (d - 1) + 5)))
          dsimp only [g_reg]; omega
        have hp_eq : pLinC (q + 3) 1 (k - (k - t) + 1) - (q + 3) = (q + 2) * t := by
          rw [hkt]; unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
          rw [Nat.mul_succ]; omega
        rw [hp_eq] at h1
        have hZ : ((2 * ((q + 2) * t) : ℕ) : ℤ) ≤ (g_reg (k - t) : ℤ) := by exact_mod_cast h1
        dsimp only [g_ex, rpZ]; push_cast at hZ ⊢; linarith
      exact mul_le_mul_of_nonneg_right hLge hnn
    have hsum_regZ : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (g_reg i : ℤ) ≤
        ((U.card : ℤ) + 2) * ((U.card : ℤ) + 1) := by exact_mod_cast hsum_reg
    have hsub_sum : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * ((g_reg i : ℤ) - 2 * rpZ * ((k - i : ℕ) : ℤ)) =
        (∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (g_reg i : ℤ)) -
        (∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (2 * rpZ * ((k - i : ℕ) : ℤ))) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => by ring
    linarith
  -- Bound RHS `≤ r * k * (r + k + 2) + 2`:
  have hrhs_le : ((U.card : ℤ) + 2) * ((U.card : ℤ) + 1) - 2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) ≤
      rZ * (k : ℤ) * (rZ + (k : ℤ) + 2) + 2 := by
    have hmul_S := mul_le_mul_of_nonneg_left hsum_S_lb (by positivity : (0 : ℤ) ≤ rpZ)
    have hU_eq : (U.card : ℤ) = rZ * (k : ℤ) - Dk := by dsimp only [Dk]; ring
    have hrp_eq : rpZ = rZ - 1 := by dsimp only [rpZ, rZ]; omega
    have hDk_prod : Dk * (Dk - 2 * (k : ℤ) - 2 * rZ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hDk_nn (by dsimp only [rZ]; omega)
    have hid : (rZ * (k : ℤ) - Dk + 2) * (rZ * (k : ℤ) - Dk + 1) -
        (rZ - 1) * (rZ * (k : ℤ) * ((k : ℤ) - 1) - 2 * ((k : ℤ) - 1) * Dk) =
        rZ * (k : ℤ) * (rZ + (k : ℤ) + 2) + 2 + Dk * (Dk - 2 * (k : ℤ) - 2 * rZ - 1) := by ring
    rw [hrp_eq] at hmul_S ⊢
    rw [hU_eq]
    have hmul_eq : (rZ - 1) * (2 * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ)) =
        2 * (rZ - 1) * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by ring
    linarith
  -- Apply `q3_pair_sum_cert_u`!
  have hg_pt : ∀ t < 2 * u,
      ((dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) +
        (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)) -
        2 * rpZ * (t : ℤ) - 2 - 2 * ((d : ℤ) * ((d : ℤ) + 1) + 10) ≤ g_ex t := by
    intro t ht
    have hkt : k - (k - t) = t := by omega
    have h1 : (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t - (d * (d - 1) + 5)) +
        (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t - (d * (d - 1) + 5)) ≤ g_reg (k - t) := by
      dsimp only [g_reg]; rw [hkt]; exact Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
    have h1Z : ((dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t : ℤ) - ((d * (d - 1) + 5 : ℕ) : ℤ)) +
        ((dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ) - ((d * (d - 1) + 5 : ℕ) : ℤ)) ≤
        (g_reg (k - t) : ℤ) := by
      have hZ : ((dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t - (d * (d - 1) + 5) : ℕ) : ℤ) +
          ((dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t - (d * (d - 1) + 5) : ℕ) : ℤ) ≤
          (g_reg (k - t) : ℤ) := by exact_mod_cast h1
      omega
    have hbill_le : ((d * (d - 1) + 5 : ℕ) : ℤ) + 1 ≤ (d : ℤ) * ((d : ℤ) + 1) + 10 := by
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; nlinarith only [hd0]
    dsimp only [g_ex, a]; linarith
  have hcert := q3_pair_sum_cert_u hq77 hodd (g := g_ex) hg_pt
  have hrhs_cmp : 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) + 2) + 2) ≤
      rZ * ((q : ℤ) - 5) * (2 * rZ + (q : ℤ) - 5) + 4 * rZ ^ 2 := by
    have hk_le : 2 * (k : ℤ) ≤ (q : ℤ) - 7 := by omega
    have h1 : 2 * (rZ * (k : ℤ)) ≤ rZ * ((q : ℤ) - 7) := by
      have := mul_le_mul_of_nonneg_left hk_le (by positivity : (0 : ℤ) ≤ rZ)
      have hid : rZ * (2 * (k : ℤ)) = 2 * (rZ * (k : ℤ)) := by ring
      linarith
    have h2 : 2 * (rZ + (k : ℤ) + 2) ≤ 2 * rZ + (q : ℤ) - 3 := by linarith
    have hp := mul_le_mul h1 h2 (by positivity) (mul_nonneg (by positivity) (by omega))
    have hid : 2 * (rZ * (k : ℤ)) * (2 * (rZ + (k : ℤ) + 2)) = 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) + 2)) := by ring
    have hr_eq : rZ = (q : ℤ) + 3 := by dsimp only [rZ]; push_cast; ring
    have hr_ge : 80 ≤ rZ := by omega
    nlinarith only [hp, hid, hr_eq, hr_ge]
  dsimp only [rZ, rpZ, u] at hcert hsplit_ex hrhs_le hrhs_cmp
  linarith

/-! ### 5. Concrete Non-Circular `F_full` & `F_weak`, Corollary 2.2, & Pillar 3 Exhaustion -/

/-- Minimal `Δ = 3` fan vertices `fanN3 ⊆ V`. -/
noncomputable def fanN3 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical exact V.filter (fun w => ∃ N' T, IsMinFanDelta D V q 3 N' T ∧ w ∈ N')

theorem mem_fanN3 {D : CH.Digraph} {V N' T : Finset ℕ} {q w : ℕ}
    (hfan : IsMinFanDelta D V q 3 N' T) (hw : w ∈ N') : w ∈ fanN3 D V q := by
  classical exact mem_filter.mpr ⟨hfan.1 hw, N', T, hfan, hw⟩

/-- Concrete, 100% non-circular structural predicate for extra `F_full` vertices
(covering Corollary 2.2 Subcases A & B and Case 4.1 & Case 4.2 of Theorem 4.1!). -/
def IsFfullExtra (D : CH.Digraph) (V : Finset ℕ) (q z : ℕ) : Prop :=
  ∃ M T₁ N₁ T₂ : Finset ℕ,
    IsMinFanDelta D V q 3 M T₁ ∧ M.card = q + 1 ∧
    N₁ ⊆ T₁ ∧ IsMinFanDelta D V q 3 N₁ T₂ ∧
    Disjoint M T₂ ∧ Disjoint T₁ T₂ ∧
    z ∈ V ∧ z ∉ M ∧ z ∉ T₁ ∧ z ∉ T₂ ∧
    (outN D M z).Nonempty ∧ (outN D N₁ z).Nonempty ∧
    (∀ x ∈ T₁, x ∉ N₁ → outN D V x ⊆ N₁ ∪ T₂) ∧
    ((∃ v₁ ∈ outN D N₁ z, (outN D N₁ v₁).card = 1) ∨
     (∃ x₀ ∈ outN D N₁ z, ∃ W ⊆ outN D V z,
       Disjoint W M ∧ Disjoint W T₁ ∧
       Disjoint W (setBall2 D V (outN D T₂ x₀) (q / 2 - 1)) ∧
       q ≤ W.card + (outN D M z).card))

/-- Concrete, 100% non-circular `F_full := fanN3 ∪ F_full_extra`. -/
noncomputable def F_full (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical exact fanN3 D V q ∪ V.filter (IsFfullExtra D V q)

theorem F_full_subset (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : F_full D V q ⊆ V := by
  classical exact union_subset (filter_subset _ V) (filter_subset _ V)

theorem fanN3_subset_F_full (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) :
    fanN3 D V q ⊆ F_full D V q := by
  classical exact subset_union_left

/-- `V₁`-core vertex of a wide `4`-excess fan `IsWideFan4`. -/
def IsWideFanV1 (D : CH.Digraph) (V : Finset ℕ) (q z : ℕ) : Prop :=
  ∃ N₀ T₀ : Finset ℕ, IsWideFan4 D V q N₀ T₀ ∧ z ∈ N₀ ∧ (outN D N₀ z).card = 1

/-- Concrete, 100% non-circular structural predicate for run-start weak fan vertices
(covering ALL subcases of Case 4.3 and Case 4.4 of Theorem 4.1!). -/
def IsRunStartWeak (D : CH.Digraph) (V : Finset ℕ) (q z : ℕ) : Prop :=
  ∃ (T_seed Q_b Q_b1 : Finset ℕ),
    T_seed ⊆ V ∧ q ≤ T_seed.card ∧ T_seed.card ≤ q + 2 ∧
    Q_b ⊆ puncture D V z (q / 2) ∧
    Q_b1 ⊆ puncture D V z (q / 2 + 1) ∧
    setBall2 D V T_seed (q / 2 - 2) ⊆ puncture D V z (q / 2) ∧
    setBall2 D V T_seed (q / 2 - 1) ⊆ puncture D V z (q / 2 + 1) ∧
    Disjoint Q_b (setBall2 D V T_seed (q / 2 - 2)) ∧
    Disjoint Q_b1 (setBall2 D V T_seed (q / 2 - 1)) ∧
    (q + 3) + (q / 2 - 4) + (q + 3 - T_seed.card) ≤ Q_b.card + 1 ∧
    (q + 3) + (q / 2 - 3) + (q + 3 - T_seed.card) ≤ Q_b1.card + 1 ∧
    q / 2 ≤ (Q_b ∩ fanN3 D V q).card

/-- Concrete, 100% non-circular `F_weak ⊆ V \ F_full`. -/
noncomputable def F_weak (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical exact (V \ F_full D V q).filter (fun z => IsWideFanV1 D V q z ∨ IsRunStartWeak D V q z)

theorem F_weak_subset (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : F_weak D V q ⊆ V := by
  classical exact (filter_subset _ _).trans sdiff_subset

theorem F_full_disjoint_F_weak (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) :
    Disjoint (F_full D V q) (F_weak D V q) := by
  classical
  exact disjoint_right.mpr fun z hz => (mem_sdiff.mp (mem_filter.mp hz).1).2

theorem mem_F_full_or_F_weak_of_weak {D : CH.Digraph} {V : Finset ℕ} {q z : ℕ}
    (hzV : z ∈ V) (hw : IsWideFanV1 D V q z ∨ IsRunStartWeak D V q z) :
    z ∈ F_full D V q ∪ F_weak D V q := by
  classical
  by_cases hf : z ∈ F_full D V q
  · exact mem_union_left _ hf
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzV, hf⟩, hw⟩)

/-- **Corollary 2.2 (Abstract Form):**
If `M ⊆ V` (`|M| = q + 1`, `IsMinFanDelta M T₁`), `N₁ ⊆ T₁` (`IsMinFanDelta N₁ T₂`),
`∀ x ∈ T₁, x ∉ N₁ → outN D V x ⊆ N₁ ∪ T₂`, and `z₀ ∈ V \ (M ∪ T₁ ∪ T₂)` satisfies
`outN D V z₀ ⊆ M ∪ T₁`, then `z₀ ∈ F_full D V q`! -/
theorem cor22_mem_F_full {D : CH.Digraph} {V M T₁ N₁ T₂ : Finset ℕ} {q z0 : ℕ}
    (hq4 : 4 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hfanM : IsMinFanDelta D V q 3 M T₁) (hMcard : M.card = q + 1)
    (hN1T1 : N₁ ⊆ T₁) (hfan1 : IsMinFanDelta D V q 3 N₁ T₂)
    (hMT2 : Disjoint M T₂) (hT1T2 : Disjoint T₁ T₂)
    (hT1_cl : ∀ x ∈ T₁, x ∉ N₁ → outN D V x ⊆ N₁ ∪ T₂)
    (hz0V : z0 ∈ V) (hz0M : z0 ∉ M) (hz0T1 : z0 ∉ T₁) (hz0T2 : z0 ∉ T₂)
    (hz0_out : outN D V z0 ⊆ M ∪ T₁) :
    z0 ∈ F_full D V q := by
  classical
  have hT1card : T₁.card = q + 2 := by have := hfanM.2.2.2.2.2.1; omega
  have hN1card_le : N₁.card ≤ q + 2 := (card_le_card hN1T1).trans hT1card.le
  have hT1_sdiff_le : (T₁ \ N₁).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hN1T1; have := hfan1.2.2.2.1; omega
  -- `k_z = |outN D M z0| ≥ 1` and `t_z = |outN D T₁ z0| ≥ 2`:
  have hsplit : outN D V z0 ⊆ outN D M z0 ∪ outN D T₁ z0 := fun y hy => by
    rcases mem_union.mp (hz0_out hy) with hyM | hyT
    · exact mem_union_left _ (mem_outN.mpr ⟨hyM, (mem_outN.mp hy).2⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
  have hkz_pos : (outN D M z0).Nonempty := by
    have hc := (reg z0 hz0V).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    have hTle : (outN D T₁ z0).card ≤ T₁.card := card_le_card outN_subset
    exact card_pos.mp (by omega)
  have htz_ge2 : 2 ≤ (outN D T₁ z0).card := by
    have hc := (reg z0 hz0V).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    have hMle : (outN D M z0).card ≤ M.card := card_le_card outN_subset
    omega
  have hN1_ne : (outN D N₁ z0).Nonempty := by
    have hsub : outN D T₁ z0 ⊆ outN D N₁ z0 ∪ (T₁ \ N₁) := fun y hy => by
      by_cases hyN : y ∈ N₁
      · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_outN.mp hy).1, hyN⟩)
    have hc := htz_ge2.trans ((card_le_card hsub).trans (card_union_le _ _))
    exact card_pos.mp (by omega)
  let V1 := N₁.filter (fun v => (outN D N₁ v).card = 1)
  obtain ⟨hV1ge, _⟩ : q - 1 ≤ V1.card ∧ (N₁ \ V1).card ≤ 3 :=
    minFan3_V1_card_ge_of_card_le_q2 (by omega) free hfan1 hN1card_le
  refine mem_union_right _ (mem_filter.mpr ⟨hz0V, M, T₁, N₁, T₂, hfanM, hMcard, hN1T1, hfan1,
    hMT2, hT1T2, hz0V, hz0M, hz0T1, hz0T2, hkz_pos, hN1_ne, hT1_cl, ?_⟩)
  by_cases hhitV1 : ∃ v₁ ∈ outN D N₁ z0, (outN D N₁ v₁).card = 1
  · exact Or.inl hhitV1
  · right
    obtain ⟨x₀, hx₀⟩ := hN1_ne
    have hT1_noV1 : outN D T₁ z0 ⊆ T₁ \ V1 := fun y hy => by
      refine mem_sdiff.mpr ⟨(mem_outN.mp hy).1, fun hyV1 => ?_⟩
      obtain ⟨hyN1, hd1⟩ := mem_filter.mp hyV1
      exact hhitV1 ⟨y, mem_outN.mpr ⟨hyN1, (mem_outN.mp hy).2⟩, hd1⟩
    have hV1_sub_T1 : V1 ⊆ T₁ := (filter_subset _ N₁).trans hN1T1
    have hT1_diff_le3 : (T₁ \ V1).card ≤ 3 := by
      have := card_sdiff_add_card_eq_card hV1_sub_T1; omega
    have htz_le3 : (outN D T₁ z0).card ≤ 3 := (card_le_card hT1_noV1).trans hT1_diff_le3
    have hkz_ge_q : q ≤ (outN D M z0).card := by
      have hc := (reg z0 hz0V).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
      omega
    exact ⟨x₀, hx₀, ∅, empty_subset _, disjoint_empty_left _, disjoint_empty_left _,
      disjoint_empty_left _, by simpa using hkz_ge_q⟩

/-- Helper: `L 2 = setLayer2 D V T₀ 2` vertices always have a parent in `L 1 = T₀`. -/
theorem setLayer2_two_parent {D : CH.Digraph} {V T₀ : Finset ℕ} {z : ℕ}
    (hz : z ∈ setLayer2 D V T₀ 2) : ∃ p ∈ setLayer2 D V T₀ 1, D p z = true := by
  classical
  unfold setLayer2 at hz ⊢
  obtain ⟨hb1, hnot0⟩ := mem_sdiff.mp hz
  unfold setBall2 at hb1 hnot0
  rcases mem_union.mp hb1 with h0 | hnew
  · exact (hnot0 h0).elim
  · obtain ⟨_, p, hp, hpz⟩ := mem_filter.mp hnew
    exact ⟨p, hp, hpz⟩

/-- Helper: `L 2 = bfs D V v 2` vertices always have a parent in `L 1 = bfs D V v 1`. -/
theorem bfs_two_parent {D : CH.Digraph} {V : Finset ℕ} {v z : ℕ} (hv : v ∈ V)
    (hz : z ∈ bfs D V v 2) : ∃ p ∈ bfs D V v 1, D p z = true := by
  obtain ⟨p, hp, hpz⟩ := bfs_parent hv (by omega : 1 ≤ 2) hz
  exact ⟨p, by simpa using hp, hpz⟩

set_option maxHeartbeats 800000 in
/-- **Pillar 3 — Complete 4-Case Run-Start Exhaustion (`runStart_exists_mem_F_union`):**
At EVERY run-start drop-base `L j = M_j ⊔ {z1, z2}` (`1 ≤ j ≤ b - 1`, `L j` and `L (j + 1)` both
drop-bases, `|L i| ∈ {q + 2, q + 3}` for `2 ≤ i ≤ j`, `|L 1| = q + 3 - shift`), at least ONE
vertex `z ∈ {z1, z2}` lies in `F_full D V q ∪ F_weak D V q`! -/
theorem runStart_exists_mem_F_union {D : CH.Digraph} {V M_j N1 : Finset ℕ}
    {L : ℕ → Finset ℕ} {q shift j z1 z2 : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hj1 : 1 ≤ j) (hjb : j ≤ q / 2 - 1)
    (sub : ∀ i, 1 ≤ i → i ≤ j + 2 → L i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ j + 2 → 1 ≤ i₂ → i₂ ≤ j + 2 → i₁ ≠ i₂ → Disjoint (L i₁) (L i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ j + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hL_exact : ∀ i, 2 ≤ i → i ≤ j → q + 2 ≤ (L i).card ∧ (L i).card ≤ q + 3)
    (hLj_eq : L j = M_j ∪ {z1, z2})
    (hfanM : IsMinFanDelta D V q 3 M_j (L (j + 1))) (hMcard : M_j.card = q + 1)
    (hz1_ne : z1 ≠ z2) (hz1M : z1 ∉ M_j) (hz2M : z2 ∉ M_j)
    (hN1sub : N1 ⊆ L (j + 1)) (hfan1 : IsMinFanDelta D V q 3 N1 (L (j + 2)))
    (hL1_cl : ∀ x ∈ L (j + 1), x ∉ N1 → outN D V x ⊆ N1 ∪ L (j + 2))
    (hpar2 : j = 2 → (∃ p1 ∈ L 1, D p1 z1 = true) ∧ (∃ p2 ∈ L 1, D p2 z2 = true)) :
    ∃ z ∈ ({z1, z2} : Finset ℕ), z ∈ F_full D V q ∪ F_weak D V q := by
  classical
  set b := q / 2
  have hb_eq : 2 * b + 1 = q := by dsimp only [b]; omega
  have hb38 : 38 ≤ b := by dsimp only [b]; omega
  set U_j := (Icc 1 (j - 1)).biUnion L
  set L1 := L (j + 1)
  set L2 := L (j + 2)
  have hL1card : L1.card = q + 2 := by have := hfanM.2.2.2.2.2.1; omega
  have hL2card : L2.card = q + 2 := by have := hfan1.2.2.2.2.2.1; omega
  have hN1card_le : N1.card ≤ q + 2 := (card_le_card hN1sub).trans hL1card.le
  have hN1card_ge : q + 1 ≤ N1.card := hfan1.2.2.2.1
  have hL1_sdiff_le : (L1 \ N1).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hN1sub; omega
  have hUV : U_j ⊆ V := biUnion_subset.mpr fun i hi =>
    sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hUcard_le : U_j.card ≤ (b - 2) * (q + 3) := by
    have hdisj_Icc : Set.PairwiseDisjoint (Icc 1 (j - 1) : Set ℕ) L := fun i₁ hi₁ i₂ hi₂ hne =>
      disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
        (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
    rw [show U_j.card = ∑ i ∈ Icc 1 (j - 1), (L i).card from card_biUnion hdisj_Icc]
    calc ∑ i ∈ Icc 1 (j - 1), (L i).card
        ≤ ∑ _i ∈ Icc 1 (j - 1), (q + 3) := sum_le_sum fun i hi => by
            obtain ⟨hi1, hij1⟩ := mem_Icc.mp hi
            by_cases hi_eq1 : i = 1
            · subst hi_eq1; omega
            · exact (hL_exact i (by omega) (by omega)).2
      _ = (j - 1) * (q + 3) := by rw [sum_const, Nat.card_Icc, smul_eq_mul, show j - 1 + 1 - 1 = j - 1 by omega]
      _ ≤ (b - 2) * (q + 3) := Nat.mul_le_mul_right _ (by dsimp only [b]; omega)
  have hU_out : ∀ x ∈ U_j, outN D V x ⊆ U_j ∪ M_j ∪ {z1, z2} := by
    intro x hx y hy
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) x hxi hy)
    by_cases ha_lt : a ≤ j - 1
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, ha_lt⟩, hya⟩))
    · have ha_eq : a = j := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      have hyLj : y ∈ L j := ha_eq ▸ hya
      rw [hLj_eq] at hyLj
      rcases mem_union.mp hyLj with hyM | hyZ
      · exact mem_union_left _ (mem_union_right _ hyM)
      · exact mem_union_right _ hyZ
  have hLj_out : ∀ x ∈ L j, outN D V x ⊆ U_j ∪ M_j ∪ {z1, z2} ∪ L1 := by
    intro x hx y hy
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL j hj1 (by omega) x hx hy)
    by_cases ha_lt : a ≤ j - 1
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, ha_lt⟩, hya⟩)))
    · by_cases ha_j : a = j
      · have hyLj : y ∈ L j := ha_j ▸ hya
        rw [hLj_eq] at hyLj
        rcases mem_union.mp hyLj with hyM | hyZ
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hyM))
        · exact mem_union_left _ (mem_union_right _ hyZ)
      · have ha_j1 : a = j + 1 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (j + 1) from ha_j1 ▸ hya)
  -- By Pillar 2 (`double_backarc_impossible_q3_ge_77`), at least one of `{z1, z2}` hits `M_j ∪ N1`!
  have hex_hit : (outN D (M_j ∪ N1) z1).Nonempty ∨ (outN D (M_j ∪ N1) z2).Nonempty := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h1e, h2e⟩ := hnot
    have hcl_of : ∀ w ∈ L j, outN D (M_j ∪ N1) w = ∅ →
        outN D V w ⊆ U_j ∪ {z1, z2} ∪ (L1 \ N1) := by
      intro w hw hem y hy
      rcases mem_union.mp (hLj_out w hw hy) with hrest | hyL1
      · rcases mem_union.mp hrest with hun | hyZ
        · rcases mem_union.mp hun with hyU | hyM
          · exact mem_union_left _ (mem_union_left _ hyU)
          · have : y ∈ outN D (M_j ∪ N1) w := mem_outN.mpr ⟨mem_union_left _ hyM, (mem_outN.mp hy).2⟩
            rw [hem] at this; exact (notMem_empty y this).elim
        · exact mem_union_left _ (mem_union_right _ hyZ)
      · by_cases hyN1 : y ∈ N1
        · have : y ∈ outN D (M_j ∪ N1) w := mem_outN.mpr ⟨mem_union_right _ hyN1, (mem_outN.mp hy).2⟩
          rw [hem] at this; exact (notMem_empty y this).elim
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hyL1, hyN1⟩)
    exact double_backarc_impossible_q3_ge_77 hq77 hodd free reg hshift hj1 hjb
      (fun i hi1 hij => sub i hi1 (by omega))
      (fun i₁ i₂ hi1 hi2 hj1' hj2' hne => disj i₁ i₂ hi1 (by omega) hj1' (by omega) hne)
      (fun i hi1 hij => stepL i hi1 (by omega))
      hL1_eq hL_exact hLj_eq hMcard hz1_ne hz1M hz2M hL1card hN1sub hN1card_ge hpar2
      (hcl_of z1 (by rw [hLj_eq]; exact mem_union_right _ (mem_insert_self _ _)) h1e)
      (hcl_of z2 (by rw [hLj_eq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) h2e)
  -- Pick `z, z_other` so `z` hits `M_j ∪ N1` AND if `D z z_other = true`, then `z_other` skips `M_j ∪ N1`!
  have hpick : ∃ z z_other : ℕ, ({z1, z2} : Finset ℕ) = {z, z_other} ∧ z ≠ z_other ∧
      (outN D (M_j ∪ N1) z).Nonempty ∧
      (D z z_other = true → outN D (M_j ∪ N1) z_other = ∅) := by
    have hz1V : z1 ∈ V := sub j hj1 (by omega) (by rw [hLj_eq]; exact mem_union_right _ (mem_insert_self _ _))
    have hz2V : z2 ∈ V := sub j hj1 (by omega) (by rw [hLj_eq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
    have hswap : ({z1, z2} : Finset ℕ) = {z2, z1} := by ext x; simp only [mem_insert, mem_singleton]; exact or_comm
    rcases hex_hit with h1 | h2
    · by_cases h12 : D z1 z2 = true
      · by_cases h2hit : (outN D (M_j ∪ N1) z2).Nonempty
        · refine ⟨z2, z1, hswap, hz1_ne.symm, h2hit, fun h21 => ?_⟩
          exact (free z1 2 (by omega) (by omega) (.step hz2V h12 (.step hz1V h21 (.refl z1)))).elim
        · exact ⟨z1, z2, rfl, hz1_ne, h1, fun _ => not_nonempty_iff_eq_empty.mp h2hit⟩
      · exact ⟨z1, z2, rfl, hz1_ne, h1, fun hc => absurd hc h12⟩
    · by_cases h21 : D z2 z1 = true
      · by_cases h1hit : (outN D (M_j ∪ N1) z1).Nonempty
        · refine ⟨z1, z2, rfl, hz1_ne, h1hit, fun h12 => ?_⟩
          exact (free z1 2 (by omega) (by omega) (.step hz2V h12 (.step hz1V h21 (.refl z1)))).elim
        · exact ⟨z2, z1, hswap, hz1_ne.symm, h2, fun _ => not_nonempty_iff_eq_empty.mp h1hit⟩
      · exact ⟨z2, z1, hswap, hz1_ne.symm, h2, fun hc => absurd hc h21⟩
  obtain ⟨z, z_other, hpair_eq, hz_ne, hzhit, hzo_skip⟩ := hpick
  refine ⟨z, by rw [hpair_eq]; exact mem_insert_self _ _, ?_⟩
  have hzLj : z ∈ L j := by rw [hLj_eq, hpair_eq]; exact mem_union_right _ (mem_insert_self _ _)
  have hzoLj : z_other ∈ L j := by
    rw [hLj_eq, hpair_eq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  have hzV : z ∈ V := sub j hj1 (by omega) hzLj
  have hzoV : z_other ∈ V := sub j hj1 (by omega) hzoLj
  have hzNotM : z ∉ M_j := by
    have : z ∈ ({z1, z2} : Finset ℕ) := by rw [hpair_eq]; exact mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hzoNotM : z_other ∉ M_j := by
    have : z_other ∈ ({z1, z2} : Finset ℕ) := by
      rw [hpair_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hdisj_ULj : Disjoint U_j (L j) := disjoint_left.mpr fun x hxU hxLj => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      hj1 (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxLj
  have hdisj_UL1 : Disjoint U_j L1 := disjoint_left.mpr fun x hxU hxL1 => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (j + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxL1
  have hdisj_LjL1 : Disjoint (L j) L1 := disj j (j + 1) hj1 (by omega) (by omega) (by omega) (by omega)
  have hdisj_LjL2 : Disjoint (L j) L2 := disj j (j + 2) hj1 (by omega) (by omega) le_rfl (by omega)
  have hdisj_L1L2 : Disjoint L1 L2 := disj (j + 1) (j + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hMT2 : Disjoint M_j L2 := hdisj_LjL2.mono_left (by rw [hLj_eq]; exact subset_union_left)
  have hzNotL1 : z ∉ L1 := disjoint_left.mp hdisj_LjL1 hzLj
  have hzNotL2 : z ∉ L2 := disjoint_left.mp hdisj_LjL2 hzLj
  have hzoNotL1 : z_other ∉ L1 := disjoint_left.mp hdisj_LjL1 hzoLj
  have hU_out' : ∀ x ∈ U_j, outN D V x ⊆ U_j ∪ M_j ∪ {z, z_other} := by
    intro x hx; rw [← hpair_eq]; exact hU_out x hx
  have hzo_out' : outN D V z_other ⊆ U_j ∪ M_j ∪ {z, z_other} ∪ L1 := by
    rw [← hpair_eq]; exact hLj_out z_other hzoLj
  have hz_out' : outN D V z ⊆ U_j ∪ M_j ∪ {z, z_other} ∪ L1 := by
    rw [← hpair_eq]; exact hLj_out z hzLj
  let V1 := N1.filter (fun v => (outN D N1 v).card = 1)
  obtain ⟨hV1ge, _⟩ : q - 1 ≤ V1.card ∧ (N1 \ V1).card ≤ 3 :=
    minFan3_V1_card_ge_of_card_le_q2 (by omega) free hfan1 hN1card_le
  have hL1_diff_V1 : (L1 \ V1).card ≤ 3 := by
    have hV1_sub : V1 ⊆ L1 := (filter_subset _ N1).trans hN1sub
    have := card_sdiff_add_card_eq_card hV1_sub; omega
  -- Exact partition of `outN D V z`: `a + e + k + t = q + 3`!
  set a := (outN D U_j z).card
  set k := (outN D M_j z).card
  set t := (outN D L1 z).card
  set e := if D z z_other = true then 1 else 0
  have haekt : a + e + k + t = q + 3 := by
    set Eset : Finset ℕ := if D z z_other = true then {z_other} else ∅
    have hEcard : Eset.card = e := by dsimp only [Eset, e]; split_ifs <;> simp
    have hpart : outN D V z = outN D U_j z ∪ Eset ∪ outN D M_j z ∪ outN D L1 z := by
      ext y
      simp only [mem_union, mem_outN]
      constructor
      · intro ⟨hyV, hzy⟩
        rcases mem_union.mp (hz_out' (mem_outN.mpr ⟨hyV, hzy⟩)) with hrest | hyL1
        · rcases mem_union.mp hrest with hun | hyZ
          · rcases mem_union.mp hun with hyU | hyM
            · exact Or.inl (Or.inl (Or.inl ⟨hyU, hzy⟩))
            · exact Or.inl (Or.inr ⟨hyM, hzy⟩)
          · simp only [mem_insert, mem_singleton] at hyZ
            rcases hyZ with rfl | rfl
            · exact (loopfree free (by omega) hzV hzy).elim
            · exact Or.inl (Or.inl (Or.inr (by dsimp only [Eset]; rw [ite_eq_left hzy]; exact mem_singleton_self _)))
        · exact Or.inr ⟨hyL1, hzy⟩
      · rintro (((⟨hyU, hzy⟩ | hyE) | ⟨hyM, hzy⟩) | ⟨hyL1, hzy⟩)
        · exact ⟨hUV hyU, hzy⟩
        · dsimp only [Eset] at hyE; split_ifs at hyE with hzz
          · rw [mem_singleton.mp hyE]; exact ⟨hzoV, hzz⟩
          · exact (notMem_empty y hyE).elim
        · exact ⟨hfanM.1 hyM, hzy⟩
        · exact ⟨hfanM.2.1 hyL1, hzy⟩
    have hd1 : Disjoint (outN D U_j z) Eset := disjoint_right.mpr fun y hyE hyU => by
      dsimp only [Eset] at hyE; split_ifs at hyE
      · rw [mem_singleton.mp hyE] at hyU; exact disjoint_left.mp hdisj_ULj (mem_outN.mp hyU).1 hzoLj
      · exact notMem_empty y hyE
    have hd2 : Disjoint (outN D U_j z ∪ Eset) (outN D M_j z) := disjoint_union_left.mpr
      ⟨(hdisj_ULj.mono_right (by rw [hLj_eq]; exact subset_union_left)).mono outN_subset outN_subset,
       disjoint_left.mpr fun y hyE hyM => by
         dsimp only [Eset] at hyE; split_ifs at hyE
         · rw [mem_singleton.mp hyE] at hyM; exact hzoNotM (mem_outN.mp hyM).1
         · exact notMem_empty y hyE⟩
    have hd3 : Disjoint (outN D U_j z ∪ Eset ∪ outN D M_j z) (outN D L1 z) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨hdisj_UL1.mono outN_subset outN_subset,
         disjoint_left.mpr fun y hyE hyL => by
           dsimp only [Eset] at hyE; split_ifs at hyE
           · rw [mem_singleton.mp hyE] at hyL; exact hzoNotL1 (mem_outN.mp hyL).1
           · exact notMem_empty y hyE⟩,
        hfanM.2.2.1.mono outN_subset outN_subset⟩
    have hreg_z := reg z hzV
    rw [hpart, card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hEcard] at hreg_z
    exact hreg_z
  -- Helper: when `D z z_other = true`, `outN D U_j z_other` has size `≥ q + 2` and embeds in `puncture D V z 2`!
  have he1_Uj : D z z_other = true →
      q + 2 ≤ (outN D U_j z_other).card ∧
      ∀ s, 2 ≤ s → outN D U_j z_other ⊆ puncture D V z s := by
    intro hzz
    have hsk := hzo_skip hzz
    have hsub : outN D V z_other ⊆ outN D U_j z_other ∪ (L1 \ N1) := by
      intro y hy
      have hzy := (mem_outN.mp hy).2
      rcases mem_union.mp (hzo_out' hy) with hrest | hyL1
      · rcases mem_union.mp hrest with hun | hyZ
        · rcases mem_union.mp hun with hyU | hyM
          · exact mem_union_left _ (mem_outN.mpr ⟨hyU, hzy⟩)
          · have : y ∈ outN D (M_j ∪ N1) z_other := mem_outN.mpr ⟨mem_union_left _ hyM, hzy⟩
            rw [hsk] at this; exact (notMem_empty y this).elim
        · simp only [mem_insert, mem_singleton] at hyZ
          rcases hyZ with hy_eq | hy_eq
          · rw [hy_eq] at hzy
            exact (free z 2 (by omega) (by omega) (.step hzoV hzz (.step hzV hzy (.refl z)))).elim
          · rw [hy_eq] at hzy
            exact (loopfree free (by omega) hzoV hzy).elim
      · by_cases hyN1 : y ∈ N1
        · have : y ∈ outN D (M_j ∪ N1) z_other := mem_outN.mpr ⟨mem_union_right _ hyN1, hzy⟩
          rw [hsk] at this; exact (notMem_empty y this).elim
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hyL1, hyN1⟩)
    have hc := (reg z_other hzoV).ge.trans ((card_le_card hsub).trans (card_union_le _ _))
    refine ⟨by omega, fun s hs x hx => ?_⟩
    obtain ⟨hxU, hzox⟩ := mem_outN.mp hx
    have hxne : x ≠ z := fun he => disjoint_left.mp hdisj_ULj (he ▸ hxU) hzLj
    have hball : x ∈ ball D V z s :=
      mem_ball.mpr ⟨hUV hxU, 2, hs, .step hzoV hzz (.step (hUV hxU) hzox (.refl x))⟩
    rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
    exact hball.resolve_left hxne
  -- Helper: `P_U(s) = setBall2 D U_j (outN D U_j z) (s - 1)` embeds in `U_j ∩ puncture D V z s` and grows by `≥ 1` per step!
  have hPU_props : ∀ (ha1 : 1 ≤ a) (s : ℕ), 1 ≤ s → s ≤ b + 1 →
      setBall2 D U_j (outN D U_j z) (s - 1) ⊆ U_j ∧
      setBall2 D U_j (outN D U_j z) (s - 1) ⊆ puncture D V z s ∧
      min (q + 1) (a + s - 1) ≤ (setBall2 D U_j (outN D U_j z) (s - 1)).card ∧
      (∀ w ∈ setBall2 D U_j (outN D U_j z) (s - 1), ∃ l ≤ s, Walk D V z w l) := by
    intro ha1 s hs1 hsb1
    have hT0_sub : outN D U_j z ⊆ U_j := outN_subset
    have hwalk : ∀ m w, w ∈ setBall2 D U_j (outN D U_j z) m → ∃ l ≤ m + 1, 1 ≤ l ∧ Walk D V z w l := by
      intro m w hw
      obtain ⟨t0, ht0, l, hl, wk⟩ := setBall2_walk hT0_sub m w hw
      obtain ⟨ht0U, hzt0⟩ := mem_outN.mp ht0
      exact ⟨l + 1, by omega, by omega, .step (hUV ht0U) hzt0 (wk.mono hUV)⟩
    have hdeg1 : ∀ r < s - 1, ∀ x ∈ setBall2 D U_j (outN D U_j z) r, 1 ≤ (outN D U_j x).card := by
      intro r hr x hx
      have hxU : x ∈ U_j := setBall2_sub hT0_sub r hx
      obtain ⟨l, hl, _, wk⟩ := hwalk r x hx
      have hsplit : outN D V x ⊆ outN D U_j x ∪ (M_j ∪ {z_other}) := by
        intro y hy
        have hxy := (mem_outN.mp hy).2
        rcases mem_union.mp (hU_out' x hxU hy) with hun | hpair
        · rcases mem_union.mp hun with hyU | hyM
          · exact mem_union_left _ (mem_outN.mpr ⟨hyU, hxy⟩)
          · exact mem_union_right _ (mem_union_left _ hyM)
        · simp only [mem_insert, mem_singleton] at hpair
          rcases hpair with hy_eq | hy_eq
          · rw [hy_eq] at hxy
            exact (free z (l + 1) (by omega) (by omega) (wk.snoc hzV hxy)).elim
          · rw [hy_eq]
            exact mem_union_right _ (mem_union_right _ (mem_singleton_self _))
      have hc1 := (reg x (hUV hxU)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
      have hc2 := card_union_le M_j {z_other}
      rw [card_singleton] at hc2
      omega
    have hgrow := setBall2_sinkFree_card_ge (free.mono_set hUV) hT0_sub (card_pos.mp ha1) (s - 1) hdeg1
    refine ⟨setBall2_sub hT0_sub (s - 1), fun w hw => ?_, ?_, fun w hw => ?_⟩
    · obtain ⟨l, hl, _, wk⟩ := hwalk (s - 1) w hw
      have hwU : w ∈ U_j := setBall2_sub hT0_sub (s - 1) hw
      have hwne : w ≠ z := fun he => disjoint_left.mp hdisj_ULj (he ▸ hwU) hzLj
      have hball : w ∈ ball D V z s := mem_ball.mpr ⟨hUV hwU, l, by omega, wk⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
      exact hball.resolve_left hwne
    · have : a + 1 * (s - 1) = a + s - 1 := by omega
      rwa [this] at hgrow
    · obtain ⟨l, hl, _, wk⟩ := hwalk (s - 1) w hw
      exact ⟨l, by omega, wk⟩
  -- Helper: `P_M(s) = setBall2 D M_j (outN D M_j z) (s - 1)` embeds in `M_j ∩ puncture D V z s` and grows by `≥ 1` per step!
  have hPM_props : ∀ (hk1 : 1 ≤ k) (s : ℕ), 1 ≤ s →
      setBall2 D M_j (outN D M_j z) (s - 1) ⊆ M_j ∧
      setBall2 D M_j (outN D M_j z) (s - 1) ⊆ puncture D V z s ∧
      min (q + 1) (k + s - 1) ≤ (setBall2 D M_j (outN D M_j z) (s - 1)).card := by
    intro hk1 s hs1
    have hT0_sub : outN D M_j z ⊆ M_j := outN_subset
    have hgrow := setBall2_sinkFree_card_ge (free.mono_set hfanM.1) hT0_sub (card_pos.mp hk1) (s - 1)
      (fun r _ x hx => minFan3_sinkFree (by omega) hfanM x (setBall2_sub hT0_sub r hx))
    refine ⟨setBall2_sub hT0_sub (s - 1), fun w hw => ?_, by
      have : k + 1 * (s - 1) = k + s - 1 := by omega
      rwa [this] at hgrow⟩
    obtain ⟨t0, ht0, l, hl, wk⟩ := setBall2_walk hT0_sub (s - 1) w hw
    obtain ⟨ht0M, hzt0⟩ := mem_outN.mp ht0
    have hwM : w ∈ M_j := setBall2_sub hT0_sub (s - 1) hw
    have hwne : w ≠ z := fun he => hzNotM (he ▸ hwM)
    have hball : w ∈ ball D V z s :=
      mem_ball.mpr ⟨hfanM.1 hwM, l + 1, by omega, .step (hfanM.1 ht0M) hzt0 (wk.mono hfanM.1)⟩
    rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
    exact hball.resolve_left hwne
  -- Helper: `P_N1(s) = setBall2 D N1 (outN D N1 z) (s - 1)` embeds in `N1 ∩ puncture D V z s` and grows by `≥ 1` per step!
  have hPN1_props : ∀ (hN1ne : (outN D N1 z).Nonempty) (s : ℕ), 1 ≤ s →
      setBall2 D N1 (outN D N1 z) (s - 1) ⊆ N1 ∧
      setBall2 D N1 (outN D N1 z) (s - 1) ⊆ puncture D V z s ∧
      min (q + 1) ((outN D N1 z).card + s - 1) ≤ (setBall2 D N1 (outN D N1 z) (s - 1)).card := by
    intro hN1ne s hs1
    have hT0_sub : outN D N1 z ⊆ N1 := outN_subset
    have hgrow := setBall2_sinkFree_card_ge (free.mono_set hfan1.1) hT0_sub hN1ne (s - 1)
      (fun r _ x hx => minFan3_sinkFree (by omega) hfan1 x (setBall2_sub hT0_sub r hx))
    have hc1 : 1 ≤ (outN D N1 z).card := card_pos.mpr hN1ne
    refine ⟨setBall2_sub hT0_sub (s - 1), fun w hw => ?_, by
      have : (outN D N1 z).card + 1 * (s - 1) = (outN D N1 z).card + s - 1 := by omega
      rwa [this] at hgrow⟩
    obtain ⟨t0, ht0, l, hl, wk⟩ := setBall2_walk hT0_sub (s - 1) w hw
    obtain ⟨ht0N, hzt0⟩ := mem_outN.mp ht0
    have hwN : w ∈ N1 := setBall2_sub hT0_sub (s - 1) hw
    have hwne : w ≠ z := fun he => hzNotL1 (hN1sub (he ▸ hwN))
    have hball : w ∈ ball D V z s :=
      mem_ball.mpr ⟨hfan1.1 hwN, l + 1, by omega, .step (hfan1.1 ht0N) hzt0 (wk.mono hfan1.1)⟩
    rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
    exact hball.resolve_left hwne
  -- ==================== SPLIT INTO CASES 4.1, 4.2, 4.3, 4.4 ====================
  by_cases hk1 : 1 ≤ k
  · by_cases hhitN1 : (outN D N1 z).Nonempty
    · -- Cases 4.1 & 4.2: `z ∈ F_full_extra ⊆ F_full`!
      refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hzV, M_j, L1, N1, L2, hfanM, hMcard,
        hN1sub, hfan1, hMT2, hdisj_L1L2, hzV, hzNotM, hzNotL1, hzNotL2, card_pos.mp hk1, hhitN1, hL1_cl, ?_⟩))
      by_cases hhitV1 : ∃ v₁ ∈ outN D N1 z, (outN D N1 v₁).card = 1
      · exact Or.inl hhitV1
      · right
        obtain ⟨x₀, hx₀⟩ := hhitN1
        let W := outN D (U_j ∪ {z_other}) z
        have hW_sub : W ⊆ outN D V z := fun y hy => by
          obtain ⟨hyUzo, hzy⟩ := mem_outN.mp hy
          rcases mem_union.mp hyUzo with hyU | hyzo
          · exact mem_outN.mpr ⟨hUV hyU, hzy⟩
          · rw [mem_singleton.mp hyzo] at hzy ⊢; exact mem_outN.mpr ⟨hzoV, hzy⟩
        have hW_disjM : Disjoint W M_j := disjoint_left.mpr fun y hyW hyM => by
          rcases mem_union.mp (mem_outN.mp hyW).1 with hyU | hyzo
          · exact disjoint_left.mp hdisj_ULj hyU (by rw [hLj_eq]; exact mem_union_left _ hyM)
          · exact hzoNotM (mem_singleton.mp hyzo ▸ hyM)
        have hW_disjL1 : Disjoint W L1 := disjoint_left.mpr fun y hyW hyL1 => by
          rcases mem_union.mp (mem_outN.mp hyW).1 with hyU | hyzo
          · exact disjoint_left.mp hdisj_UL1 hyU hyL1
          · exact hzoNotL1 (mem_singleton.mp hyzo ▸ hyL1)
        have hW_disjB : Disjoint W (setBall2 D V (outN D L2 x₀) (b - 1)) :=
          disjoint_left.mpr fun w hwW hwB => by
            obtain ⟨hwUzo, hzw⟩ := mem_outN.mp hwW
            have hwV : w ∈ V := by
              rcases mem_union.mp hwUzo with h1 | h2
              · exact hUV h1
              · rw [mem_singleton.mp h2]; exact hzoV
            have hwB2 : w ∈ setBall2 D V L2 (b - 1) := by
              have hmono : ∀ m, setBall2 D V (outN D L2 x₀) m ⊆ setBall2 D V L2 m := by
                intro m; induction m with
                | zero => exact outN_subset
                | succ m ih =>
                  intro y hy; unfold setBall2 at hy ⊢
                  rcases mem_union.mp hy with h1 | h2
                  · exact mem_union_left _ (ih h1)
                  · obtain ⟨hyV, u, hu, huy⟩ := mem_filter.mp h2
                    exact mem_union_right _ (mem_filter.mpr ⟨hyV, u, ih hu, huy⟩)
              exact hmono (b - 1) hwB
            exact setBall2_L2_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
              hL1_cl hU_out' hzo_out' hzV hzoV hwUzo ⟨1, by omega, .step hwV hzw (.refl w)⟩ hwB2
        have hW_card : W.card = a + e := by
          have hdisj_Uzo : Disjoint (outN D U_j z) (outN D {z_other} z) :=
            disjoint_right.mpr fun y hy1 hy2 => by
              have : y = z_other := mem_singleton.mp (mem_outN.mp hy1).1
              subst this; exact disjoint_left.mp hdisj_ULj (mem_outN.mp hy2).1 hzoLj
          have hWeq : W = outN D U_j z ∪ outN D {z_other} z := by
            ext y; simp only [W, mem_union, mem_outN]
            exact ⟨fun ⟨ho, h⟩ => ho.elim (fun h1 => Or.inl ⟨h1, h⟩) (fun h2 => Or.inr ⟨h2, h⟩),
              fun ho => ho.elim (fun ⟨h1, h⟩ => ⟨Or.inl h1, h⟩) (fun ⟨h2, h⟩ => ⟨Or.inr h2, h⟩)⟩
          have hzo_card : (outN D {z_other} z).card = e := by
            dsimp only [e]; split_ifs with hzz
            · have : outN D {z_other} z = {z_other} := by
                ext y; simp only [mem_outN, mem_singleton]
                exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hzz⟩⟩
              rw [this, card_singleton]
            · have : outN D {z_other} z = ∅ := by
                ext y; simp only [mem_outN, mem_singleton, notMem_empty, iff_false, not_and]
                rintro rfl; exact hzz
              rw [this, card_empty]
          rw [hWeq, card_union_of_disjoint hdisj_Uzo, hzo_card]
        have ht_le3 : t ≤ 3 := by
          have hsub : outN D L1 z ⊆ L1 \ V1 := fun y hy =>
            mem_sdiff.mpr ⟨(mem_outN.mp hy).1, fun hyV1 =>
              hhitV1 ⟨y, mem_outN.mpr ⟨(mem_filter.mp hyV1).1, (mem_outN.mp hy).2⟩, (mem_filter.mp hyV1).2⟩⟩
          exact (card_le_card hsub).trans hL1_diff_V1
        exact ⟨x₀, hx₀, W, hW_sub, hW_disjM, hW_disjL1, hW_disjB, by omega⟩
    · -- ==================== CASE 4.3 (`1 ≤ k`, `outN D N1 z = ∅`, `T_seed = L1`) ====================
      apply mem_F_full_or_F_weak_of_weak hzV; right
      have ht_le1 : t ≤ 1 := by
        have hsub : outN D L1 z ⊆ L1 \ N1 := fun y hy =>
          mem_sdiff.mpr ⟨(mem_outN.mp hy).1, fun hyN1 =>
            hhitN1 ⟨y, mem_outN.mpr ⟨hyN1, (mem_outN.mp hy).2⟩⟩⟩
        exact (card_le_card hsub).trans hL1_sdiff_le
      have hM_deg1 : ∀ y ∈ M_j, (outN D M_j y).card = 1 :=
        qfree_card_succ_outdeg_one (by omega) (free.mono_set hfanM.1) hMcard (minFan3_sinkFree (by omega) hfanM)
      obtain ⟨m0, hm0⟩ := card_pos.mp hk1
      obtain ⟨hm0M, hzm0⟩ := mem_outN.mp hm0
      have hm0_L1 : L1 ⊆ outN D V m0 := minFan3_V1_complete_T hfanM reg hm0M (hM_deg1 m0 hm0M)
      -- `setBall2 D V L1 (s - 2) ⊆ puncture D V z s` (for `2 ≤ s ≤ b + 1`):
      have hB1_sub_punc : ∀ s, 2 ≤ s → s ≤ b + 1 → setBall2 D V L1 (s - 2) ⊆ puncture D V z s := by
        intro s hs2 hsb1 x hx
        obtain ⟨t1, ht1, l, hl, wk⟩ := setBall2_walk hfanM.2.1 (s - 2) x hx
        have hm0t1 : D m0 t1 = true := (mem_outN.mp (hm0_L1 ht1)).2
        have hxne : x ≠ z := fun he => by
          subst he
          exact free m0 (l + 1 + 1) (by omega) (by omega)
            (.step (hfanM.2.1 ht1) hm0t1 (wk.snoc (hfanM.1 hm0M) hzm0))
        have hxV : x ∈ V := setBall2_sub hfanM.2.1 (s - 2) hx
        have hball : x ∈ ball D V z s :=
          mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfanM.1 hm0M) hzm0 (.step (hfanM.2.1 ht1) hm0t1 wk)⟩
        rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
        exact hball.resolve_left hxne
      have hM_disj_B1 : ∀ s, 2 ≤ s → s ≤ b + 1 → Disjoint M_j (setBall2 D V L1 (s - 2)) :=
        fun s hs2 hsb1 => by
          have h := (minFan3_ball_disj (s := s - 1) (by omega) free reg hfanM Subset.rfl (by omega)
            (by dsimp only [b] at hsb1; omega)).symm
          rwa [show s - 1 - 1 = s - 2 by omega] at h
      -- Build `Q_s` for any `s ∈ {b, b + 1}` with `|Q_s| ≥ (q + 3) + (s - 4)` and `b ≤ |Q_s ∩ fanN3|`:
      have hbuild_Q : ∀ s, b ≤ s → s ≤ b + 1 →
          ∃ Q ⊆ puncture D V z s, Disjoint Q (setBall2 D V L1 (s - 2)) ∧
            (q + 3) + (s - 4) ≤ Q.card ∧ b ≤ (Q ∩ fanN3 D V q).card := by
        intro s hsb hsb1
        obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM_props hk1 s (by omega)
        set PM := setBall2 D M_j (outN D M_j z) (s - 1)
        have hPM_fan : b ≤ (PM ∩ fanN3 D V q).card := by
          have hsub : PM ⊆ PM ∩ fanN3 D V q := fun x hx =>
            mem_inter.mpr ⟨hx, mem_fanN3 hfanM (hPM_M hx)⟩
          have hc := card_le_card hsub; omega
        by_cases hzz : D z z_other = true
        · -- Subcase `e = 1`: `Q = outN D U_j z_other ∪ {z_other} ∪ PM`!
          obtain ⟨hUzo_c, hUzo_p⟩ := he1_Uj hzz
          set Q := outN D U_j z_other ∪ {z_other} ∪ PM
          have hzo_p : z_other ∈ puncture D V z s := by
            have hball : z_other ∈ ball D V z s :=
              mem_ball.mpr ⟨hzoV, 1, by omega, .step hzoV hzz (.refl z_other)⟩
            rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
            exact hball.resolve_left hz_ne.symm
          have hQ_p : Q ⊆ puncture D V z s :=
            union_subset (union_subset (hUzo_p s (by omega)) (singleton_subset_iff.mpr hzo_p)) hPM_p
          have hQ_disj : Disjoint Q (setBall2 D V L1 (s - 2)) := by
            refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, (hM_disj_B1 s (by omega) hsb1).mono_left hPM_M⟩
            · refine disjoint_left.mpr fun w hw hwB => ?_
              obtain ⟨hwU, hzow⟩ := mem_outN.mp hw
              exact setBall2_L1_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
                hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ hwU) (disjoint_left.mp hdisj_UL1 hwU)
                ⟨2, by omega, .step hzoV hzz (.step (hUV hwU) hzow (.refl w))⟩
                (setBall2_mono D V L1 (by omega) hwB)
            · refine disjoint_singleton_left.mpr fun hwB => ?_
              exact setBall2_L1_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
                hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_right _ (mem_singleton_self _)) hzoNotL1
                ⟨1, by omega, .step hzoV hzz (.refl z_other)⟩
                (setBall2_mono D V L1 (by omega) hwB)
          have hd1 : Disjoint (outN D U_j z_other) {z_other} :=
            disjoint_singleton_right.mpr fun h => disjoint_left.mp hdisj_ULj (mem_outN.mp h).1 hzoLj
          have hd2 : Disjoint (outN D U_j z_other ∪ {z_other}) PM :=
            disjoint_union_left.mpr ⟨(hdisj_ULj.mono_right (by rw [hLj_eq]; exact subset_union_left)).mono outN_subset hPM_M,
              disjoint_singleton_left.mpr fun h => hzoNotM (hPM_M h)⟩
          have hQ_card : Q.card = (outN D U_j z_other).card + 1 + PM.card := by
            dsimp only [Q]; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]
          have hQ_fan : b ≤ (Q ∩ fanN3 D V q).card :=
            hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
          exact ⟨Q, hQ_p, hQ_disj, by omega, hQ_fan⟩
        · -- Subcase `e = 0`: `a + k ≥ q + 2`, so `a ≥ 1` (since `k ≤ M_j.card = q + 1`)!
          have he0 : e = 0 := by dsimp only [e]; rw [ite_eq_right hzz]
          have hk_le : k ≤ q + 1 := (card_le_card outN_subset).trans hMcard.le
          have ha1 : 1 ≤ a := by omega
          obtain ⟨hPU_U, hPU_p, hPU_c, hPU_wk⟩ := hPU_props ha1 s (by omega) hsb1
          set PU := setBall2 D U_j (outN D U_j z) (s - 1)
          have hPU_disj_M : Disjoint PU M_j :=
            (hdisj_ULj.mono_right (by rw [hLj_eq]; exact subset_union_left)).mono_left hPU_U
          have hPU_disj_B1 : Disjoint PU (setBall2 D V L1 (s - 2)) :=
            disjoint_left.mpr fun w hw hwB =>
              setBall2_L1_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
                hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ (hPU_U hw))
                (disjoint_left.mp hdisj_UL1 (hPU_U hw))
                (let ⟨l, hl, wk⟩ := hPU_wk w hw; ⟨l, hl.trans hsb1, wk⟩)
                (setBall2_mono D V L1 (by omega) hwB)
          -- Split on `(a = 1 ∧ k = q + 1)` (Colab's 4-line fix!) vs `(2 ≤ a ∨ k ≤ q)`:
          by_cases hcol : a = 1 ∧ k = q + 1
          · obtain ⟨ha_eq1, hk_eq⟩ := hcol
            by_cases hex_zo : ∃ x ∈ setBall2 D U_j (outN D U_j z) (s - 2), D x z_other = true
            · obtain ⟨x, hxB, hxzo⟩ := hex_zo
              have hwk_x : ∃ l ≤ s - 1, Walk D V z x l := by
                obtain ⟨t0, ht0, l0, hl0, wk0⟩ := setBall2_walk outN_subset (s - 2) x hxB
                obtain ⟨ht0U, hzt0⟩ := mem_outN.mp ht0
                exact ⟨l0 + 1, by omega, .step (hUV ht0U) hzt0 (wk0.mono hUV)⟩
              obtain ⟨l, hl, wk⟩ := hwk_x
              have hzo_p : z_other ∈ puncture D V z s := by
                have hball : z_other ∈ ball D V z s :=
                  mem_ball.mpr ⟨hzoV, l + 1, by omega, wk.snoc hzoV hxzo⟩
                rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
                exact hball.resolve_left hz_ne.symm
              set Q := PU ∪ {z_other} ∪ PM
              have hQ_p : Q ⊆ puncture D V z s :=
                union_subset (union_subset hPU_p (singleton_subset_iff.mpr hzo_p)) hPM_p
              have hQ_disj : Disjoint Q (setBall2 D V L1 (s - 2)) :=
                disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hPU_disj_B1,
                  disjoint_singleton_left.mpr fun hwB =>
                    setBall2_L1_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
                      hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_right _ (mem_singleton_self _)) hzoNotL1
                      ⟨l + 1, by omega, wk.snoc hzoV hxzo⟩ (setBall2_mono D V L1 (by omega) hwB)⟩,
                  (hM_disj_B1 s (by omega) hsb1).mono_left hPM_M⟩
              have hd1 : Disjoint PU {z_other} :=
                disjoint_singleton_right.mpr fun h => disjoint_left.mp hdisj_ULj (hPU_U h) hzoLj
              have hd2 : Disjoint (PU ∪ {z_other}) PM :=
                disjoint_union_left.mpr ⟨hPU_disj_M.mono_right hPM_M,
                  disjoint_singleton_left.mpr fun h => hzoNotM (hPM_M h)⟩
              have hQ_card : Q.card = PU.card + 1 + PM.card := by
                dsimp only [Q]; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]
              have hQ_fan : b ≤ (Q ∩ fanN3 D V q).card :=
                hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
              exact ⟨Q, hQ_p, hQ_disj, by omega, hQ_fan⟩
            · -- No `x ∈ setBall2 D U_j (outN D U_j z) (s - 2)` hits `z_other`, so `d^+_{U_j} ≥ 2`!
              have hdeg2 : ∀ r < s - 1, ∀ x ∈ setBall2 D U_j (outN D U_j z) r, 2 ≤ (outN D U_j x).card := by
                intro r hr x hx
                have hxU : x ∈ U_j := setBall2_sub outN_subset r hx
                have hx_no_zo : D x z_other ≠ true := fun h =>
                  hex_zo ⟨x, setBall2_mono D U_j (outN D U_j z) (by omega) hx, h⟩
                obtain ⟨t0, ht0, l0, hl0, wk0⟩ := setBall2_walk outN_subset r x hx
                obtain ⟨ht0U, hzt0⟩ := mem_outN.mp ht0
                have hsplit : outN D V x ⊆ outN D U_j x ∪ M_j := by
                  intro y hy
                  have hxy := (mem_outN.mp hy).2
                  rcases mem_union.mp (hU_out' x hxU hy) with hun | hpair
                  · rcases mem_union.mp hun with hyU | hyM
                    · exact mem_union_left _ (mem_outN.mpr ⟨hyU, hxy⟩)
                    · exact mem_union_right _ hyM
                  · simp only [mem_insert, mem_singleton] at hpair
                    rcases hpair with hy_eq | hy_eq
                    · rw [hy_eq] at hxy
                      exact (free z (l0 + 2) (by omega) (by omega)
                        ((Walk.step (hUV ht0U) hzt0 (wk0.mono hUV)).snoc hzV hxy)).elim
                    · rw [hy_eq] at hxy
                      exact (hx_no_zo hxy).elim
                have hc := (reg x (hUV hxU)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
                omega
              have hPU2 := setBall2_sinkFree_card_ge (free.mono_set hUV) outN_subset (card_pos.mp ha1) (s - 1) hdeg2
              rw [show (outN D U_j z).card = a from rfl] at hPU2
              set Q := PU ∪ PM
              have hQ_card : Q.card = PU.card + PM.card :=
                card_union_of_disjoint (hPU_disj_M.mono_right hPM_M)
              have hQ_fan : b ≤ (Q ∩ fanN3 D V q).card :=
                hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
              exact ⟨Q, union_subset hPU_p hPM_p,
                disjoint_union_left.mpr ⟨hPU_disj_B1, (hM_disj_B1 s (by omega) hsb1).mono_left hPM_M⟩,
                by omega, hQ_fan⟩
          · -- All remaining `e = 0` subcases (`2 ≤ a ∨ k ≤ q`): `Q = PU ∪ PM`!
            set Q := PU ∪ PM
            have hQ_card : Q.card = PU.card + PM.card :=
              card_union_of_disjoint (hPU_disj_M.mono_right hPM_M)
            have hQ_fan : b ≤ (Q ∩ fanN3 D V q).card :=
              hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
            exact ⟨Q, union_subset hPU_p hPM_p,
              disjoint_union_left.mpr ⟨hPU_disj_B1, (hM_disj_B1 s (by omega) hsb1).mono_left hPM_M⟩,
              by omega, hQ_fan⟩
      obtain ⟨Q_b, hQb_p, hQb_d, hQb_c, hQb_f⟩ := hbuild_Q b le_rfl (by omega)
      obtain ⟨Q_b1, hQb1_p, hQb1_d, hQb1_c, hQb1_f⟩ := hbuild_Q (b + 1) (by omega) le_rfl
      rw [show b + 1 - 2 = b - 1 by omega] at hQb1_d
      exact ⟨L1, Q_b, Q_b1, hfanM.2.1, by omega, by omega, hQb_p, hQb1_p,
        hB1_sub_punc b (by omega) (by omega),
        by have h := hB1_sub_punc (b + 1) (by omega) le_rfl; rwa [show b + 1 - 2 = b - 1 by omega] at h,
        hQb_d, hQb1_d, by rw [hL1card]; dsimp only [b] at hQb_c ⊢; omega,
        by rw [hL1card]; dsimp only [b] at hQb1_c ⊢; omega, hQb_f⟩
  · -- ==================== CASE 4.4 (`k = 0`, `(outN D N1 z).Nonempty`) ====================
    apply mem_F_full_or_F_weak_of_weak hzV; right
    have hk0 : k = 0 := by omega
    have hhitN1 : (outN D N1 z).Nonempty := by
      obtain ⟨y, hy⟩ := hzhit
      obtain ⟨hyMN, hzy⟩ := mem_outN.mp hy
      rcases mem_union.mp hyMN with hyM | hyN1
      · have : 0 < k := card_pos.mpr ⟨y, mem_outN.mpr ⟨hyM, hzy⟩⟩; omega
      · exact ⟨y, mem_outN.mpr ⟨hyN1, hzy⟩⟩
    -- Pick `x₀ ∈ outN D N1 z` (preferring `V1` whenever available so `T_seed = L2` has `shift = 1`!):
    have hpick_x0 : ∃ x₀ ∈ outN D N1 z,
        ((outN D N1 x₀).card = 1 ∧ outN D L2 x₀ = L2) ∨
        (t ≤ 3 ∧ q ≤ (outN D L2 x₀).card) := by
      by_cases hv1 : ∃ v₁ ∈ outN D N1 z, (outN D N1 v₁).card = 1
      · obtain ⟨v₁, hv₁, hd1⟩ := hv1
        have hcomp := minFan3_V1_complete_T hfan1 reg (mem_outN.mp hv₁).1 hd1
        have heq : outN D L2 v₁ = L2 := eq_of_subset_of_card_le outN_subset
          (card_le_card fun y hy => mem_outN.mpr ⟨hy, (mem_outN.mp (hcomp hy)).2⟩)
        exact ⟨v₁, hv₁, Or.inl ⟨hd1, heq⟩⟩
      · obtain ⟨x₀, hx₀⟩ := hhitN1
        have hsub : outN D L1 z ⊆ L1 \ V1 := fun y hy =>
          mem_sdiff.mpr ⟨(mem_outN.mp hy).1, fun hyV1 =>
            hv1 ⟨y, mem_outN.mpr ⟨(mem_filter.mp hyV1).1, (mem_outN.mp hy).2⟩, (mem_filter.mp hyV1).2⟩⟩
        have ht_le3 : t ≤ 3 := (card_le_card hsub).trans hL1_diff_V1
        have hdeg_x0 : (outN D N1 x₀).card ≤ 3 :=
          minFan3_outdeg_le_three (by omega) free hfan1 (mem_outN.mp hx₀).1
        have hsplit : outN D V x₀ ⊆ outN D N1 x₀ ∪ outN D L2 x₀ := fun y hy => by
          rcases mem_union.mp (hfan1.2.2.2.2.2.2.2 x₀ (mem_outN.mp hx₀).1 hy) with hyN | hyL
          · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨hyL, (mem_outN.mp hy).2⟩)
        have hc := (reg x₀ (hfan1.1 (mem_outN.mp hx₀).1)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
        exact ⟨x₀, hx₀, Or.inr ⟨ht_le3, by omega⟩⟩
    obtain ⟨x₀, hx₀, hx0_spec⟩ := hpick_x0
    obtain ⟨hx0N1, hzx0⟩ := mem_outN.mp hx₀
    set T_seed := outN D L2 x₀
    have hTseed_sub : T_seed ⊆ L2 := outN_subset
    have hTseed_V : T_seed ⊆ V := hTseed_sub.trans hfan1.2.1
    have hTseed_bounds : q ≤ T_seed.card ∧ T_seed.card ≤ q + 2 := by
      have hle : T_seed.card ≤ q + 2 := (card_le_card hTseed_sub).trans hL2card.le
      rcases hx0_spec with ⟨_, heq⟩ | ⟨_, hge⟩
      · rw [show T_seed = L2 from heq, hL2card]; omega
      · exact ⟨hge, hle⟩
    have hB_sub_L2 : ∀ m, setBall2 D V T_seed m ⊆ setBall2 D V L2 m := by
      intro m; induction m with
      | zero => exact hTseed_sub
      | succ m ih =>
        intro y hy; unfold setBall2 at hy ⊢
        rcases mem_union.mp hy with h1 | h2
        · exact mem_union_left _ (ih h1)
        · obtain ⟨hyV, u, hu, huy⟩ := mem_filter.mp h2
          exact mem_union_right _ (mem_filter.mpr ⟨hyV, u, ih hu, huy⟩)
    have hB_sub_punc : ∀ s, 2 ≤ s → s ≤ b + 1 → setBall2 D V T_seed (s - 2) ⊆ puncture D V z s := by
      intro s hs2 hsb1 x hx
      obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hTseed_V (s - 2) x hx
      obtain ⟨ht2L2, hx0t2⟩ := mem_outN.mp ht2
      have hxne : x ≠ z := fun he => by
        subst he
        exact free x₀ (l + 1 + 1) (by omega) (by omega)
          (.step (hfan1.2.1 ht2L2) hx0t2 (wk.snoc (hfan1.1 hx0N1) hzx0))
      have hxV : x ∈ V := setBall2_sub hTseed_V (s - 2) hx
      have hball : x ∈ ball D V z s :=
        mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfan1.1 hx0N1) hzx0 (.step (hfan1.2.1 ht2L2) hx0t2 wk)⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
      exact hball.resolve_left hxne
    have hN1_disj_B : ∀ s, 2 ≤ s → s ≤ b + 1 → Disjoint N1 (setBall2 D V T_seed (s - 2)) :=
      fun s hs2 hsb1 => by
        have h := (minFan3_ball_disj (s := s - 1) (by omega) free reg hfan1 hTseed_sub (by omega)
          (by dsimp only [b] at hsb1; omega)).symm
        rwa [show s - 1 - 1 = s - 2 by omega] at h
    have hbuild_Q4 : ∀ s, b ≤ s → s ≤ b + 1 →
        ∃ Q ⊆ puncture D V z s, Disjoint Q (setBall2 D V T_seed (s - 2)) ∧
          (q + 3) + (s - 4) + (q + 3 - T_seed.card) ≤ Q.card + 1 ∧
          b ≤ (Q ∩ fanN3 D V q).card := by
      intro s hsb hsb1
      obtain ⟨hPN_N, hPN_p, hPN_c⟩ := hPN1_props hhitN1 s (by omega)
      set PN := setBall2 D N1 (outN D N1 z) (s - 1)
      have hPN_fan : b ≤ (PN ∩ fanN3 D V q).card := by
        have hsub : PN ⊆ PN ∩ fanN3 D V q := fun x hx =>
          mem_inter.mpr ⟨hx, mem_fanN3 hfan1 (hPN_N hx)⟩
        have hc := card_le_card hsub
        have hN1_pos : 1 ≤ (outN D N1 z).card := card_pos.mpr hhitN1
        omega
      by_cases hzz : D z z_other = true
      · obtain ⟨hUzo_c, hUzo_p⟩ := he1_Uj hzz
        set Q := outN D U_j z_other ∪ {z_other} ∪ PN
        have hzo_p : z_other ∈ puncture D V z s := by
          have hball : z_other ∈ ball D V z s :=
            mem_ball.mpr ⟨hzoV, 1, by omega, .step hzoV hzz (.refl z_other)⟩
          rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
          exact hball.resolve_left hz_ne.symm
        have hQ_p : Q ⊆ puncture D V z s :=
          union_subset (union_subset (hUzo_p s (by omega)) (singleton_subset_iff.mpr hzo_p)) hPN_p
        have hQ_disj : Disjoint Q (setBall2 D V T_seed (s - 2)) := by
          refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, (hN1_disj_B s (by omega) hsb1).mono_left hPN_N⟩
          · refine disjoint_left.mpr fun w hw hwB => ?_
            obtain ⟨hwU, hzow⟩ := mem_outN.mp hw
            exact setBall2_L2_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
              hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ hwU)
              ⟨2, by omega, .step hzoV hzz (.step (hUV hwU) hzow (.refl w))⟩
              (setBall2_mono D V L2 (by omega) (hB_sub_L2 (s - 2) hwB))
          · refine disjoint_singleton_left.mpr fun hwB => ?_
            exact setBall2_L2_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
              hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_right _ (mem_singleton_self _))
              ⟨1, by omega, .step hzoV hzz (.refl z_other)⟩
              (setBall2_mono D V L2 (by omega) (hB_sub_L2 (s - 2) hwB))
        have hd1 : Disjoint (outN D U_j z_other) {z_other} :=
          disjoint_singleton_right.mpr fun h => disjoint_left.mp hdisj_ULj (mem_outN.mp h).1 hzoLj
        have hd2 : Disjoint (outN D U_j z_other ∪ {z_other}) PN :=
          disjoint_union_left.mpr ⟨(hdisj_UL1.mono_right hN1sub).mono outN_subset hPN_N,
            disjoint_singleton_left.mpr fun h => hzoNotL1 (hN1sub (hPN_N h))⟩
        have hQ_card : Q.card = (outN D U_j z_other).card + 1 + PN.card := by
          dsimp only [Q]; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]
        have hQ_fan : b ≤ (Q ∩ fanN3 D V q).card :=
          hPN_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
        have hN1_pos : 1 ≤ (outN D N1 z).card := card_pos.mpr hhitN1
        exact ⟨Q, hQ_p, hQ_disj, by omega, hQ_fan⟩
      · have he0 : e = 0 := by dsimp only [e]; rw [ite_eq_right hzz]
        have ht_le : t ≤ q + 2 := (card_le_card outN_subset).trans hL1card.le
        have ha1 : 1 ≤ a := by omega
        obtain ⟨hPU_U, hPU_p, hPU_c, hPU_wk⟩ := hPU_props ha1 s (by omega) hsb1
        set PU := setBall2 D U_j (outN D U_j z) (s - 1)
        have hPU_disj_N1 : Disjoint PU N1 := (hdisj_UL1.mono_right hN1sub).mono_left hPU_U
        have hPU_disj_B : Disjoint PU (setBall2 D V T_seed (s - 2)) :=
          disjoint_left.mpr fun w hw hwB =>
            setBall2_L2_disj_PU hq77 hodd free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
              hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ (hPU_U hw))
              (let ⟨l, hl, wk⟩ := hPU_wk w hw; ⟨l, hl.trans hsb1, wk⟩)
              (setBall2_mono D V L2 (by omega) (hB_sub_L2 (s - 2) hwB))
        set Q := PU ∪ PN
        have hQ_card : Q.card = PU.card + PN.card :=
          card_union_of_disjoint (hPU_disj_N1.mono_right hPN_N)
        have hQ_fan : b ≤ (Q ∩ fanN3 D V q).card :=
          hPN_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))
        have hN1_ge_t1 : t - 1 ≤ (outN D N1 z).card := by
          have hsub : outN D L1 z ⊆ outN D N1 z ∪ (L1 \ N1) := fun y hy => by
            by_cases hyN : y ∈ N1
            · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_outN.mp hy).1, hyN⟩)
          have := (card_le_card hsub).trans (card_union_le _ _); omega
        have hN1_pos : 1 ≤ (outN D N1 z).card := card_pos.mpr hhitN1
        have hQ_ge : (q + 3) + (s - 4) + (q + 3 - T_seed.card) ≤ Q.card + 1 := by
          rcases hx0_spec with ⟨_, heq⟩ | ⟨ht3, _⟩
          · rw [show T_seed = L2 from heq, hL2card]; omega
          · omega
        exact ⟨Q, union_subset hPU_p hPN_p,
          disjoint_union_left.mpr ⟨hPU_disj_B, (hN1_disj_B s (by omega) hsb1).mono_left hPN_N⟩,
          hQ_ge, hQ_fan⟩
    obtain ⟨Q_b, hQb_p, hQb_d, hQb_c, hQb_f⟩ := hbuild_Q4 b le_rfl (by omega)
    obtain ⟨Q_b1, hQb1_p, hQb1_d, hQb1_c, hQb1_f⟩ := hbuild_Q4 (b + 1) (by omega) le_rfl
    rw [show b + 1 - 2 = b - 1 by omega] at hQb1_d
    rw [show b + 1 - 4 = b - 3 by omega] at hQb1_c
    exact ⟨T_seed, Q_b, Q_b1, hTseed_V, hTseed_bounds.1, hTseed_bounds.2, hQb_p, hQb1_p,
      hB_sub_punc b (by omega) (by omega),
      by have h := hB_sub_punc (b + 1) (by omega) le_rfl; rwa [show b + 1 - 2 = b - 1 by omega] at h,
      hQb_d, hQb1_d, hQb_c, hQb1_c, hQb_f⟩

/-! ### 6. Run-Counting Combinatorics, Master Layer Dichotomy, & Exported Vertex Profiles -/

/-- Pure finite-set run-counting lemma on `F ⊆ Icc 1 n`:
letting `Starts := F.filter (fun i => i = 1 ∨ i - 1 ∉ F)`, `Ends := F.filter (fun i => i = n ∨ i + 1 ∉ F)`,
and `LongStarts := Starts.filter (fun i => i < n ∧ i + 1 ∈ F)`, proves:
1. `Ends.card = Starts.card`,
2. `(F.card = 0 → Starts.card = 0) ∧ (1 ≤ F.card → 1 ≤ Starts.card ∧ Starts.card ≤ F.card ∧ Starts.card + F.card ≤ n + 1)`,
3. `LongStarts.card ≤ min Starts.card (F.card - Starts.card)`. -/
theorem run_counting_Icc {n : ℕ} {F : Finset ℕ} (hF : F ⊆ Icc 1 n) :
    let Starts := F.filter (fun i => i = 1 ∨ i - 1 ∉ F)
    let Ends := F.filter (fun i => i = n ∨ i + 1 ∉ F)
    let LongStarts := Starts.filter (fun i => i < n ∧ i + 1 ∈ F)
    Ends.card = Starts.card ∧
    (F.card = 0 → Starts.card = 0) ∧
    (1 ≤ F.card → 1 ≤ Starts.card ∧ Starts.card ≤ F.card ∧ Starts.card + F.card ≤ n + 1) ∧
    LongStarts.card ≤ min Starts.card (F.card - Starts.card) := by
  classical
  intro Starts Ends LongStarts
  have hS_sub : Starts ⊆ F := filter_subset _ F
  have hE_sub : Ends ⊆ F := filter_subset _ F
  have hLS_sub : LongStarts ⊆ Starts := filter_subset _ Starts
  -- 1. `Ends.card = Starts.card` by counting consecutive pairs `Pairs := F.filter (fun i => i + 1 ∈ F)`!
  let Pairs := F.filter (fun i => i + 1 ∈ F)
  have hEnds_eq : Ends = F \ Pairs := by
    ext i; simp only [Ends, Pairs, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hiF, rfl | hnot⟩
      · refine ⟨hiF, fun h => ?_⟩
        have := (mem_Icc.mp (hF h.2)).2; omega
      · exact ⟨hiF, fun h => hnot h.2⟩
    · rintro ⟨hiF, hnot⟩
      refine ⟨hiF, ?_⟩
      by_cases hn : i = n
      · exact Or.inl hn
      · exact Or.inr fun h => hnot ⟨hiF, h⟩
  have hNotStart_eq : F \ Starts = Pairs.image (fun i => i + 1) := by
    ext j; simp only [Starts, Pairs, mem_sdiff, mem_filter, mem_image]
    constructor
    · rintro ⟨hjF, hnot⟩
      have hj1 : 1 ≤ j := (mem_Icc.mp (hF hjF)).1
      have hjne1 : j ≠ 1 := fun h => hnot ⟨hjF, Or.inl h⟩
      have hjm1 : j - 1 ∈ F := by
        by_contra h; exact hnot ⟨hjF, Or.inr h⟩
      refine ⟨j - 1, ⟨hjm1, ?_⟩, by omega⟩
      rwa [show j - 1 + 1 = j by omega]
    · rintro ⟨i, ⟨hiF, hi1F⟩, rfl⟩
      refine ⟨hi1F, fun h => ?_⟩
      rcases h.2 with h1 | hnot
      · have := (mem_Icc.mp (hF hiF)).1; omega
      · exact hnot (by simpa using hiF)
  have hPairs_card : (F \ Starts).card = Pairs.card := by
    rw [hNotStart_eq, card_image_of_injective _ (fun _ _ h => by omega)]
  have hEnds_card : Ends.card = Starts.card := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun i => i + 1 ∈ F) F)
    have h2 := card_sdiff_add_card_eq_card hS_sub
    rw [← hEnds_eq] at h1
    rw [hPairs_card] at h2
    dsimp only [Pairs] at h2
    omega
  -- 2. Bounds on `Starts.card`:
  have h0 : F.card = 0 → Starts.card = 0 := fun h => by
    have := card_le_card hS_sub; omega
  have hpos : 1 ≤ F.card → 1 ≤ Starts.card ∧ Starts.card ≤ F.card ∧ Starts.card + F.card ≤ n + 1 := by
    intro hFpos
    have hFne : F.Nonempty := card_pos.mp hFpos
    let i0 := F.min' hFne
    have hi0F : i0 ∈ F := min'_mem F hFne
    have hi0S : i0 ∈ Starts := by
      refine mem_filter.mpr ⟨hi0F, ?_⟩
      by_cases h1 : i0 = 1
      · exact Or.inl h1
      · right; intro hm
        have hle := min'_le F (i0 - 1) hm
        have := (mem_Icc.mp (hF hi0F)).1; omega
    have hSpos : 1 ≤ Starts.card := card_pos.mpr ⟨i0, hi0S⟩
    have hSleF : Starts.card ≤ F.card := card_le_card hS_sub
    -- Every `i ∈ Starts.erase 1` maps injectively via `i ↦ i - 1` into `(Icc 1 n) \ F`!
    have hgap_sub : (Starts.erase 1).image (fun i => i - 1) ⊆ Icc 1 n \ F := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hine1 : i ≠ 1 := (mem_erase.mp hi).1
      obtain ⟨hiF, hcond⟩ := mem_filter.mp (mem_of_mem_erase hi)
      have hiI := mem_Icc.mp (hF hiF)
      have hnotF : i - 1 ∉ F := hcond.resolve_left hine1
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hnotF⟩
    have hgap_inj : Set.InjOn (fun i : ℕ => i - 1) (Starts.erase 1 : Set ℕ) := fun a ha b hb he => by
      have ha1 := (mem_Icc.mp (hF (hS_sub (mem_of_mem_erase ha)))).1
      have hb1 := (mem_Icc.mp (hF (hS_sub (mem_of_mem_erase hb)))).1
      dsimp only at he; omega
    have hgap_card := card_le_card hgap_sub
    rw [card_image_of_injOn hgap_inj] at hgap_card
    have hIcc_sdiff : (Icc 1 n \ F).card + F.card = n := by
      have := card_sdiff_add_card_eq_card hF; rw [Nat.card_Icc] at this; omega
    have herase_ge : Starts.card - 1 ≤ (Starts.erase 1).card := by
      by_cases h1 : 1 ∈ Starts
      · rw [card_erase_of_mem h1]
      · rw [erase_eq_of_notMem h1]; omega
    exact ⟨hSpos, hSleF, by omega⟩
  -- 3. `LongStarts.card ≤ min Starts.card (F.card - Starts.card)`:
  have hLS_le_S : LongStarts.card ≤ Starts.card := card_le_card hLS_sub
  have hLS_inj_sub : LongStarts.image (fun i => i + 1) ⊆ F \ Starts := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨hiS, _, hi1F⟩ := mem_filter.mp hi
    have hiF : i ∈ F := hS_sub hiS
    refine mem_sdiff.mpr ⟨hi1F, fun hS => ?_⟩
    rcases (mem_filter.mp hS).2 with h1 | hnot
    · have := (mem_Icc.mp (hF hiF)).1; omega
    · exact hnot (by simpa using hiF)
  have hLS_le_diff : LongStarts.card ≤ F.card - Starts.card := by
    have hc := card_le_card hLS_inj_sub
    rw [card_image_of_injective _ (fun _ _ h => by omega)] at hc
    have h2 := card_sdiff_add_card_eq_card hS_sub
    omega
  exact ⟨hEnds_card, h0, hpos, le_min hLS_le_S hLS_le_diff⟩

/-- Pure-`ℕ` local ball-and-fan profile for a vertex `v ∈ V` with offsets `(db, db1, own, miss)`
against `(F_full, F_weak)` at odd `q = 2 * b + 1` (`r = q + 3`).
Exports the exact 3-way trichotomy consumed by `TiltedBallWalkQ3Odd.lean`:
1. **Bypass A (`ExcessBOnly`):** `+1` in `|P(v, b)|` + naive `(q + 1) * c2 - miss` in `F_full`;
2. **Bypass B (`WideFan4`):** `+(q - 3)` extra `F_full ∪ F_weak` vertices on top of naive `(q + 1) * c2 - miss`;
3. **Strict `E = 0`:** exact run-stratified `(c1, c2, m)` with `m2 = min m (c2 - m)`. -/
def HasQ3Profile (D : CH.Digraph) (V Ff Fw : Finset ℕ) (q db db1 own miss : ℕ) (v : ℕ) : Prop :=
  let b := q / 2
  let r := q + 3
  (∃ c1 c2 : ℕ, c1 ≤ b - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
    own + (q + 1) * c2 - miss ≤ (puncture D V v b ∩ Ff).card ∧
    r * b + db + 1 - c1 ≤ (puncture D V v b).card ∧
    r * (b + 1) + db1 - c2 ≤ (puncture D V v (b + 1)).card) ∨
  (∃ c1 c2 : ℕ, c1 ≤ b - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
    own + (q + 1) * c2 - miss ≤ (puncture D V v b ∩ Ff).card ∧
    own + (q + 1) * c2 + (q - 3) - miss ≤ (puncture D V v b ∩ (Ff ∪ Fw)).card ∧
    r * b + db - c1 ≤ (puncture D V v b).card ∧
    r * (b + 1) + db1 - c2 ≤ (puncture D V v (b + 1)).card) ∨
  (∃ c1 c2 m : ℕ, c1 ≤ b - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧
    (c2 = 0 → m = 0) ∧ (1 ≤ c2 → 1 ≤ m ∧ m ≤ c2 ∧ m + c2 ≤ b + 1) ∧
    own + (q + 2) * c2 - m - min m (c2 - m) - miss ≤ (puncture D V v b ∩ Ff).card ∧
    own + (q + 2) * c2 - m - miss ≤ (puncture D V v b ∩ (Ff ∪ Fw)).card ∧
    r * b + db - c1 ≤ (puncture D V v b).card ∧
    r * (b + 1) + db1 - c2 ≤ (puncture D V v (b + 1)).card)

set_option maxHeartbeats 800000 in
open Classical in
/-- **Master Layer-System Fan-Count Dichotomy (`layer_system_fan_profile_q3`):**
For ANY `Δ = 3` layer system `L` of depth `1 ≤ b_lim ≤ q / 2` (`77 ≤ q` odd, `shift ≤ 3`,
`|L 1| = q + 3 - shift`), proves the exact 3-way trichotomy on `S_lim := (Icc 1 b_lim).biUnion L`
with `c1 := fc b_lim`, `c2 := fc (b_lim + 1)`, and `pen1 := if shift = 2 ∧ 1 ∈ F ∧ 2 ∈ F then 1 else 0`! -/
theorem layer_system_fan_profile_q3 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift b_lim : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hb1 : 2 ≤ b_lim) (hblim : b_lim ≤ q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 + 1 → 1 ≤ j → j ≤ q / 2 + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hpar2 : ∀ z ∈ L 2, ∃ p ∈ L 1, D p z = true) :
    let S_lim := (Icc 1 b_lim).biUnion L
    let c1 := layerFanDeltaCount D V q 3 L b_lim
    let c2 := layerFanDeltaCount D V q 3 L (b_lim + 1)
    let F := (Icc 1 b_lim).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))
    let pen1 := if shift = 2 ∧ 1 ∈ F ∧ 2 ∈ F then 1 else 0
    (∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
      (q + 3) * s - shift - layerFanDeltaCount D V q 3 L s ≤ ((Icc 1 s).biUnion L).card) ∧
    (c1 ≤ b_lim - 1 ∧ c1 ≤ c2 ∧ c2 ≤ c1 + 1 ∧ F.card = c2) ∧
    (((q + 3) * b_lim - shift - c1 + 1 ≤ S_lim.card ∧
        (q + 1) * c2 ≤ (S_lim ∩ F_full D V q).card) ∨
     ((q + 1) * c2 ≤ (S_lim ∩ F_full D V q).card ∧
        (q + 1) * c2 + (q - 3) ≤ (S_lim ∩ (F_full D V q ∪ F_weak D V q)).card) ∨
     (∃ m : ℕ, (c2 = 0 → m = 0) ∧ (1 ≤ c2 → 1 ≤ m ∧ m ≤ c2 ∧ m + c2 ≤ b_lim + 1) ∧
        (q + 2) * c2 - m - min m (c2 - m) - pen1 ≤ (S_lim ∩ F_full D V q).card ∧
        (q + 2) * c2 - m - pen1 ≤ (S_lim ∩ (F_full D V q ∪ F_weak D V q)).card ∧
        (1 ∈ F → HasMinFanDelta D V q 3 (L 1) (L 2) ∧
          (shift = 1 → ∀ N₂ ⊆ L 1, IsMinFanDelta D V q 3 N₂ (L 2) → ∀ x ∈ L 1, x ∉ N₂ → outN D V x ⊆ N₂ ∪ L 2)) ∧
        (m = (F.filter (fun i => i = 1 ∨ i - 1 ∉ F)).card))) := by
  classical
  intro S_lim c1 c2 F pen1
  have hcl1 : ∀ z ∈ L 1, outN D V z ⊆ L 1 ∪ L 2 := by
    intro z hz y hy
    have h := stepL 1 le_rfl (by omega) z hz hy
    rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
  have hL12 := seedLayer_hL12_q3 (by omega) free reg hshift (sub 1 le_rfl (by omega))
    (sub 2 (by omega) (by omega)) (disj 1 2 le_rfl (by omega) (by omega) (by omega) (by decide))
    hcl1 hL1_eq
  have hfloor := rootStratQ3_floor_ge_77 (L := L) (shift := shift) hq77 free reg hshift
    sub disj stepL (by omega) hL12
  have hc1_le : c1 ≤ b_lim - 1 := layerFanDeltaCount_le_pred D V q 3 L b_lim
  have hc1_c2 : c1 ≤ c2 := layerFanDeltaCount_mono D V q 3 L (Nat.le_succ b_lim)
  have hc2_le : c2 ≤ c1 + 1 := layerFanDeltaCount_succ_le D V q 3 L b_lim
  have hF_card : F.card = c2 := by
    dsimp only [F, c2]; unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
  -- Naive `(q + 1) * c2` `fanN3 ⊆ F_full` lower bound (used in ALL branches!):
  have hdisj_F : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ F_full D V q) := fun i hi j hj hne =>
    (disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
      (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
      inter_subset_left inter_subset_left
  have hnaive_Ff : (q + 1) * c2 ≤ (S_lim ∩ F_full D V q).card := by
    have hsub : F.biUnion (fun i => L i ∩ F_full D V q) ⊆ S_lim ∩ F_full D V q := by
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hxiL, hxf⟩ := mem_inter.mp hxi
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, hxiL⟩, hxf⟩
    have hcard_ge : (q + 1) * F.card ≤ (F.biUnion (fun i => L i ∩ F_full D V q)).card := by
      rw [card_biUnion hdisj_F]
      calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ F, (L i ∩ F_full D V q).card := sum_le_sum fun i hi => by
            obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
            have hsubN' : N' ⊆ L i ∩ F_full D V q := fun x hx =>
              mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩
            exact hN'fan.2.2.2.1.trans (card_le_card hsubN')
    rw [hF_card] at hcard_ge
    exact hcard_ge.trans (card_le_card hsub)
  refine ⟨hfloor, ⟨hc1_le, hc1_c2, hc2_le, hF_card⟩, ?_⟩
  -- Branch A: Excess at `b_lim`!
  by_cases hexcess : (q + 3) * b_lim - shift - c1 + 1 ≤ S_lim.card
  · exact Or.inl ⟨hexcess, hnaive_Ff⟩
  -- Branch B: WideFan4 at some `i0 ∈ Icc 1 (b_lim - 1)`!
  by_cases hwide_ex : ∃ i0, 1 ≤ i0 ∧ i0 < b_lim ∧ HasWideFan4 D V q (L i0) (L (i0 + 1))
  · right; left
    obtain ⟨i0, hi01, hi0b, N4, hN4L, hN4wide⟩ := hwide_ex
    let V1_4 := N4.filter (fun w => (outN D N4 w).card = 1)
    obtain ⟨hV1_ge, _⟩ : q - 3 ≤ V1_4.card ∧ (N4 \ V1_4).card ≤ 7 :=
      wideFan4_V1_card_ge (by omega) free hN4wide
    have hV1_sub_FW : V1_4 ⊆ L i0 ∩ (F_full D V q ∪ F_weak D V q) := by
      intro w hw
      obtain ⟨hwN4, hwd1⟩ := mem_filter.mp hw
      exact mem_inter.mpr ⟨hN4L hwN4, mem_F_full_or_F_weak_of_weak (hN4wide.1 hwN4)
        (Or.inl ⟨N4, L (i0 + 1), hN4wide, hwN4, hwd1⟩)⟩
    -- Pick a canonical `MinFanDelta` `N3 i ⊆ L i` for each `i ∈ F`; EVERY `N3 i` is disjoint from `V1_4`!
    have hpick3 : ∀ i ∈ F, ∃ N3 ⊆ L i, IsMinFanDelta D V q 3 N3 (L (i + 1)) := fun i hi =>
      (mem_filter.mp hi).2
    let N3_of : ℕ → Finset ℕ := fun i =>
      if h : i ∈ F then Classical.choose (hpick3 i h) else ∅
    have hN3_sub : ∀ i ∈ F, N3_of i ⊆ L i := fun i hi => by
      dsimp only [N3_of]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hpick3 i hi)).1
    have hN3_fan : ∀ i ∈ F, IsMinFanDelta D V q 3 (N3_of i) (L (i + 1)) := fun i hi => by
      dsimp only [N3_of]; rw [dite_eq_left hi]; exact (Classical.choose_spec (hpick3 i hi)).2
    let F_union := F.biUnion N3_of
    have hFu_card : (q + 1) * c2 ≤ F_union.card := by
      have hdisj_N3 : Set.PairwiseDisjoint (F : Set ℕ) N3_of := fun i hi j hj hne =>
        (disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
          (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
          (hN3_sub i hi) (hN3_sub j hj)
      rw [card_biUnion hdisj_N3, ← hF_card]
      calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ F, (N3_of i).card := sum_le_sum fun i hi => (hN3_fan i hi).2.2.2.1
    have hFu_disj_V1 : Disjoint F_union V1_4 := by
      refine disjoint_left.mpr fun x hxFu hxV1 => ?_
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hxFu
      have hxLi : x ∈ L i := hN3_sub i hiF hxi
      have hxN4 : x ∈ N4 := (mem_filter.mp hxV1).1
      have hxLi0 : x ∈ L i0 := hN4L hxN4
      by_cases heq : i = i0
      · subst heq
        have hdisj43 := wideFan4_disjoint_minFan3 (sub i hi01 (by omega)) hN4L (hN3_sub i hiF)
          (disj i (i + 1) hi01 (by omega) (by omega) (by omega) (by omega)) hN4wide (hN3_fan i hiF)
        exact disjoint_left.mp hdisj43 hxN4 hxi
      · exact disjoint_left.mp (disj i i0 (mem_Icc.mp (mem_filter.mp hiF).1).1
          (by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega) hi01 (by omega) heq) hxLi hxLi0
    have hunion_sub : F_union ∪ V1_4 ⊆ S_lim ∩ (F_full D V q ∪ F_weak D V q) := by
      refine union_subset ?_ (hV1_sub_FW.trans (inter_subset_inter
        (subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi01, by omega⟩)) Subset.rfl))
      intro x hx
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, hN3_sub i hiF hxi⟩,
        mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 (hN3_fan i hiF) hxi))⟩
    have hc := card_le_card hunion_sub
    rw [card_union_of_disjoint hFu_disj_V1] at hc
    exact ⟨hnaive_Ff, by omega⟩
  -- Branch C: Strict `E = 0` AND No WideFan4!
  right; right
  push Not at hwide_ex
  have hexact_top : S_lim.card = (q + 3) * b_lim - shift - c1 := by
    have := hfloor b_lim (by omega) (by omega); dsimp only [S_lim, c1] at hexcess ⊢; omega
  obtain ⟨hS_exact, hL_exact⟩ := strict_layer_exactness hq77 hodd free reg hshift (by omega) hblim
    (fun i hi1 hib => sub i hi1 (by omega))
    (fun i j hi1 hib hj1 hjb hne => disj i j hi1 (by omega) hj1 (by omega) hne)
    (fun i hi1 hib => stepL i hi1 (by omega))
    hL1_eq (fun s hs1 hsb => hfloor s hs1 (by omega)) hwide_ex hexact_top
  -- Run-counting on `F ⊆ Icc 1 b_lim`:
  let Starts := F.filter (fun i => i = 1 ∨ i - 1 ∉ F)
  let Ends := F.filter (fun i => i = b_lim ∨ i + 1 ∉ F)
  let LongStarts := Starts.filter (fun i => i < b_lim ∧ i + 1 ∈ F)
  obtain ⟨hE_eq_S, h0_m, hpos_m, hLS_le⟩ := run_counting_Icc (show F ⊆ Icc 1 b_lim from filter_subset _ _)
  rw [hF_card] at h0_m hpos_m hLS_le
  -- Helper: for any `2 ≤ i ≤ b_lim` with `i - 1 ∈ F` and `i ∈ F`, every `z0 ∈ L i \ N_i` satisfies `outN D V z0 ⊆ N_i ∪ L (i + 1)`!
  have hdrop_cl : ∀ i, 2 ≤ i → i ≤ b_lim → i - 1 ∈ F →
      ∀ N_i ⊆ L i, IsMinFanDelta D V q 3 N_i (L (i + 1)) →
        ∀ x ∈ L i, x ∉ N_i → outN D V x ⊆ N_i ∪ L (i + 1) := by
    intro i hi2 hib hiprevF N_i hNiL hNifan x hxLi hxNotN
    have hLi_card : (L i).card = q + 2 := by
      have h := hL_exact i hi2 hib
      have hf : HasMinFanDelta D V q 3 (L (i - 1)) (L i) := by
        have h' := (mem_filter.mp hiprevF).2
        rwa [show i - 1 + 1 = i by omega] at h'
      rw [ite_eq_left hf] at h; exact h
    have hNi_eq1 : N_i.card = q + 1 := by
      have hge := hNifan.2.2.2.1
      have hlt : N_i.card < (L i).card := by
        have := card_sdiff_add_card_eq_card hNiL
        have : 0 < (L i \ N_i).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxLi, hxNotN⟩⟩
        omega
      omega
    have hprev_card : (L (i - 1)).card ≤ q + 3 := by
      by_cases h1 : i - 1 = 1
      · rw [h1, hL1_eq]; omega
      · have h := hL_exact (i - 1) (by omega) (by omega); split_ifs at h <;> omega
    have hUprev_card : ((Icc 1 (i - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 3) := by
      by_cases hi_eq2 : i = 2
      · subst hi_eq2; have : Icc 1 0 = ∅ := by decide
        rw [show 2 - 2 = 0 by omega, this, biUnion_empty, card_empty]; exact Nat.zero_le _
      · have h1 := hS_exact (i - 2) (by omega) (by omega)
        have h2 : (q + 3) * (i - 2) ≤ (q + 3) * (q / 2 - 2) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_comm (q + 3) (q / 2 - 2)] at h2; omega
    have hdisj_out := interior_no_backarc_q3_ge_77 hq77 hodd free reg hi2 (by omega)
      (fun a ha1 hai => sub a ha1 (by omega))
      (fun a₁ a₂ ha1 ha2 hb1 hb2 hne => disj a₁ a₂ ha1 (by omega) hb1 (by omega) hne)
      (fun a ha1 hai => stepL a ha1 (by omega))
      hUprev_card hprev_card
      (by have h' := (mem_filter.mp hiprevF).2; rwa [show i - 1 + 1 = i by omega] at h')
      hLi_card hNiL hNi_eq1 (mem_sdiff.mpr ⟨hxLi, hxNotN⟩)
    intro y hy
    have hst := stepL i (by omega) (by omega) x hxLi hy
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hst
    by_cases ha_lt : a ≤ i - 1
    · exact (disjoint_left.mp hdisj_out hy
        (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, ha_lt⟩, hya⟩)).elim
    · by_cases ha_i : a = i
      · have hyLi : y ∈ L i := ha_i ▸ hya
        have hyne : y ≠ x := fun he => loopfree free (by omega) (sub i (by omega) (by omega) hxLi)
          (he ▸ (mem_outN.mp hy).2)
        have hLi_eq : L i = insert x N_i := by
          have hsub_ins : insert x N_i ⊆ L i := insert_subset hxLi hNiL
          have hc : (insert x N_i).card = q + 2 := by rw [card_insert_of_notMem hxNotN, hNi_eq1]
          exact (eq_of_subset_of_card_le hsub_ins (by omega)).symm
        rw [hLi_eq, mem_insert] at hyLi
        exact mem_union_left _ (hyLi.resolve_left hyne)
      · have ha_i1 : a = i + 1 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (ha_i1 ▸ hya)
  -- Helper for `i = 1` when `shift = 1` (`|L 1| = q + 2`):
  have h1_cl : 1 ∈ F → HasMinFanDelta D V q 3 (L 1) (L 2) ∧
      (shift = 1 → ∀ N₂ ⊆ L 1, IsMinFanDelta D V q 3 N₂ (L 2) → ∀ x ∈ L 1, x ∉ N₂ → outN D V x ⊆ N₂ ∪ L 2) := by
    intro h1F
    refine ⟨(mem_filter.mp h1F).2, fun hsh1 N₂ hN2L hN2fan x hxL1 hxNotN2 => ?_⟩
    have hL1c : (L 1).card = q + 2 := by omega
    have hN2eq : N₂.card = q + 1 := by
      have hge := hN2fan.2.2.2.1
      have hlt : N₂.card < (L 1).card := by
        have := card_sdiff_add_card_eq_card hN2L
        have : 0 < (L 1 \ N₂).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxL1, hxNotN2⟩⟩
        omega
      omega
    have hL1_eq' : L 1 = insert x N₂ := by
      have hsub_ins : insert x N₂ ⊆ L 1 := insert_subset hxL1 hN2L
      have hc : (insert x N₂).card = q + 2 := by rw [card_insert_of_notMem hxNotN2, hN2eq]
      exact (eq_of_subset_of_card_le hsub_ins (by omega)).symm
    intro y hy
    rcases mem_union.mp (hcl1 x hxL1 hy) with hy1 | hy2
    · have hyne : y ≠ x := fun he => loopfree free (by omega) (sub 1 le_rfl (by omega) hxL1)
        (he ▸ (mem_outN.mp hy).2)
      rw [hL1_eq', mem_insert] at hy1
      exact mem_union_left _ (hy1.resolve_left hyne)
    · exact mem_union_right _ hy2
  -- Per-layer fan counts in `F_full` and `F_full ∪ F_weak` for EVERY `i ∈ F`:
  -- 1. Every `i ∈ F` has at least `q + 1` vertices in `L i ∩ F_full`.
  have hlayer_base : ∀ i ∈ F, q + 1 ≤ (L i ∩ F_full D V q).card := by
    intro i hi
    obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
    have hsub : N' ⊆ L i ∩ F_full D V q := fun x hx =>
      mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩
    exact hN'fan.2.2.2.1.trans (card_le_card hsub)
  -- 2. Every interior `i ∈ F \ (Starts ∪ Ends)` (i.e. `2 ≤ i < b_lim`, `i - 1 ∈ F`, `i + 1 ∈ F`) has `≥ q + 2` in `L i ∩ F_full`!
  have hlayer_interior : ∀ i ∈ F, i ∉ Starts → i ∉ Ends → q + 2 ≤ (L i ∩ F_full D V q).card := by
    intro i hiF hiNotS hiNotE
    obtain ⟨hiI, N_i, hNiL, hNifan⟩ := mem_filter.mp hiF
    obtain ⟨hi1, hib⟩ := mem_Icc.mp hiI
    have hi2 : 2 ≤ i := by
      by_contra hlt; have hi_eq1 : i = 1 := by omega
      exact hiNotS (mem_filter.mpr ⟨hiF, Or.inl hi_eq1⟩)
    have hiprevF : i - 1 ∈ F := by
      by_contra hnot; exact hiNotS (mem_filter.mpr ⟨hiF, Or.inr hnot⟩)
    have hinextF : i + 1 ∈ F := by
      by_contra hnot; exact hiNotE (mem_filter.mpr ⟨hiF, Or.inr hnot⟩)
    have hiltb : i < b_lim := by
      by_contra hge; exact hiNotE (mem_filter.mpr ⟨hiF, Or.inl (by omega)⟩)
    by_cases hNi_ge2 : q + 2 ≤ N_i.card
    · have hsub : N_i ⊆ L i ∩ F_full D V q := fun x hx =>
        mem_inter.mpr ⟨hNiL hx, fanN3_subset_F_full D V q (mem_fanN3 hNifan hx)⟩
      exact hNi_ge2.trans (card_le_card hsub)
    · have hNi_eq1 : N_i.card = q + 1 := by have := hNifan.2.2.2.1; omega
      have hLi_card : (L i).card = q + 2 := by
        have h := hL_exact i hi2 hib
        have hf : HasMinFanDelta D V q 3 (L (i - 1)) (L i) := by
          have h' := (mem_filter.mp hiprevF).2; rwa [show i - 1 + 1 = i by omega] at h'
        rw [ite_eq_left hf] at h; exact h
      have hsdiff_pos : 0 < (L i \ N_i).card := by
        have := card_sdiff_add_card_eq_card hNiL; omega
      obtain ⟨z0, hz0⟩ := card_pos.mp hsdiff_pos
      obtain ⟨hz0Li, hz0NotN⟩ := mem_sdiff.mp hz0
      obtain ⟨N1, hN1L, hN1fan⟩ := (mem_filter.mp hinextF).2
      have hL1_cl : ∀ x ∈ L (i + 1), x ∉ N1 → outN D V x ⊆ N1 ∪ L (i + 2) :=
        hdrop_cl (i + 1) (by omega) (by omega) (by simpa using hiF) N1 hN1L hN1fan
      have hz0_out : outN D V z0 ⊆ N_i ∪ L (i + 1) :=
        hdrop_cl i hi2 hib hiprevF N_i hNiL hNifan z0 hz0Li hz0NotN
      have hz0_Ff : z0 ∈ F_full D V q := cor22_mem_F_full (by omega) free reg hNifan hNi_eq1
        hN1L hN1fan
        ((disj i (i + 2) hi1 (by omega) (by omega) (by omega) (by omega)).mono_left hNiL)
        (disj (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega))
        hL1_cl (sub i hi1 (by omega) hz0Li) hz0NotN
        (disjoint_left.mp (disj i (i + 1) hi1 (by omega) (by omega) (by omega) (by omega)) hz0Li)
        (disjoint_left.mp (disj i (i + 2) hi1 (by omega) (by omega) (by omega) (by omega)) hz0Li)
        hz0_out
      have hsub : insert z0 N_i ⊆ L i ∩ F_full D V q := insert_subset
        (mem_inter.mpr ⟨hz0Li, hz0_Ff⟩)
        (fun x hx => mem_inter.mpr ⟨hNiL hx, fanN3_subset_F_full D V q (mem_fanN3 hNifan hx)⟩)
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hz0NotN, hNi_eq1] at hc; exact hc
  -- 3. Every `i ∈ LongStarts` (`i ∈ Starts`, `i < b_lim`, `i + 1 ∈ F`) has `≥ q + 2` in `L i ∩ (F_full ∪ F_weak)`
  --    EXCEPT possibly `i = 1` when `shift = 2` (`|L 1| = q + 1`, accounted for by `pen1`!)!
  have hlayer_longStart : ∀ i ∈ LongStarts, ¬ (shift = 2 ∧ i = 1) →
      q + 2 ≤ (L i ∩ (F_full D V q ∪ F_weak D V q)).card := by
    intro i hiLS hnot_pen
    obtain ⟨hiS, hiltb, hinextF⟩ := mem_filter.mp hiLS
    obtain ⟨hiF, hScond⟩ := mem_filter.mp hiS
    obtain ⟨hiI, N_i, hNiL, hNifan⟩ := mem_filter.mp hiF
    obtain ⟨hi1, hib⟩ := mem_Icc.mp hiI
    by_cases hNi_ge2 : q + 2 ≤ N_i.card
    · have hsub : N_i ⊆ L i ∩ (F_full D V q ∪ F_weak D V q) := fun x hx =>
        mem_inter.mpr ⟨hNiL hx, mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 hNifan hx))⟩
      exact hNi_ge2.trans (card_le_card hsub)
    · have hNi_eq1 : N_i.card = q + 1 := by have := hNifan.2.2.2.1; omega
      obtain ⟨N1, hN1L, hN1fan⟩ := (mem_filter.mp hinextF).2
      have hL1_cl : ∀ x ∈ L (i + 1), x ∉ N1 → outN D V x ⊆ N1 ∪ L (i + 2) :=
        hdrop_cl (i + 1) (by omega) (by omega) (by simpa using hiF) N1 hN1L hN1fan
      -- Check `|L i|`:
      have hLi_ge2 : q + 2 ≤ (L i).card := by
        by_cases hi_eq1 : i = 1
        · subst hi_eq1
          have hsh_lt3 : shift ≠ 3 := by
            intro h3; have hL1q : (L 1).card = q := by omega
            have := card_le_card hNiL; omega
          have hsh_ne2 : shift ≠ 2 := fun h2 => hnot_pen ⟨h2, rfl⟩
          omega
        · have h := hL_exact i (by omega) hib; split_ifs at h <;> omega
      by_cases hLi_eq2 : (L i).card = q + 2
      · -- `|L i| = q + 2`: MUST be `i = 1 ∧ shift = 1` (since `i ≥ 2` and `i ∈ Starts` has `i - 1 ∉ F`, so `|L i| = q + 3`!)
        have hi_eq1 : i = 1 := by
          by_contra hne1
          have hnotprev : i - 1 ∉ F := hScond.resolve_left hne1
          have h := hL_exact i (by omega) hib
          have hnotfan : ¬ HasMinFanDelta D V q 3 (L (i - 1)) (L i) := fun hf =>
            hnotprev (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [show i - 1 + 1 = i by omega]⟩)
          rw [ite_eq_right hnotfan] at h; omega
        subst hi_eq1
        have hsh1 : shift = 1 := by omega
        have hsdiff_pos : 0 < (L 1 \ N_i).card := by have := card_sdiff_add_card_eq_card hNiL; omega
        obtain ⟨z0, hz0⟩ := card_pos.mp hsdiff_pos
        obtain ⟨hz0L1, hz0NotN⟩ := mem_sdiff.mp hz0
        have hz0_out : outN D V z0 ⊆ N_i ∪ L 2 :=
          (h1_cl hiF).2 hsh1 N_i hNiL hNifan z0 hz0L1 hz0NotN
        have hz0_Ff : z0 ∈ F_full D V q := cor22_mem_F_full (by omega) free reg hNifan hNi_eq1
          hN1L hN1fan
          ((disj 1 3 le_rfl (by omega) (by omega) (by omega) (by decide)).mono_left hNiL)
          (disj 2 3 (by omega) (by omega) (by omega) (by omega) (by decide))
          hL1_cl (sub 1 le_rfl (by omega) hz0L1) hz0NotN
          (disjoint_left.mp (disj 1 2 le_rfl (by omega) (by omega) (by omega) (by decide)) hz0L1)
          (disjoint_left.mp (disj 1 3 le_rfl (by omega) (by omega) (by omega) (by decide)) hz0L1)
          hz0_out
        have hsub : insert z0 N_i ⊆ L 1 ∩ (F_full D V q ∪ F_weak D V q) := insert_subset
          (mem_inter.mpr ⟨hz0L1, mem_union_left _ hz0_Ff⟩)
          (fun x hx => mem_inter.mpr ⟨hNiL hx, mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 hNifan hx))⟩)
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hz0NotN, hNi_eq1] at hc; exact hc
      · -- `|L i| = q + 3` (`L i = N_i ∪ {z1, z2}`): invoke Pillar 3 (`runStart_exists_mem_F_union`)!
        have hLi_eq3 : (L i).card = q + 3 := by
          by_cases hi_eq1 : i = 1
          · subst hi_eq1; omega
          · have h := hL_exact i (by omega) hib; split_ifs at h <;> omega
        have hsdiff2 : (L i \ N_i).card = 2 := by have := card_sdiff_add_card_eq_card hNiL; omega
        obtain ⟨z1, z2, hz12_ne, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff2
        have hz1_in : z1 ∈ L i \ N_i := by rw [hsdiff_eq]; exact mem_insert_self _ _
        have hz2_in : z2 ∈ L i \ N_i := by rw [hsdiff_eq]; exact mem_insert_of_mem (mem_singleton_self _)
        have hLi_eq_u : L i = N_i ∪ {z1, z2} := by
          rw [← hsdiff_eq, union_sdiff_of_subset hNiL]
        obtain ⟨z, hz_pair, hz_FW⟩ := runStart_exists_mem_F_union (L := L) (q := q) (shift := shift) (j := i)
          hq77 hodd free reg hshift hi1 (by omega)
          (fun a ha1 hai => sub a ha1 (by omega))
          (fun a₁ a₂ ha1 ha2 hb1 hb2 hne => disj a₁ a₂ ha1 (by omega) hb1 (by omega) hne)
          (fun a ha1 hai => stepL a ha1 (by omega))
          hL1_eq (fun a ha2 hai => by have h := hL_exact a ha2 (by omega); split_ifs at h <;> omega)
          hLi_eq_u hNifan hNi_eq1 hz12_ne (mem_sdiff.mp hz1_in).2 (mem_sdiff.mp hz2_in).2
          hN1L hN1fan hL1_cl
          (fun hi2 => ⟨hpar2 z1 (hi2 ▸ (mem_sdiff.mp hz1_in).1), hpar2 z2 (hi2 ▸ (mem_sdiff.mp hz2_in).1)⟩)
        have hz_sdiff : z ∈ L i \ N_i := by rw [hsdiff_eq]; exact hz_pair
        have hsub : insert z N_i ⊆ L i ∩ (F_full D V q ∪ F_weak D V q) := insert_subset
          (mem_inter.mpr ⟨(mem_sdiff.mp hz_sdiff).1, hz_FW⟩)
          (fun x hx => mem_inter.mpr ⟨hNiL hx, mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 hNifan hx))⟩)
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (mem_sdiff.mp hz_sdiff).2, hNi_eq1] at hc; exact hc
  -- Sum per-layer counts across `F`!
  refine ⟨Starts.card, h0_m, hpos_m, ?_, ?_, h1_cl, rfl⟩
  · -- Lower bound on `(S_lim ∩ F_full).card`:
    -- Every `i ∈ F` gives `≥ q + 1`, and every `i ∈ F \ (Ends ∪ LongStarts)` gives `≥ q + 2`!
    -- Notice `Ends ∪ LongStarts` has card `≤ Ends.card + LongStarts.card = m + LongStarts.card ≤ m + min m (c2 - m)`!
    have hsub_tot : F.biUnion (fun i => L i ∩ F_full D V q) ⊆ S_lim ∩ F_full D V q := fun x hx => by
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, (mem_inter.mp hxi).1⟩, (mem_inter.mp hxi).2⟩
    have hsum_ge : ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ LongStarts then 1 else 0)) ≤
        ∑ i ∈ F, (L i ∩ F_full D V q).card := by
      refine sum_le_sum fun i hi => ?_
      by_cases hiE : i ∈ Ends
      · have h1 := hlayer_base i hi; split_ifs <;> omega
      · by_cases hiS : i ∈ Starts
        · have hiLS : i ∈ LongStarts := by
            refine mem_filter.mpr ⟨hiS, ?_, ?_⟩
            · have hiI := mem_Icc.mp (mem_filter.mp hi).1
              by_contra hge; exact hiE (mem_filter.mpr ⟨hi, Or.inl (by omega)⟩)
            · by_contra hnot; exact hiE (mem_filter.mpr ⟨hi, Or.inr hnot⟩)
          have h1 := hlayer_base i hi; rw [ite_eq_right hiE, ite_eq_left hiLS]; omega
        · have h1 := hlayer_interior i hi hiS hiE
          have hiNotLS : i ∉ LongStarts := fun h => hiS (filter_subset _ _ h)
          rw [ite_eq_right hiE, ite_eq_right hiNotLS]; omega
    have hsum_id : (q + 2) * F.card - Ends.card - LongStarts.card ≤
        ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ LongStarts then 1 else 0)) := by
      have hpt : ∀ i ∈ F, ((q + 2 : ℕ) : ℤ) - (if i ∈ Ends then 1 else 0) - (if i ∈ LongStarts then 1 else 0) ≤
          (((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ LongStarts then 1 else 0) : ℕ) : ℤ) := by
        intro i _; split_ifs <;> omega
      have hs := sum_le_sum hpt
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
      have hE_sum : ∑ i ∈ F, (if i ∈ Ends then (1 : ℤ) else 0) = (Ends.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext i; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨filter_subset _ F h, h⟩⟩
      have hLS_sum : ∑ i ∈ F, (if i ∈ LongStarts then (1 : ℤ) else 0) = (LongStarts.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext i; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(filter_subset _ Starts).trans (filter_subset _ F) h, h⟩⟩
      rw [hE_sum, hLS_sum] at hs
      have hZ : (((q + 2) * F.card : ℕ) : ℤ) - (Ends.card : ℤ) - (LongStarts.card : ℤ) ≤
          ((∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ LongStarts then 1 else 0)) : ℕ) : ℤ) := by
        have hmulZ : (F.card : ℤ) * ((q + 2 : ℕ) : ℤ) = (((q + 2) * F.card : ℕ) : ℤ) := by push_cast; ring
        rw [hmulZ] at hs; simpa using hs
      omega
    have hcard_bi := card_biUnion hdisj_F
    have hc_tot := card_le_card hsub_tot
    rw [hcard_bi] at hc_tot
    have hE_eq_S' : Ends.card = Starts.card := hE_eq_S
    have hLS_le' : LongStarts.card ≤ min Starts.card (c2 - Starts.card) := hLS_le
    rw [hF_card, hE_eq_S'] at hsum_id
    omega
  · -- Lower bound on `(S_lim ∩ (F_full ∪ F_weak)).card`:
    have hdisj_FW : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ (F_full D V q ∪ F_weak D V q)) :=
      fun i hi j hj hne =>
        (disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
          (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
          inter_subset_left inter_subset_left
    have hsub_tot : F.biUnion (fun i => L i ∩ (F_full D V q ∪ F_weak D V q)) ⊆
        S_lim ∩ (F_full D V q ∪ F_weak D V q) := fun x hx => by
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, (mem_inter.mp hxi).1⟩, (mem_inter.mp hxi).2⟩
    have hsum_ge : ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if shift = 2 ∧ i = 1 ∧ 2 ∈ F then 1 else 0)) ≤
        ∑ i ∈ F, (L i ∩ (F_full D V q ∪ F_weak D V q)).card := by
      refine sum_le_sum fun i hi => ?_
      have hbase_FW : q + 1 ≤ (L i ∩ (F_full D V q ∪ F_weak D V q)).card :=
        (hlayer_base i hi).trans (card_le_card (inter_subset_inter Subset.rfl subset_union_left))
      by_cases hiE : i ∈ Ends
      · split_ifs <;> omega
      · by_cases hiS : i ∈ Starts
        · have hiLS : i ∈ LongStarts := by
            refine mem_filter.mpr ⟨hiS, ?_, ?_⟩
            · have hiI := mem_Icc.mp (mem_filter.mp hi).1
              by_contra hge; exact hiE (mem_filter.mpr ⟨hi, Or.inl (by omega)⟩)
            · by_contra hnot; exact hiE (mem_filter.mpr ⟨hi, Or.inr hnot⟩)
          by_cases hpen : shift = 2 ∧ i = 1
          · obtain ⟨hsh2, rfl⟩ := hpen
            have h2F : 2 ∈ F := (mem_filter.mp hiLS).2.2
            rw [ite_eq_right hiE, ite_eq_left ⟨hsh2, rfl, h2F⟩]; omega
          · have h2 := hlayer_longStart i hiLS hpen
            rw [ite_eq_right hiE, ite_eq_right (fun h => hpen ⟨h.1, h.2.1⟩)]; omega
        · have h2 : q + 2 ≤ (L i ∩ (F_full D V q ∪ F_weak D V q)).card :=
            (hlayer_interior i hi hiS hiE).trans
              (card_le_card (inter_subset_inter Subset.rfl subset_union_left))
          have hne1 : i ≠ 1 := fun h1 => hiS (mem_filter.mpr ⟨hi, Or.inl h1⟩)
          rw [ite_eq_right hiE, ite_eq_right (fun h => hne1 h.2.1)]; omega
    have hpen_sum : ∑ i ∈ F, (if shift = 2 ∧ i = 1 ∧ 2 ∈ F then (1 : ℤ) else 0) = (pen1 : ℤ) := by
      dsimp only [pen1]
      by_cases hp : shift = 2 ∧ 1 ∈ F ∧ 2 ∈ F
      · rw [ite_eq_left hp]
        rw [← add_sum_erase _ _ hp.2.1]
        have h1 : (if shift = 2 ∧ (1 : ℕ) = 1 ∧ 2 ∈ F then (1 : ℤ) else 0) = 1 :=
          ite_eq_left ⟨hp.1, rfl, hp.2.2⟩
        have h0 : ∑ i ∈ F.erase 1, (if shift = 2 ∧ i = 1 ∧ 2 ∈ F then (1 : ℤ) else 0) = 0 :=
          sum_eq_zero fun i hi => ite_eq_right (fun h => (mem_erase.mp hi).1 h.2.1)
        rw [h1, h0, add_zero]; rfl
      · rw [ite_eq_right hp]
        exact sum_eq_zero fun i hi => ite_eq_right (by rintro ⟨h1, rfl, h2⟩; exact hp ⟨h1, hi, h2⟩)
    have hsum_id : (q + 2) * F.card - Ends.card - pen1 ≤
        ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if shift = 2 ∧ i = 1 ∧ 2 ∈ F then 1 else 0)) := by
      have hpt : ∀ i ∈ F, ((q + 2 : ℕ) : ℤ) - (if i ∈ Ends then 1 else 0) - (if shift = 2 ∧ i = 1 ∧ 2 ∈ F then 1 else 0) ≤
          (((q + 2) - (if i ∈ Ends then 1 else 0) - (if shift = 2 ∧ i = 1 ∧ 2 ∈ F then 1 else 0) : ℕ) : ℤ) := by
        intro i _; split_ifs <;> omega
      have hs := sum_le_sum hpt
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hpen_sum] at hs
      have hE_sum : ∑ i ∈ F, (if i ∈ Ends then (1 : ℤ) else 0) = (Ends.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext i; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨filter_subset _ F h, h⟩⟩
      rw [hE_sum] at hs
      have hZ : (((q + 2) * F.card : ℕ) : ℤ) - (Ends.card : ℤ) - (pen1 : ℤ) ≤
          ((∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if shift = 2 ∧ i = 1 ∧ 2 ∈ F then 1 else 0)) : ℕ) : ℤ) := by
        have hmulZ : (F.card : ℤ) * ((q + 2 : ℕ) : ℤ) = (((q + 2) * F.card : ℕ) : ℤ) := by push_cast; ring
        rw [hmulZ] at hs; simpa using hs
      omega
    have hcard_bi := card_biUnion hdisj_FW
    have hc_tot := card_le_card hsub_tot
    rw [hcard_bi] at hc_tot
    have hE_eq_S' : Ends.card = Starts.card := hE_eq_S
    rw [hF_card, hE_eq_S'] at hsum_id
    omega

private theorem one_add_le_mul_of_le_pred {q a b c : ℕ}
    (hq : 2 ≤ q) (hb : 2 ≤ b) (h1 : a ≤ b - 1) (h2 : c ≤ a + 1) :
    1 + c ≤ (q + 3) * b :=
  (by omega : 1 + c ≤ 2 * b).trans (Nat.mul_le_mul_right b (by omega))

private theorem one_add_le_mul_succ_of_le_pred {q a b c : ℕ}
    (hq : 2 ≤ q) (h1 : a ≤ b - 1) (h2 : c ≤ a + 1) :
    1 + c ≤ (q + 3) * (b + 1) :=
  (by omega : 1 + c ≤ 2 * (b + 1)).trans (Nat.mul_le_mul_right (b + 1) (by omega))

/-- **Exported Vertex Profile 1 (Non-Fan / General Root `v ∈ V`):**
For ALL odd `q ≥ 77`, every `v ∈ V` satisfies `HasQ3Profile D V (F_full D V q) (F_weak D V q) q 0 0 0 0 v`! -/
theorem nonfan_profile_q3_ge_77 {D : CH.Digraph} {V : Finset ℕ} {q v : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ u ∈ V, (outN D V u).card = q + 3) (hv : v ∈ V) :
    HasQ3Profile D V (F_full D V q) (F_weak D V q) q 0 0 0 0 v := by
  classical
  set b := q / 2
  set L := bfs D V v
  have hL1 : (L 1).card = q + 3 - 0 := by
    dsimp only [L]; rw [bfs_one_eq_outN free (by omega) hv, reg v hv, Nat.sub_zero]
  obtain ⟨hfloor, ⟨hc1_le, hc1_c2, hc2_le, _⟩, htri⟩ :=
    layer_system_fan_profile_q3 (L := L) (q := q) (shift := 0) (b_lim := b)
      hq77 hodd free reg (by omega) (by dsimp only [b]; omega) le_rfl
      (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 _ x hx y hy => puncture_step (k := i) free hv (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
      hL1 (fun z hz => bfs_two_parent hv hz)
  set c1 := layerFanDeltaCount D V q 3 L b
  set c2 := layerFanDeltaCount D V q 3 L (b + 1)
  have hp_b : (Icc 1 b).biUnion L = puncture D V v b := rfl
  have hp_b1 : (Icc 1 (b + 1)).biUnion L = puncture D V v (b + 1) := rfl
  have hfl_b : (q + 3) * b - c1 ≤ (puncture D V v b).card := by
    have h := hfloor b (by dsimp only [b]; omega) (by omega)
    rw [Nat.sub_zero, hp_b] at h; exact h
  have hfl_b1 : (q + 3) * (b + 1) - c2 ≤ (puncture D V v (b + 1)).card := by
    have h := hfloor (b + 1) (by dsimp only [b]; omega) le_rfl
    rw [Nat.sub_zero, hp_b1] at h; exact h
  unfold HasQ3Profile; dsimp only
  have hb_def : q / 2 = b := rfl
  simp only [hb_def]
  rcases htri with ⟨hex, hFf⟩ | ⟨hFf, hFW⟩ | ⟨m, hm0, hmpos, hFf, hFW, _, _⟩
  · left
    rw [hp_b] at hex hFf
    rw [Nat.sub_zero] at hex
    exact ⟨c1, c2, hc1_le, hc1_c2, hc2_le, by omega, by omega, by omega⟩
  · right; left
    rw [hp_b] at hFf hFW
    exact ⟨c1, c2, hc1_le, hc1_c2, hc2_le, by omega, by omega, by omega, by omega⟩
  · right; right
    rw [hp_b] at hFf hFW
    have hpen0 : ∀ P : Prop, [Decidable P] → (if (0 : ℕ) = 2 ∧ P then 1 else 0) = 0 :=
      fun _ _ => ite_eq_right (by rintro ⟨h, _⟩; omega)
    rw [hpen0, Nat.sub_zero] at hFf hFW
    exact ⟨c1, c2, m, hc1_le, hc1_c2, hc2_le, hm0, hmpos, by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 800000 in
/-- **Exported Vertex Profile 2 (`w ∈ F_full D V q`):**
Covers BOTH `fanN3` AND `F_full_extra` (Branch 1 & Branch 2), giving
`HasQ3Profile D V (F_full D V q) (F_weak D V q) q (q / 2 - 1) (q / 2) (q / 2) 0 w`! -/
theorem F_full_profile_q3_ge_77 {D : CH.Digraph} {V : Finset ℕ} {q w : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ u ∈ V, (outN D V u).card = q + 3) (hw : w ∈ F_full D V q) :
    HasQ3Profile D V (F_full D V q) (F_weak D V q) q (q / 2 - 1) (q / 2) (q / 2) 0 w := by
  classical
  set b := q / 2
  have hb38 : 38 ≤ b := by dsimp only [b]; omega
  unfold F_full at hw
  rcases mem_union.mp hw with hw_fan | hw_ex
  · -- ==================== PART A: `w ∈ fanN3 D V q` ====================
    obtain ⟨hwV, N₀, T₀, hfan, hwN⟩ := mem_filter.mp hw_fan
    set kw := (outN D N₀ w).card
    have hkw1 : 1 ≤ kw := minFan3_sinkFree (by omega) hfan w hwN
    have hkw3 : kw ≤ 3 := minFan3_outdeg_le_three (by omega) free hfan hwN
    let Tw := outN D T₀ w
    have hTw_sub_T : Tw ⊆ T₀ := outN_subset
    have hTw_sub_V : Tw ⊆ V := hTw_sub_T.trans hfan.2.1
    have hTw_card : Tw.card = q + 3 - kw := by
      have hout_eq : outN D V w = outN D N₀ w ∪ Tw := by
        ext y; simp only [mem_union, Tw, mem_outN]
        constructor
        · intro ⟨hyV, hwy⟩
          rcases mem_union.mp (hfan.2.2.2.2.2.2.2 w hwN (mem_outN.mpr ⟨hyV, hwy⟩)) with hyN | hyT
          · exact Or.inl ⟨hyN, hwy⟩
          · exact Or.inr ⟨hyT, hwy⟩
        · rintro (⟨hyN, hwy⟩ | ⟨hyT, hwy⟩)
          · exact ⟨hfan.1 hyN, hwy⟩
          · exact ⟨hfan.2.1 hyT, hwy⟩
      have hdisj_NT : Disjoint (outN D N₀ w) Tw := hfan.2.2.1.mono outN_subset outN_subset
      have hc := reg w hwV
      rw [hout_eq, card_union_of_disjoint hdisj_NT] at hc
      dsimp only [kw]; omega
    set L := setLayer2 D V Tw
    have hL1 : (L 1).card = q + 3 - kw := by simp only [L, setLayer2]; exact hTw_card
    obtain ⟨hfloor, ⟨hc1_le, hc1_c2, hc2_le, _⟩, htri⟩ :=
      layer_system_fan_profile_q3 (L := L) (q := q) (shift := kw) (b_lim := b)
        hq77 hodd free reg hkw3 (by omega) le_rfl
        (fun i hi1 _ => by
          have h1 : L i ⊆ (Icc 1 i).biUnion L := subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, le_rfl⟩)
          rw [biUnion_setLayer2 D V Tw i hi1] at h1
          exact h1.trans (setBall2_sub hTw_sub_V (i - 1)))
        (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V Tw i j hi1 hj1 hne)
        (fun i hi1 _ => setLayer2_step D V Tw i hi1)
        hL1 (fun z hz => setLayer2_two_parent hz)
    set c1 := layerFanDeltaCount D V q 3 L b
    set c2 := layerFanDeltaCount D V q 3 L (b + 1)
    have hball_disj : ∀ s, 1 ≤ s → s ≤ b + 1 → Disjoint (setBall2 D V Tw (s - 1)) N₀ :=
      fun s hs1 hsb1 => minFan3_ball_disj (by omega) free reg hfan hTw_sub_T hs1 (by dsimp only [b] at hsb1; omega)
    have hball_sub_punc : ∀ s, 1 ≤ s → s ≤ b + 1 → setBall2 D V Tw (s - 1) ⊆ puncture D V w s := by
      intro s hs1 hsb1 x hx
      obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hTw_sub_V (s - 1) x hx
      have hwt : D w t = true := (mem_outN.mp ht).2
      have hxne : x ≠ w := fun he => disjoint_left.mp (hball_disj s hs1 hsb1) hx (he ▸ hwN)
      have hxV : x ∈ V := setBall2_sub hTw_sub_V (s - 1) hx
      have hball : x ∈ ball D V w s := mem_ball.mpr ⟨hxV, l + 1, by omega, .step (hTw_sub_V ht) hwt wk⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
      exact hball.resolve_left hxne
    have hcomb_card : ∀ s, 1 ≤ s → s ≤ b + 1 →
        (puncture D N₀ w s).card + ((Icc 1 s).biUnion L).card ≤ (puncture D V w s).card := by
      intro s hs1 hsb1
      rw [biUnion_setLayer2 D V Tw s hs1]
      have hsub1 : puncture D N₀ w s ⊆ puncture D V w s :=
        (minFan2_internal_puncture_sub hfan.1 hwN).trans inter_subset_left
      have hsub2 := hball_sub_punc s hs1 hsb1
      have hdisj_pn : Disjoint (puncture D N₀ w s) (setBall2 D V Tw (s - 1)) :=
        (hball_disj s hs1 hsb1).symm.mono (fun x hx => puncture_sub hwN hx) Subset.rfl
      have hc := card_le_card (union_subset hsub1 hsub2)
      rwa [card_union_of_disjoint hdisj_pn] at hc
    have hcomb_F : ∀ (A : Finset ℕ), F_full D V q ⊆ A →
        (puncture D N₀ w b).card + (((Icc 1 b).biUnion L) ∩ A).card ≤ (puncture D V w b ∩ A).card := by
      intro A hFA
      rw [biUnion_setLayer2 D V Tw b (by omega)]
      have hsub1 : puncture D N₀ w b ⊆ puncture D V w b ∩ A := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (minFan2_internal_puncture_sub hfan.1 hwN hx)).1,
          hFA (fanN3_subset_F_full D V q (mem_fanN3 hfan (puncture_sub hwN hx)))⟩
      have hsub2 : setBall2 D V Tw (b - 1) ∩ A ⊆ puncture D V w b ∩ A :=
        inter_subset_inter (hball_sub_punc b (by omega) (by omega)) Subset.rfl
      have hdisj_pn : Disjoint (puncture D N₀ w b) (setBall2 D V Tw (b - 1) ∩ A) :=
        (hball_disj b (by omega) (by omega)).symm.mono (fun x hx => puncture_sub hwN hx) inter_subset_left
      have hc := card_le_card (union_subset hsub1 hsub2)
      rwa [card_union_of_disjoint hdisj_pn] at hc
    have hint_b : kw + b - 1 ≤ (puncture D N₀ w b).card :=
      minFan3_internal_puncture_ge (by omega) free hfan hwN b (by omega) (by dsimp only [b]; omega)
    have hint_b1 : kw + b ≤ (puncture D N₀ w (b + 1)).card := by
      have h := minFan3_internal_puncture_ge (by omega) free hfan hwN (b + 1) (by omega) (by dsimp only [b]; omega)
      rwa [show kw + (b + 1) - 1 = kw + b by omega] at h
    have hp_b_ge : (q + 3) * b + (b - 1) - c1 ≤ (puncture D V w b).card := by
      have h1 := hfloor b (by omega) (by omega)
      have h2 := hcomb_card b (by omega) (by omega)
      have hsub_le : kw + c1 ≤ (q + 3) * b := by
        have : (q + 3) * b = q * b + 3 * b := by ring
        have : b ≤ q * b := Nat.le_mul_of_pos_left b (by omega)
        omega
      omega
    have hp_b1_ge : (q + 3) * (b + 1) + b - c2 ≤ (puncture D V w (b + 1)).card := by
      have h1 := hfloor (b + 1) (by omega) le_rfl
      have h2 := hcomb_card (b + 1) (by omega) le_rfl
      have hsub_le : kw + c2 ≤ (q + 3) * (b + 1) := by
        have : (q + 3) * (b + 1) = q * (b + 1) + 3 * (b + 1) := by ring
        have : b + 1 ≤ q * (b + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      omega
    have hFf_comb := hcomb_F (F_full D V q) Subset.rfl
    have hFW_comb := hcomb_F (F_full D V q ∪ F_weak D V q) subset_union_left
    unfold HasQ3Profile; dsimp only
    have hb_def : q / 2 = b := rfl
    simp only [hb_def]
    rcases htri with ⟨hex, hFf⟩ | ⟨hFf, hFW⟩ | ⟨m, hm0, hmpos, hFf, hFW, _, _⟩
    · left
      have h2 := hcomb_card b (by omega) (by omega)
      have hsub_le : kw + c1 ≤ (q + 3) * b := by
        have : (q + 3) * b = q * b + 3 * b := by ring
        have : b ≤ q * b := Nat.le_mul_of_pos_left b (by omega)
        omega
      exact ⟨c1, c2, hc1_le, hc1_c2, hc2_le, by omega, by omega, hp_b1_ge⟩
    · right; left
      exact ⟨c1, c2, hc1_le, hc1_c2, hc2_le, by omega, by omega, hp_b_ge, hp_b1_ge⟩
    · right; right
      -- Note: when `kw = 2`, `pen1 ≤ 1` is paid by `hint_b : 2 + b - 1 = b + 1 ≤ (puncture D N₀ w b).card`!!
      split_ifs at hFf hFW with hp
      · have hown_pay : b + 1 ≤ (puncture D N₀ w b).card := by rw [hp.1] at hint_b; omega
        exact ⟨c1, c2, m, hc1_le, hc1_c2, hc2_le, hm0, hmpos, by omega, by omega, hp_b_ge, hp_b1_ge⟩
      · exact ⟨c1, c2, m, hc1_le, hc1_c2, hc2_le, hm0, hmpos, by omega, by omega, hp_b_ge, hp_b1_ge⟩
  · -- ==================== PART B: `w ∈ F_full_extra` ====================
    obtain ⟨hwV, M, T₁, N₁, T₂, hfanM, hMcard, hN1T1, hfan1, hMT2, hT1T2, _, hwM, hwT1, hwT2,
      hMne, hN1ne, hT1_cl, hbranch⟩ := mem_filter.mp hw_ex
    have hT1card : T₁.card = q + 2 := by have := hfanM.2.2.2.2.2.1; omega
    have hT2card : T₂.card = q + 2 := by have := hfan1.2.2.2.2.2.1; omega
    have hM_deg1 : ∀ y ∈ M, (outN D M y).card = 1 :=
      qfree_card_succ_outdeg_one (by omega) (free.mono_set hfanM.1) hMcard (minFan3_sinkFree (by omega) hfanM)
    -- `PM(s) = setBall2 D M (outN D M w) (s - 1)` embeds in `M ∩ puncture D V w s` and has size `≥ min (q + 1) (k + s - 1)`:
    have hPM : ∀ s, 1 ≤ s →
        setBall2 D M (outN D M w) (s - 1) ⊆ M ∧
        setBall2 D M (outN D M w) (s - 1) ⊆ puncture D V w s ∧
        min (q + 1) ((outN D M w).card + s - 1) ≤ (setBall2 D M (outN D M w) (s - 1)).card := by
      intro s hs1
      have hgrow := setBall2_sinkFree_card_ge (free.mono_set hfanM.1) outN_subset hMne (s - 1)
        (fun r _ x hx => minFan3_sinkFree (by omega) hfanM x (setBall2_sub outN_subset r hx))
      have hk1 : 1 ≤ (outN D M w).card := card_pos.mpr hMne
      refine ⟨setBall2_sub outN_subset (s - 1), fun x hx => ?_, by
        have : (outN D M w).card + 1 * (s - 1) = (outN D M w).card + s - 1 := by omega
        rwa [this] at hgrow⟩
      obtain ⟨m0, hm0, l, hl, wk⟩ := setBall2_walk outN_subset (s - 1) x hx
      obtain ⟨hm0M, hwm0⟩ := mem_outN.mp hm0
      have hxM : x ∈ M := setBall2_sub outN_subset (s - 1) hx
      have hxne : x ≠ w := fun he => hwM (he ▸ hxM)
      have hball : x ∈ ball D V w s :=
        mem_ball.mpr ⟨hfanM.1 hxM, l + 1, by omega, .step (hfanM.1 hm0M) hwm0 (wk.mono hfanM.1)⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
      exact hball.resolve_left hxne
    -- `T₁ ⊆ puncture D V w s` for all `2 ≤ s`:
    have hT1_punc : ∀ s, 2 ≤ s → T₁ ⊆ puncture D V w s := by
      intro s hs2 t1 ht1
      obtain ⟨m0, hm0⟩ := hMne
      obtain ⟨hm0M, hwm0⟩ := mem_outN.mp hm0
      have hm0t1 : D m0 t1 = true := (mem_outN.mp (minFan3_V1_complete_T hfanM reg hm0M (hM_deg1 m0 hm0M) ht1)).2
      have ht1ne : t1 ≠ w := fun he => hwT1 (he ▸ ht1)
      have hball : t1 ∈ ball D V w s :=
        mem_ball.mpr ⟨hfanM.2.1 ht1, 2, hs2, .step (hfanM.1 hm0M) hwm0 (.step (hfanM.2.1 ht1) hm0t1 (.refl t1))⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
      exact hball.resolve_left ht1ne
    -- Universal disjointness of `setBall2 D V T_sub (b - 1)` (`T_sub ⊆ T₂`) from `M` and `T₁`:
    have hB2_disj_M_T1 : ∀ T_sub ⊆ T₂,
        Disjoint (setBall2 D V T_sub (b - 1)) M ∧ Disjoint (setBall2 D V T_sub (b - 1)) T₁ := by
      intro T_sub hTsub
      have hTV : T_sub ⊆ V := hTsub.trans hfan1.2.1
      let V1_1 := N₁.filter (fun v => (outN D N₁ v).card = 1)
      have hN1card_le : N₁.card ≤ q + 2 := (card_le_card hN1T1).trans hT1card.le
      obtain ⟨hV1ge, _⟩ : q - 1 ≤ V1_1.card ∧ (N₁ \ V1_1).card ≤ 3 :=
        minFan3_V1_card_ge_of_card_le_q2 (by omega) free hfan1 hN1card_le
      obtain ⟨v1_0, hv1_0⟩ := card_pos.mp (by omega : 0 < V1_1.card)
      have hv1_0N : v1_0 ∈ N₁ := (mem_filter.mp hv1_0).1
      have hv1_0d1 : (outN D N₁ v1_0).card = 1 := (mem_filter.mp hv1_0).2
      refine ⟨disjoint_left.mpr fun y hyB hyM => ?_, disjoint_left.mpr fun x hxB hxT1 => ?_⟩
      · obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hTV (b - 1) y hyB
        have hyv1 : D y v1_0 = true :=
          (mem_outN.mp (minFan3_V1_complete_T hfanM reg hyM (hM_deg1 y hyM) (hN1T1 hv1_0N))).2
        have hv1t2 : D v1_0 t2 = true :=
          (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv1_0N hv1_0d1 (hTsub ht2))).2
        exact free y (l + 1 + 1) (by omega) (by omega)
          (.step (hfan1.1 hv1_0N) hyv1 (.step (hfan1.2.1 (hTsub ht2)) hv1t2 wk))
      · obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hTV (b - 1) x hxB
        by_cases hxN1 : x ∈ N₁
        · exact minFan3_no_short_walk_T_to_N' (by omega) free reg hfan1 (hTsub ht2) hxN1 (by dsimp only [b] at hl; omega) wk
        · have hclx := hT1_cl x hxT1 hxN1
          have hexN1 : (outN D N₁ x).Nonempty := by
            by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
            have hsub2 : outN D V x ⊆ T₂ := fun y hy => by
              rcases mem_union.mp (hclx hy) with hyN | hyT2
              · have : y ∈ outN D N₁ x := mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩
                rw [h0] at this; exact (notMem_empty y this).elim
              · exact hyT2
            have := (reg x (hfanM.2.1 hxT1)).ge.trans (card_le_card hsub2); omega
          obtain ⟨y, hy⟩ := hexN1
          obtain ⟨hyN1, hxy⟩ := mem_outN.mp hy
          exact minFan3_no_short_walk_T_to_N' (by omega) free reg hfan1 (hTsub ht2) hyN1
            (by dsimp only [b] at hl; omega) (wk.snoc (hfan1.1 hyN1) hxy)
    rcases hbranch with ⟨v₁, hv₁, hv₁d1⟩ | ⟨x₀, hx₀, W, hW_out, hW_M, hW_T1, hW_B, hWk_ge⟩
    · -- ==================== PART B1: `v₁ ∈ outN D N₁ w`, `d^+_{N₁}(v₁) = 1`, `L' = setLayer2 D V T₂` ====================
      obtain ⟨hv₁N1, hwv₁⟩ := mem_outN.mp hv₁
      have hv₁_T2 : T₂ ⊆ outN D V v₁ := minFan3_V1_complete_T hfan1 reg hv₁N1 hv₁d1
      set L' := setLayer2 D V T₂
      have hL'1 : (L' 1).card = q + 3 - 1 := by simp only [L', setLayer2]; omega
      obtain ⟨hfloor', ⟨hc1'_le, hc1'_c2', hc2'_le, hF'_card⟩, htri'⟩ :=
        layer_system_fan_profile_q3 (L := L') (q := q) (shift := 1) (b_lim := b - 1)
          hq77 hodd free reg (by omega) (by omega) (by omega)
          (fun i hi1 _ => by
            have h1 : L' i ⊆ (Icc 1 i).biUnion L' := subset_biUnion_of_mem L' (mem_Icc.mpr ⟨hi1, le_rfl⟩)
            rw [biUnion_setLayer2 D V T₂ i hi1] at h1
            exact h1.trans (setBall2_sub hfan1.2.1 (i - 1)))
          (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T₂ i j hi1 hj1 hne)
          (fun i hi1 _ => setLayer2_step D V T₂ i hi1)
          hL'1 (fun z hz => setLayer2_two_parent hz)
      rw [show b - 1 + 1 = b by omega] at hc1'_c2' hc2'_le hF'_card htri'
      set c1' := layerFanDeltaCount D V q 3 L' (b - 1)
      set c2' := layerFanDeltaCount D V q 3 L' b
      set c1 := 1 + c1'
      set c2 := 1 + c2'
      have hB2_punc : ∀ s, 2 ≤ s → s ≤ b + 1 → setBall2 D V T₂ (s - 2) ⊆ puncture D V w s := by
        intro s hs2 hsb1 x hx
        obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hfan1.2.1 (s - 2) x hx
        have hv1t2 : D v₁ t2 = true := (mem_outN.mp (hv₁_T2 ht2)).2
        have hxne : x ≠ w := fun he => by
          subst he
          exact free v₁ (l + 1 + 1) (by omega) (by omega)
            (.step (hfan1.2.1 ht2) hv1t2 (wk.snoc (hfan1.1 hv₁N1) hwv₁))
        have hxV : x ∈ V := setBall2_sub hfan1.2.1 (s - 2) hx
        have hball : x ∈ ball D V w s :=
          mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfan1.1 hv₁N1) hwv₁ (.step (hfan1.2.1 ht2) hv1t2 wk)⟩
        rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
        exact hball.resolve_left hxne
      obtain ⟨hB2_M, hB2_T1⟩ := hB2_disj_M_T1 T₂ Subset.rfl
      have hcomb_card : ∀ s, 2 ≤ s → s ≤ b + 1 →
          s + (q + 2) + ((Icc 1 (s - 1)).biUnion L').card ≤ (puncture D V w s).card := by
        intro s hs2 hsb1
        obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM s (by omega)
        set PM := setBall2 D M (outN D M w) (s - 1)
        rw [biUnion_setLayer2 D V T₂ (s - 1) (by omega), show s - 1 - 1 = s - 2 by omega]
        have hd1 : Disjoint PM T₁ := hfanM.2.2.1.mono_left hPM_M
        have hd2 : Disjoint (PM ∪ T₁) (setBall2 D V T₂ (s - 2)) :=
          disjoint_union_left.mpr ⟨(hB2_M.symm.mono hPM_M (setBall2_mono D V T₂ (by omega))),
            (hB2_T1.symm.mono Subset.rfl (setBall2_mono D V T₂ (by omega)))⟩
        have hc := card_le_card (union_subset (union_subset hPM_p (hT1_punc s hs2)) (hB2_punc s hs2 hsb1))
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hT1card] at hc
        have hk1 : 1 ≤ (outN D M w).card := card_pos.mpr hMne
        have hsb_q : s ≤ q + 1 := by dsimp only [b] at hsb1; omega
        omega
      have hcomb_F : ∀ (A : Finset ℕ), F_full D V q ⊆ A →
          b + (T₁ ∩ A).card + (((Icc 1 (b - 1)).biUnion L') ∩ A).card ≤ (puncture D V w b ∩ A).card := by
        intro A hFA
        obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM b (by omega)
        set PM := setBall2 D M (outN D M w) (b - 1)
        rw [biUnion_setLayer2 D V T₂ (b - 1) (by omega), show b - 1 - 1 = b - 2 from Nat.sub_sub b 1 1]
        have hsub1 : PM ⊆ puncture D V w b ∩ A := fun x hx =>
          mem_inter.mpr ⟨hPM_p hx, hFA (fanN3_subset_F_full D V q (mem_fanN3 hfanM (hPM_M hx)))⟩
        have hsub2 : T₁ ∩ A ⊆ puncture D V w b ∩ A := inter_subset_inter (hT1_punc b (by omega)) Subset.rfl
        have hsub3 : setBall2 D V T₂ (b - 2) ∩ A ⊆ puncture D V w b ∩ A :=
          inter_subset_inter (hB2_punc b (by omega) (by omega)) Subset.rfl
        have hd1 : Disjoint PM (T₁ ∩ A) := hfanM.2.2.1.mono hPM_M inter_subset_left
        have hd2 : Disjoint (PM ∪ (T₁ ∩ A)) (setBall2 D V T₂ (b - 2) ∩ A) :=
          disjoint_union_left.mpr ⟨(hB2_M.symm.mono hPM_M ((setBall2_mono D V T₂ (by omega)).trans Subset.rfl)).mono_right inter_subset_left,
            (hB2_T1.symm.mono inter_subset_left (inter_subset_left.trans (setBall2_mono D V T₂ (by omega))))⟩
        have hc := card_le_card (union_subset (union_subset hsub1 hsub2) hsub3)
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc
        have hk1 : 1 ≤ (outN D M w).card := card_pos.mpr hMne
        have hb_q : b ≤ q + 1 := by dsimp only [b]; omega
        omega
      have hT1_Ff_base : q + 1 ≤ (T₁ ∩ F_full D V q).card := by
        have hsub : N₁ ⊆ T₁ ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hN1T1 hx, fanN3_subset_F_full D V q (mem_fanN3 hfan1 hx)⟩
        exact hfan1.2.2.2.1.trans (card_le_card hsub)
      have hT1_FW_base : q + 1 ≤ (T₁ ∩ (F_full D V q ∪ F_weak D V q)).card :=
        hT1_Ff_base.trans (card_le_card (inter_subset_inter Subset.rfl subset_union_left))
      have hp_b_ge : (q + 3) * b + (b - 1) - c1 ≤ (puncture D V w b).card := by
        have h1 := hfloor' (b - 1) (by omega) (by omega)
        have h2 := hcomb_card b (by omega) (by omega)
        have hmul : (q + 3) * b = (q + 3) * (b - 1) + (q + 3) := by
          rw [← Nat.mul_add_one, show b - 1 + 1 = b by omega]
        have hsub_le : 1 + c1' ≤ (q + 3) * (b - 1) := by
          have : 2 * (b - 1) ≤ (q + 3) * (b - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        dsimp only [c1, c1'] at h1 ⊢; omega
      have hp_b1_ge : (q + 3) * (b + 1) + b - c2 ≤ (puncture D V w (b + 1)).card := by
        have h1 := hfloor' b (by omega) (by omega)
        have h2 := hcomb_card (b + 1) (by omega) le_rfl
        have hmul : (q + 3) * (b + 1) = (q + 3) * b + (q + 3) := by ring
        have hsub_le : 1 + c2' ≤ (q + 3) * b :=
          one_add_le_mul_of_le_pred (le_trans (by decide) hq77) (le_trans (by decide) hb38)
            (hc1'_le.trans (Nat.sub_le _ _)) hc2'_le
        rw [Nat.add_sub_cancel] at h2
        dsimp only [c2, c2'] at h1 ⊢; omega
      have hFf_c := hcomb_F (F_full D V q) Subset.rfl
      have hFW_c := hcomb_F (F_full D V q ∪ F_weak D V q) subset_union_left
      unfold HasQ3Profile; dsimp only
      have hb_def : q / 2 = b := rfl
      simp only [hb_def]
      rcases htri' with ⟨hex, hFf⟩ | ⟨hFf, hFW⟩ | ⟨m', hm0', hmpos', hFf, hFW, h1_cl', hm'_eq⟩
      · left
        have h2 := hcomb_card b (by omega) (by omega)
        have hmul : (q + 3) * b = (q + 3) * (b - 1) + (q + 3) := by
          rw [← Nat.mul_add_one, show b - 1 + 1 = b by omega]
        have hsub_le : 1 + c1' ≤ (q + 3) * (b - 1) := by
          have : 2 * (b - 1) ≤ (q + 3) * (b - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hmul_c : (q + 1) * c2 = (q + 1) + (q + 1) * c2' := by dsimp only [c2]; ring
        exact ⟨c1, c2, by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
          by rw [hmul_c]; omega, by dsimp only [c1]; omega, hp_b1_ge⟩
      · right; left
        have hmul_c : (q + 1) * c2 = (q + 1) + (q + 1) * c2' := by dsimp only [c2]; ring
        exact ⟨c1, c2, by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
          by rw [hmul_c]; omega, by rw [hmul_c]; omega, hp_b_ge, hp_b1_ge⟩
      · right; right
        set F' := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L' i) (L' (i + 1)))
        have hpen0 : ∀ P : Prop, [Decidable P] → (if (1 : ℕ) = 2 ∧ P then 1 else 0) = 0 :=
          fun _ _ => ite_eq_right (by rintro ⟨h, _⟩; omega)
        rw [hpen0, Nat.sub_zero] at hFf hFW
        have hmul_c : (q + 2) * c2 = (q + 2) + (q + 2) * c2' := by dsimp only [c2]; ring
        by_cases h1F' : 1 ∈ F'
        · -- `1 ∈ F'`: `T₁` merges into Run #1 of `L'`, so `m = m'`, AND ALL `q + 2` of `T₁` lie in `F_full`!
          have hT1_all_Ff : q + 2 ≤ (T₁ ∩ F_full D V q).card := by
            by_cases hN1_ge2 : q + 2 ≤ N₁.card
            · exact hN1_ge2.trans (card_le_card fun x hx =>
                mem_inter.mpr ⟨hN1T1 hx, fanN3_subset_F_full D V q (mem_fanN3 hfan1 hx)⟩)
            · have hN1_eq1 : N₁.card = q + 1 := by have := hfan1.2.2.2.1; omega
              have hsdiff_pos : 0 < (T₁ \ N₁).card := by have := card_sdiff_add_card_eq_card hN1T1; omega
              obtain ⟨t0, ht0⟩ := card_pos.mp hsdiff_pos
              obtain ⟨ht0T1, ht0NotN1⟩ := mem_sdiff.mp ht0
              obtain ⟨⟨N₂, hN2L', hN2fan⟩, hL'1_cl⟩ := h1_cl' h1F'
              have ht0_Ff : t0 ∈ F_full D V q := cor22_mem_F_full (by omega) free reg hfan1 hN1_eq1
                hN2L' hN2fan
                ((minFan3_ball_disj (by omega) free reg hfan1 Subset.rfl (by decide : 1 ≤ 2) (by omega)).symm.mono_right
                  (by
                    have hsub : L' 2 ⊆ (Icc 1 2).biUnion L' := subset_biUnion_of_mem L' (by decide)
                    rw [biUnion_setLayer2 D V T₂ 2 (by decide)] at hsub; exact hsub))
                (setLayer2_disj D V T₂ 1 2 le_rfl (by decide) (by decide))
                (hL'1_cl rfl N₂ hN2L' hN2fan) (hfanM.2.1 ht0T1) ht0NotN1
                (disjoint_left.mp hT1T2 ht0T1)
                (fun hm => by
                  have hsub : L' 2 ⊆ setBall2 D V T₂ 1 := by
                    have h1 : L' 2 ⊆ (Icc 1 2).biUnion L' := subset_biUnion_of_mem L' (by decide)
                    rwa [biUnion_setLayer2 D V T₂ 2 (by decide)] at h1
                  exact disjoint_left.mp hB2_T1 (setBall2_mono D V T₂ (by omega) (hsub hm)) ht0T1)
                (hT1_cl t0 ht0T1 ht0NotN1)
              have hsub : insert t0 N₁ ⊆ T₁ ∩ F_full D V q := insert_subset
                (mem_inter.mpr ⟨ht0T1, ht0_Ff⟩)
                (fun x hx => mem_inter.mpr ⟨hN1T1 hx, fanN3_subset_F_full D V q (mem_fanN3 hfan1 hx)⟩)
              have hc := card_le_card hsub
              rw [card_insert_of_notMem ht0NotN1, hN1_eq1] at hc; exact hc
          have hT1_all_FW : q + 2 ≤ (T₁ ∩ (F_full D V q ∪ F_weak D V q)).card :=
            hT1_all_Ff.trans (card_le_card (inter_subset_inter Subset.rfl subset_union_left))
          have hc2'_pos : 1 ≤ c2' := by rw [← hF'_card]; exact card_pos.mpr ⟨1, h1F'⟩
          obtain ⟨hm'1, hm'le, hm'sum⟩ := hmpos' hc2'_pos
          have hm2_mono : min m' (c2' - m') ≤ min m' (c2 - m') := by dsimp only [c2]; omega
          exact ⟨c1, c2, m', by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
            fun h0 => by dsimp only [c2] at h0; omega,
            fun _ => ⟨hm'1, by dsimp only [c2]; omega, by dsimp only [c2]; omega⟩,
            by rw [hmul_c]; omega, by rw [hmul_c]; omega, hp_b_ge, hp_b1_ge⟩
        · -- `1 ∉ F'`: `T₁` is an isolated length-1 run, so `m = m' + 1`, `min m (c2 - m) = min (m' + 1) (c2' - m') ≥ min m' (c2' - m')`!
          have hm_sum : (m' + 1) + c2 ≤ b + 1 := by
            by_cases hc0 : c2' = 0
            · have := hm0' hc0; dsimp only [c2]; omega
            · -- Since `1 ∉ F'`, `Starts' ⊆ Icc 2 (b - 1)`, so EVERY `i ∈ Starts'` maps via `i ↦ i - 1` into `(Icc 1 (b - 1)) \ F'`!
              let Starts' := F'.filter (fun i => i = 1 ∨ i - 1 ∉ F')
              have hS'sub : Starts'.image (fun i => i - 1) ⊆ Icc 1 (b - 1) \ F' := by
                intro x hx
                obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
                obtain ⟨hiF, hcond⟩ := mem_filter.mp hi
                have hine1 : i ≠ 1 := fun h => h1F' (h ▸ hiF)
                have hiI := mem_Icc.mp (mem_filter.mp hiF).1
                exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hcond.resolve_left hine1⟩
              have hS'inj : Set.InjOn (fun i : ℕ => i - 1) (Starts' : Set ℕ) := fun x hx y hy he => by
                have hx1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
                have hy1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
                dsimp only at he; omega
              have hgc := card_le_card hS'sub
              rw [card_image_of_injOn hS'inj] at hgc
              have hS'card : Starts'.card = m' := hm'_eq.symm
              have hsdiff := card_sdiff_add_card_eq_card (show F' ⊆ Icc 1 (b - 1) from filter_subset _ _)
              rw [Nat.card_Icc] at hsdiff
              dsimp only [c2]; omega
          have hm'_le_c2' : m' ≤ c2' := by
            by_cases hc0 : c2' = 0; · rw [hm0' hc0]; omega
            · exact (hmpos' (by omega)).2.1
          have hm2_mono : min m' (c2' - m') ≤ min (m' + 1) (c2 - (m' + 1)) := by dsimp only [c2]; omega
          exact ⟨c1, c2, m' + 1, by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
            fun h0 => by dsimp only [c2] at h0; omega,
            fun _ => ⟨by omega, by dsimp only [c2]; omega, hm_sum⟩,
            by rw [hmul_c]; omega, by rw [hmul_c]; omega, hp_b_ge, hp_b1_ge⟩
    · -- ==================== PART B2: `W` + `P_M` + `T₁` + `setBall2(outN D T₂ x₀)` → Bypass A (`ExcessBOnly`)! ====================
      obtain ⟨hx₀N1, hwx₀⟩ := mem_outN.mp hx₀
      set T₂' := outN D T₂ x₀
      have hT2'_sub : T₂' ⊆ T₂ := outN_subset
      have hT2'_V : T₂' ⊆ V := hT2'_sub.trans hfan1.2.1
      have hT2'_card_ge : q ≤ T₂'.card := by
        have hdeg3 : (outN D N₁ x₀).card ≤ 3 := minFan3_outdeg_le_three (by omega) free hfan1 hx₀N1
        have hsplit : outN D V x₀ ⊆ outN D N₁ x₀ ∪ T₂' := fun y hy => by
          rcases mem_union.mp (hfan1.2.2.2.2.2.2.2 x₀ hx₀N1 hy) with hyN | hyT
          · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
        have hc := (reg x₀ (hfan1.1 hx₀N1)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
        omega
      have hT2'_card_le : T₂'.card ≤ q + 2 := (card_le_card hT2'_sub).trans hT2card.le
      set sh' := q + 3 - T₂'.card
      have hsh'3 : sh' ≤ 3 := by dsimp only [sh']; omega
      set L' := setLayer2 D V T₂'
      have hL'1 : (L' 1).card = q + 3 - sh' := by simp only [L', setLayer2, sh']; omega
      have hcl'1 : ∀ z ∈ L' 1, outN D V z ⊆ L' 1 ∪ L' 2 := fun z hz y hy => by
        have h := setLayer2_step D V T₂' 1 le_rfl z hz hy
        rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
      have hL'12 := seedLayer_hL12_q3 (by omega) free reg hsh'3
        (by simp only [setLayer2]; exact hT2'_V)
        (by simp only [setLayer2]; exact sdiff_subset.trans (setBall2_sub hT2'_V 1))
        (setLayer2_disj D V T₂' 1 2 le_rfl (by decide) (by decide)) hcl'1 hL'1
      have hfloor' := rootStratQ3_floor_ge_77 (L := L') (shift := sh') hq77 free reg hsh'3
        (fun i hi1 _ => by
          have h1 : L' i ⊆ (Icc 1 i).biUnion L' := subset_biUnion_of_mem L' (mem_Icc.mpr ⟨hi1, le_rfl⟩)
          rw [biUnion_setLayer2 D V T₂' i hi1] at h1
          exact h1.trans (setBall2_sub hT2'_V (i - 1)))
        (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T₂' i j hi1 hj1 hne)
        (fun i hi1 _ => setLayer2_step D V T₂' i hi1) (by omega) hL'12
      set c1' := layerFanDeltaCount D V q 3 L' (b - 1)
      set c2' := layerFanDeltaCount D V q 3 L' b
      set c1 := 1 + c1'
      set c2 := 1 + c2'
      have hB2'_punc : ∀ s, 2 ≤ s → s ≤ b + 1 → setBall2 D V T₂' (s - 2) ⊆ puncture D V w s := by
        intro s hs2 hsb1 x hx
        obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hT2'_V (s - 2) x hx
        obtain ⟨ht2T2, hx0t2⟩ := mem_outN.mp ht2
        have hxne : x ≠ w := fun he => by
          subst he
          exact free x₀ (l + 1 + 1) (by omega) (by omega)
            (.step (hfan1.2.1 ht2T2) hx0t2 (wk.snoc (hfan1.1 hx₀N1) hwx₀))
        have hxV : x ∈ V := setBall2_sub hT2'_V (s - 2) hx
        have hball : x ∈ ball D V w s :=
          mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfan1.1 hx₀N1) hwx₀ (.step (hfan1.2.1 ht2T2) hx0t2 wk)⟩
        rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
        exact hball.resolve_left hxne
      have hW_punc : ∀ s, 1 ≤ s → W ⊆ puncture D V w s := by
        intro s hs1 x hx
        obtain ⟨hxV, hwx⟩ := mem_outN.mp (hW_out hx)
        have hxne : x ≠ w := fun he => loopfree free (by omega) hwV (he ▸ hwx)
        have hball : x ∈ ball D V w s := mem_ball.mpr ⟨hxV, 1, hs1, .step hxV hwx (.refl x)⟩
        rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
        exact hball.resolve_left hxne
      obtain ⟨hB2'_M, hB2'_T1⟩ := hB2_disj_M_T1 T₂' hT2'_sub
      have hcomb_sz : ∀ s, b ≤ s → s ≤ b + 1 →
          (q + 3) * s + s - (1 + layerFanDeltaCount D V q 3 L' (s - 1)) ≤ (puncture D V w s).card := by
        intro s hsb hsb1
        obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM s (by omega)
        set PM := setBall2 D M (outN D M w) (s - 1)
        have hfl := hfloor' (s - 1) (by omega) (by omega)
        rw [biUnion_setLayer2 D V T₂' (s - 1) (by omega), show s - 1 - 1 = s - 2 by omega] at hfl
        have hd1 : Disjoint W PM := hW_M.mono_right hPM_M
        have hd2 : Disjoint (W ∪ PM) T₁ := disjoint_union_left.mpr ⟨hW_T1, hfanM.2.2.1.mono_left hPM_M⟩
        have hd3 : Disjoint (W ∪ PM ∪ T₁) (setBall2 D V T₂' (s - 2)) :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨hW_B.mono_right (setBall2_mono D V T₂' (by omega)),
             hB2'_M.symm.mono hPM_M (setBall2_mono D V T₂' (by omega))⟩,
            hB2'_T1.symm.mono_right (setBall2_mono D V T₂' (by omega))⟩
        have hc := card_le_card (union_subset (union_subset (union_subset (hW_punc s (by omega)) hPM_p)
          (hT1_punc s (by omega))) (hB2'_punc s (by omega) hsb1))
        rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hT1card] at hc
        have hmul : (q + 3) * s = (q + 3) * (s - 1) + (q + 3) := by
          rw [← Nat.mul_add_one, show s - 1 + 1 = s by omega]
        have hfc_le := layerFanDeltaCount_le_pred D V q 3 L' (s - 1)
        have hsub_le : sh' + layerFanDeltaCount D V q 3 L' (s - 1) ≤ (q + 3) * (s - 1) := by
          have : 2 * (s - 1) ≤ (q + 3) * (s - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hsb_q : 2 * s ≤ q + 2 := by dsimp only [b] at hsb1; omega
        omega
      -- Fan count in `P_D(w, b) ∩ F_full`: `PM(b) ⊔ N₁ ⊔ (L' fan layers)` ≥ `b + (q + 1) * (1 + c2')`!
      have hFf_ge : b + (q + 1) * c2 ≤ (puncture D V w b ∩ F_full D V q).card := by
        obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM b (by omega)
        set PM := setBall2 D M (outN D M w) (b - 1)
        set F' := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L' i) (L' (i + 1)))
        have hF'_card : F'.card = c2' := rfl
        have hdisj_F' : Set.PairwiseDisjoint (F' : Set ℕ) (fun i => L' i ∩ F_full D V q) := fun i hi j hj hne =>
          (setLayer2_disj D V T₂' i j (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp (mem_filter.mp hj).1).1 hne).mono
            inter_subset_left inter_subset_left
        have hF'_sub : F'.biUnion (fun i => L' i ∩ F_full D V q) ⊆ setBall2 D V T₂' (b - 2) ∩ F_full D V q := by
          intro x hx
          obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
          have hxB : x ∈ setBall2 D V T₂' (b - 2) := by
            rw [← show b - 1 - 1 = b - 2 by omega, ← biUnion_setLayer2 D V T₂' (b - 1) (by omega)]
            exact mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, (mem_inter.mp hxi).1⟩
          exact mem_inter.mpr ⟨hxB, (mem_inter.mp hxi).2⟩
        have hF'_ge : (q + 1) * c2' ≤ (setBall2 D V T₂' (b - 2) ∩ F_full D V q).card := by
          calc (q + 1) * c2' = ∑ _i ∈ F', (q + 1) := by rw [sum_const, hF'_card, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ F', (L' i ∩ F_full D V q).card := sum_le_sum fun i hi => by
                obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
                exact hN'fan.2.2.2.1.trans (card_le_card fun x hx =>
                  mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩)
            _ = (F'.biUnion (fun i => L' i ∩ F_full D V q)).card := (card_biUnion hdisj_F').symm
            _ ≤ (setBall2 D V T₂' (b - 2) ∩ F_full D V q).card := card_le_card hF'_sub
        have hsub1 : PM ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hPM_p hx, fanN3_subset_F_full D V q (mem_fanN3 hfanM (hPM_M hx))⟩
        have hsub2 : N₁ ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hT1_punc b (by omega) (hN1T1 hx), fanN3_subset_F_full D V q (mem_fanN3 hfan1 hx)⟩
        have hsub3 : setBall2 D V T₂' (b - 2) ∩ F_full D V q ⊆ puncture D V w b ∩ F_full D V q :=
          inter_subset_inter (hB2'_punc b (by omega) (by omega)) Subset.rfl
        have hd1 : Disjoint PM N₁ := hfanM.2.2.1.mono hPM_M hN1T1
        have hd2 : Disjoint (PM ∪ N₁) (setBall2 D V T₂' (b - 2) ∩ F_full D V q) :=
          disjoint_union_left.mpr ⟨hB2'_M.symm.mono hPM_M (inter_subset_left.trans (setBall2_mono D V T₂' (by omega))),
            hB2'_T1.symm.mono hN1T1 (inter_subset_left.trans (setBall2_mono D V T₂' (by omega)))⟩
        have hc := card_le_card (union_subset (union_subset hsub1 hsub2) hsub3)
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc
        have hk1 : 1 ≤ (outN D M w).card := card_pos.mpr hMne
        have hb_q : b ≤ q + 1 := by dsimp only [b]; omega
        have hN1ge := hfan1.2.2.2.1
        have hmul_c : (q + 1) * c2 = (q + 1) + (q + 1) * c2' := by dsimp only [c2]; ring
        omega
      unfold HasQ3Profile; dsimp only
      have hb_def : q / 2 = b := rfl
      simp only [hb_def]
      left
      have hc1'_le := layerFanDeltaCount_le_pred D V q 3 L' (b - 1)
      have hc1'_c2' := layerFanDeltaCount_mono D V q 3 L' (show b - 1 ≤ b by omega)
      have hc2'_le : c2' ≤ c1' + 1 := by
        have := layerFanDeltaCount_succ_le D V q 3 L' (b - 1)
        rwa [show b - 1 + 1 = b by omega] at this
      have hb_sz := hcomb_sz b le_rfl (by omega)
      have hb1_sz := hcomb_sz (b + 1) (by omega) le_rfl
      rw [Nat.add_sub_cancel] at hb1_sz
      exact ⟨c1, c2, by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
        by omega, by dsimp only [c1, c1'] at hb_sz ⊢; omega, by dsimp only [c2, c2'] at hb1_sz ⊢; omega⟩

set_option maxHeartbeats 800000 in
/-- **Exported Vertex Profile 3 (`z ∈ F_weak D V q`):**
Covers BOTH `IsWideFanV1` AND `IsRunStartWeak`, giving
`HasQ3Profile D V (F_full D V q) (F_weak D V q) q (q / 2 - 4) (q / 2 - 3) 0 (q / 2 + 5) z`! -/
theorem F_weak_profile_q3_ge_77 {D : CH.Digraph} {V : Finset ℕ} {q z : ℕ}
    (hq77 : 77 ≤ q) (hodd : q % 2 = 1) (free : QFree D V q)
    (reg : ∀ u ∈ V, (outN D V u).card = q + 3) (hz : z ∈ F_weak D V q) :
    HasQ3Profile D V (F_full D V q) (F_weak D V q) q (q / 2 - 4) (q / 2 - 3) 0 (q / 2 + 5) z := by
  classical
  set b := q / 2
  have hb38 : 38 ≤ b := by dsimp only [b]; omega
  obtain ⟨hzSdiff, hbranch⟩ := mem_filter.mp hz
  have hzV : z ∈ V := (mem_sdiff.mp hzSdiff).1
  rcases hbranch with ⟨N₀, T₀, hwide, hzN, hzd1⟩ |
      ⟨T_seed, Q_b, Q_b1, hTseed_V, hTseed_lo, hTseed_hi, hQb_p, hQb1_p, hB_p, hB1_p,
       hQb_d, hQb1_d, hQb_c, hQb1_c, hQb_f⟩
  · -- ==================== PART A: `IsWideFanV1 D V q z` ====================
    let Tz := outN D T₀ z
    have hTz_sub_T : Tz ⊆ T₀ := outN_subset
    have hTz_sub_V : Tz ⊆ V := hTz_sub_T.trans hwide.2.1
    have hTz_card : Tz.card = q + 2 := by
      have hout_eq : outN D V z = outN D N₀ z ∪ Tz := by
        ext y; simp only [mem_union, Tz, mem_outN]
        constructor
        · intro ⟨hyV, hzy⟩
          rcases mem_union.mp (hwide.2.2.2.2.2.2 z hzN (mem_outN.mpr ⟨hyV, hzy⟩)) with hyN | hyT
          · exact Or.inl ⟨hyN, hzy⟩
          · exact Or.inr ⟨hyT, hzy⟩
        · rintro (⟨hyN, hzy⟩ | ⟨hyT, hzy⟩)
          · exact ⟨hwide.1 hyN, hzy⟩
          · exact ⟨hwide.2.1 hyT, hzy⟩
      have hdisj_NT : Disjoint (outN D N₀ z) Tz := hwide.2.2.1.mono outN_subset outN_subset
      have hc := reg z hzV
      rw [hout_eq, card_union_of_disjoint hdisj_NT, hzd1] at hc; omega
    set L := setLayer2 D V Tz
    have hL1 : (L 1).card = q + 3 - 1 := by simp only [L, setLayer2]; omega
    obtain ⟨hfloor, ⟨hc1_le, hc1_c2, hc2_le, _⟩, htri⟩ :=
      layer_system_fan_profile_q3 (L := L) (q := q) (shift := 1) (b_lim := b)
        hq77 hodd free reg (by omega) (by omega) le_rfl
        (fun i hi1 _ => by
          have h1 : L i ⊆ (Icc 1 i).biUnion L := subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, le_rfl⟩)
          rw [biUnion_setLayer2 D V Tz i hi1] at h1
          exact h1.trans (setBall2_sub hTz_sub_V (i - 1)))
        (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V Tz i j hi1 hj1 hne)
        (fun i hi1 _ => setLayer2_step D V Tz i hi1)
        hL1 (fun x hx => setLayer2_two_parent hx)
    set c1 := layerFanDeltaCount D V q 3 L b
    set c2 := layerFanDeltaCount D V q 3 L (b + 1)
    have hball_disj : ∀ s, 1 ≤ s → s ≤ b + 1 → Disjoint (setBall2 D V Tz (s - 1)) N₀ :=
      fun s hs1 hsb1 => wideFan4_ball_disj (by omega) free reg hwide hTz_sub_T hs1 (by dsimp only [b] at hsb1; omega)
    have hball_sub_punc : ∀ s, 1 ≤ s → s ≤ b + 1 → setBall2 D V Tz (s - 1) ⊆ puncture D V z s := by
      intro s hs1 hsb1 x hx
      obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hTz_sub_V (s - 1) x hx
      have hzt : D z t = true := (mem_outN.mp ht).2
      have hxne : x ≠ z := fun he => disjoint_left.mp (hball_disj s hs1 hsb1) hx (he ▸ hzN)
      have hxV : x ∈ V := setBall2_sub hTz_sub_V (s - 1) hx
      have hball : x ∈ ball D V z s := mem_ball.mpr ⟨hxV, l + 1, by omega, .step (hTz_sub_V ht) hzt wk⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hball
      exact hball.resolve_left hxne
    have hcomb_card : ∀ s, 1 ≤ s → s ≤ b + 1 →
        s + ((Icc 1 s).biUnion L).card ≤ (puncture D V z s).card := by
      intro s hs1 hsb1
      rw [biUnion_setLayer2 D V Tz s hs1]
      have hsub1 : puncture D N₀ z s ⊆ puncture D V z s :=
        (minFan2_internal_puncture_sub hwide.1 hzN).trans inter_subset_left
      have hsub2 := hball_sub_punc s hs1 hsb1
      have hdisj_pn : Disjoint (puncture D N₀ z s) (setBall2 D V Tz (s - 1)) :=
        (hball_disj s hs1 hsb1).symm.mono (fun x hx => puncture_sub hzN hx) Subset.rfl
      have hc := card_le_card (union_subset hsub1 hsub2)
      rw [card_union_of_disjoint hdisj_pn] at hc
      have hint := wideFan4_internal_puncture_ge (by omega) free hwide hzN s hs1 (by rw [hzd1]; omega)
      rw [hzd1] at hint; omega
    have hsub_A : ∀ (A : Finset ℕ), (((Icc 1 b).biUnion L) ∩ A).card ≤ (puncture D V z b ∩ A).card := by
      intro A
      rw [biUnion_setLayer2 D V Tz b (by omega)]
      exact card_le_card (inter_subset_inter (hball_sub_punc b (by omega) (by omega)) Subset.rfl)
    have hp_b_ge : (q + 3) * b + (b - 4) - c1 ≤ (puncture D V z b).card := by
      have h1 := hfloor b (by omega) (by omega)
      have h2 := hcomb_card b (by omega) (by omega)
      have hsub_le : 1 + c1 ≤ (q + 3) * b :=
        one_add_le_mul_of_le_pred (le_trans (by decide) hq77) (le_trans (by decide) hb38) hc1_le (Nat.le_succ c1)
      omega
    have hp_b1_ge : (q + 3) * (b + 1) + (b - 3) - c2 ≤ (puncture D V z (b + 1)).card := by
      have h1 := hfloor (b + 1) (by omega) le_rfl
      have h2 := hcomb_card (b + 1) (by omega) le_rfl
      have hsub_le : 1 + c2 ≤ (q + 3) * (b + 1) :=
        one_add_le_mul_succ_of_le_pred (le_trans (by decide) hq77) hc1_le hc2_le
      omega
    have hFf_sub := hsub_A (F_full D V q)
    have hFW_sub := hsub_A (F_full D V q ∪ F_weak D V q)
    unfold HasQ3Profile; dsimp only
    have hb_def : q / 2 = b := rfl
    simp only [hb_def]
    rcases htri with ⟨hex, hFf⟩ | ⟨hFf, hFW⟩ | ⟨m, hm0, hmpos, hFf, hFW, _, _⟩
    · left
      have h2 := hcomb_card b (by omega) (by omega)
      have hsub_le : 1 + c1 ≤ (q + 3) * b :=
        one_add_le_mul_of_le_pred (le_trans (by decide) hq77) (le_trans (by decide) hb38) hc1_le (Nat.le_succ c1)
      exact ⟨c1, c2, hc1_le, hc1_c2, hc2_le, by omega, by omega, hp_b1_ge⟩
    · right; left
      exact ⟨c1, c2, hc1_le, hc1_c2, hc2_le, by omega, by omega, hp_b_ge, hp_b1_ge⟩
    · right; right
      have hpen0 : ∀ P : Prop, [Decidable P] → (if (1 : ℕ) = 2 ∧ P then 1 else 0) = 0 :=
        fun _ _ => ite_eq_right (by rintro ⟨h, _⟩; omega)
      rw [hpen0, Nat.sub_zero] at hFf hFW
      exact ⟨c1, c2, m, hc1_le, hc1_c2, hc2_le, hm0, hmpos, by omega, by omega, hp_b_ge, hp_b1_ge⟩
  · -- ==================== PART B: `IsRunStartWeak D V q z` ====================
    have hb_def : q / 2 = b := rfl
    have hq_eq : q = 2 * b + 1 := by dsimp only [b]; omega
    simp only [hb_def] at hQb_p hQb1_p hB_p hB1_p hQb_d hQb1_d hQb_c hQb1_c hQb_f
    set sh' := q + 3 - T_seed.card
    have hsh'1 : 1 ≤ sh' := by dsimp only [sh']; omega
    have hsh'3 : sh' ≤ 3 := by dsimp only [sh']; omega
    set L' := setLayer2 D V T_seed
    have hL'1 : (L' 1).card = q + 3 - sh' := by simp only [L', setLayer2, sh']; omega
    obtain ⟨hfloor', ⟨hc1'_le, hc1'_c2', hc2'_le, hF'_card⟩, htri'⟩ :=
      layer_system_fan_profile_q3 (L := L') (q := q) (shift := sh') (b_lim := b - 1)
        hq77 hodd free reg hsh'3 (by omega) (by omega)
        (fun i hi1 _ => by
          have h1 : L' i ⊆ (Icc 1 i).biUnion L' := subset_biUnion_of_mem L' (mem_Icc.mpr ⟨hi1, le_rfl⟩)
          rw [biUnion_setLayer2 D V T_seed i hi1] at h1
          exact h1.trans (setBall2_sub hTseed_V (i - 1)))
        (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T_seed i j hi1 hj1 hne)
        (fun i hi1 _ => setLayer2_step D V T_seed i hi1)
        hL'1 (fun x hx => setLayer2_two_parent hx)
    rw [show b - 1 + 1 = b by omega] at hc1'_c2' hc2'_le hF'_card htri'
    set c1' := layerFanDeltaCount D V q 3 L' (b - 1)
    set c2' := layerFanDeltaCount D V q 3 L' b
    set c1 := 1 + c1'
    set c2 := 1 + c2'
    have hcard_b : Q_b.card + ((Icc 1 (b - 1)).biUnion L').card ≤ (puncture D V z b).card := by
      rw [biUnion_setLayer2 D V T_seed (b - 1) (by omega), show b - 1 - 1 = b - 2 from Nat.sub_sub b 1 1]
      have hc := card_le_card (union_subset hQb_p hB_p)
      rwa [card_union_of_disjoint hQb_d] at hc
    have hcard_b1 : Q_b1.card + ((Icc 1 b).biUnion L').card ≤ (puncture D V z (b + 1)).card := by
      rw [biUnion_setLayer2 D V T_seed b (by omega)]
      have hc := card_le_card (union_subset hQb1_p hB1_p)
      rwa [card_union_of_disjoint hQb1_d] at hc
    have hcomb_F : ∀ (A : Finset ℕ), F_full D V q ⊆ A →
        b + (((Icc 1 (b - 1)).biUnion L') ∩ A).card ≤ (puncture D V z b ∩ A).card := by
      intro A hFA
      rw [biUnion_setLayer2 D V T_seed (b - 1) (by omega), show b - 1 - 1 = b - 2 from Nat.sub_sub b 1 1]
      have hsub1 : Q_b ∩ fanN3 D V q ⊆ puncture D V z b ∩ A := fun x hx =>
        mem_inter.mpr ⟨hQb_p (mem_inter.mp hx).1, hFA (fanN3_subset_F_full D V q (mem_inter.mp hx).2)⟩
      have hsub2 : setBall2 D V T_seed (b - 2) ∩ A ⊆ puncture D V z b ∩ A :=
        inter_subset_inter hB_p Subset.rfl
      have hdisj : Disjoint (Q_b ∩ fanN3 D V q) (setBall2 D V T_seed (b - 2) ∩ A) :=
        hQb_d.mono inter_subset_left inter_subset_left
      have hc := card_le_card (union_subset hsub1 hsub2)
      rw [card_union_of_disjoint hdisj] at hc; omega
    have hmul_b : (q + 3) * b = (q + 3) * (b - 1) + (q + 3) := by
      rw [← Nat.mul_add_one, show b - 1 + 1 = b by omega]
    have hmul_b1 : (q + 3) * (b + 1) = (q + 3) * b + (q + 3) := by ring
    have hsub_le1 : sh' + c1' ≤ (q + 3) * (b - 1) :=
      (by omega : sh' + c1' ≤ 2 * (b - 1)).trans (Nat.mul_le_mul_right (b - 1) (by omega))
    have hsub_le2 : sh' + c2' ≤ (q + 3) * b :=
      (by omega : sh' + c2' ≤ 2 * b).trans (Nat.mul_le_mul_right b (by omega))
    have hp_b_ge : (q + 3) * b + (b - 4) - c1 ≤ (puncture D V z b).card := by
      have h1 := hfloor' (b - 1) (by omega) (by omega)
      dsimp only [c1, c1', sh'] at h1 hQb_c hsub_le1 hmul_b hcard_b ⊢; omega
    have hp_b1_ge : (q + 3) * (b + 1) + (b - 3) - c2 ≤ (puncture D V z (b + 1)).card := by
      have h1 := hfloor' b (by omega) (by omega)
      dsimp only [c2, c2', sh'] at h1 hQb1_c hsub_le2 hmul_b1 hcard_b1 ⊢; omega
    have hFf_c := hcomb_F (F_full D V q) Subset.rfl
    have hFW_c := hcomb_F (F_full D V q ∪ F_weak D V q) subset_union_left
    unfold HasQ3Profile; dsimp only
    simp only [hb_def]
    rcases htri' with ⟨hex, hFf⟩ | ⟨hFf, hFW⟩ | ⟨m', hm0', hmpos', hFf, hFW, _, hm'_eq⟩
    · left
      have hmul_c : (q + 1) * c2 = (q + 1) + (q + 1) * c2' := by dsimp only [c2]; ring
      exact ⟨c1, c2, by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
        by rw [hmul_c]; omega,
        by dsimp only [c1, c1', sh'] at hex hQb_c hsub_le1 hmul_b hcard_b ⊢; omega, hp_b1_ge⟩
    · right; left
      have hmul_c : (q + 1) * c2 = (q + 1) + (q + 1) * c2' := by dsimp only [c2]; ring
      exact ⟨c1, c2, by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
        by rw [hmul_c]; omega,
        by rw [hmul_c]; omega, hp_b_ge, hp_b1_ge⟩
    · right; right
      set F' := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L' i) (L' (i + 1)))
      have hFf_lo : (q + 2) * c2' - m' - min m' (c2' - m') - 1 ≤ (((Icc 1 (b - 1)).biUnion L') ∩ F_full D V q).card := by
        split_ifs at hFf <;> omega
      have hFW_lo : (q + 2) * c2' - m' - 1 ≤ (((Icc 1 (b - 1)).biUnion L') ∩ (F_full D V q ∪ F_weak D V q)).card := by
        split_ifs at hFW <;> omega
      have hmul_c : (q + 2) * c2 = (q + 2) + (q + 2) * c2' := by dsimp only [c2]; ring
      by_cases h1F' : 1 ∈ F'
      · have hc2'_pos : 1 ≤ c2' := by rw [← hF'_card]; exact card_pos.mpr ⟨1, h1F'⟩
        obtain ⟨hm'1, hm'le, hm'sum⟩ := hmpos' hc2'_pos
        have hm2_mono : min m' (c2' - m') ≤ min m' (c2 - m') := by dsimp only [c2]; omega
        -- Deficit from drop #1 (`q + 2 - b = b + 3`) + `pen1 ≤ 1` = `b + 4 ≤ b + 5`!
        exact ⟨c1, c2, m', by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
          fun h0 => by dsimp only [c2] at h0; omega,
          fun _ => ⟨hm'1, by dsimp only [c2]; omega, by dsimp only [c2]; omega⟩,
          by rw [hmul_c]; omega,
          by rw [hmul_c]; omega, hp_b_ge, hp_b1_ge⟩
      · have hm_sum : (m' + 1) + c2 ≤ b + 1 := by
          by_cases hc0 : c2' = 0
          · have := hm0' hc0; dsimp only [c2]; omega
          · let Starts' := F'.filter (fun i => i = 1 ∨ i - 1 ∉ F')
            have hS'sub : Starts'.image (fun i => i - 1) ⊆ Icc 1 (b - 1) \ F' := by
              intro x hx
              obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
              obtain ⟨hiF, hcond⟩ := mem_filter.mp hi
              have hine1 : i ≠ 1 := fun h => h1F' (h ▸ hiF)
              have hiI := mem_Icc.mp (mem_filter.mp hiF).1
              exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hcond.resolve_left hine1⟩
            have hS'inj : Set.InjOn (fun i : ℕ => i - 1) (Starts' : Set ℕ) := fun x hx y hy he => by
              have hx1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
              have hy1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
              dsimp only at he; omega
            have hgc := card_le_card hS'sub
            rw [card_image_of_injOn hS'inj] at hgc
            have hS'card : Starts'.card = m' := hm'_eq.symm
            have hsdiff := card_sdiff_add_card_eq_card (show F' ⊆ Icc 1 (b - 1) from filter_subset _ _)
            rw [Nat.card_Icc] at hsdiff
            dsimp only [c2]; omega
        have hm'_le_c2' : m' ≤ c2' := by
          by_cases hc0 : c2' = 0; · rw [hm0' hc0]; omega
          · exact (hmpos' (by omega)).2.1
        have hm2_mono : min m' (c2' - m') ≤ min (m' + 1) (c2 - (m' + 1)) := by dsimp only [c2]; omega
        exact ⟨c1, c2, m' + 1, by dsimp only [c1]; omega, by dsimp only [c1, c2]; omega, by dsimp only [c1, c2]; omega,
          fun h0 => by dsimp only [c2] at h0; omega,
          fun _ => ⟨by omega, by dsimp only [c2]; omega, hm_sum⟩,
          by rw [hmul_c]; omega,
          by rw [hmul_c]; omega, hp_b_ge, hp_b1_ge⟩

end LeanCH.Subdiagonal
