import checkpoints.subdiagonal.EvenSubdiag3

/-!
# Unconditional Even-`q` & All-`q` Third Subdiagonal Closure (`EvenSubdiag3Uncond`)

Supplies the complete, 100% unconditional even-`q` (`6000 ≤ q`) structural construction of
`EvenQ3DischargingBundle D V q`, sealing:
- `chdegAt_subdiag3_even_ge_6000 : ∀ {q : ℕ}, 6000 ≤ q → Even q → CHdegAt q (q + 3)`
- `chdegAt_subdiag3_ge_6000 : ∀ {q : ℕ}, 6000 ≤ q → CHdegAt q (q + 3)` (BOTH odd AND even `q`!)

Zero edits to `Subdiag3Struct.lean` or `TiltedBallWalkQ3Odd.lean`: all parity-free lemmas are
reused directly, while even-`q` `SuperRelV` certificates (`e_next ≤ 7`, `IsWideFan11`), excess-7
Pillars 1–3, `F_weak ⊆ F_weak_even`, the zero-`T_mid` 6-bucket partition, `VnV1lo` stationarity,
and `Universal Monotone Rank` across `V0 ∪ Vmid_fan ∪ Vmid_nonfan` live cleanly here.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

namespace LeanCH.Subdiagonal

/-! ### 1. Wide Fans (`IsWideFan11`), Peeling (`triBudget ≤ 66`), & Even-`q` Excess-Drop Kill (`e_next ≤ 7`) -/

/-- Wide excess fan `N' ⊆ L_i` with `q + 4 ≤ |N'| ≤ q + 11`, `|T| = q + 2`, strongly connected,
and `outN D V z ⊆ N' ∪ T` for all `z ∈ N'`. -/
def IsWideFan11 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (N' T : Finset ℕ) : Prop :=
  N' ⊆ V ∧ T ⊆ V ∧ Disjoint N' T ∧
  q + 4 ≤ N'.card ∧ N'.card ≤ q + 11 ∧ T.card = q + 2 ∧
  (∀ x ∈ N', ∀ y ∈ N', ∃ m, Walk D N' x y m) ∧
  (∀ z ∈ N', outN D V z ⊆ N' ∪ T)

/-- Layer pair `(N, T)` contains a wide fan `IsWideFan11 D V q N' T` with `N' ⊆ N`. -/
def HasWideFan11 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (N T : Finset ℕ) : Prop :=
  ∃ N' ⊆ N, IsWideFan11 D V q N' T

theorem wideFan11_sinkFree {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hfan : IsWideFan11 D V q N' T) :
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

/-- In any wide fan `N'` (`|N'| ≤ q + 11`), `CH(q, 2)` forces `q - 10 ≤ |V₁(N')|` and `|N' \ V₁(N')| ≤ 21`. -/
theorem wideFan11_V1_card_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq20 : 20 ≤ q) (free : QFree D V q) (hfan : IsWideFan11 D V q N' T) :
    let V1 := N'.filter (fun w => (outN D N' w).card = 1)
    q - 10 ≤ V1.card ∧ (N' \ V1).card ≤ 21 := by
  intro V1
  have hmin1 := wideFan11_sinkFree hfan
  have hN'ne : N'.Nonempty := card_pos.mp (by have := hfan.2.2.2.1; omega)
  have hdef := LeanCH.AboveDiagonal.deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) (by omega))
    (free.mono_set hfan.1) hmin1 hN'ne
  have hsum_eq : ∑ x ∈ N', (2 - (outN D N' x).card) = V1.card := by
    have hpt : ∀ x ∈ N', 2 - (outN D N' x).card = if (outN D N' x).card = 1 then 1 else 0 := by
      intro x hx; have := hmin1 x hx; split_ifs <;> omega
    rw [sum_congr rfl hpt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq] at hdef
  have hN'lo := hfan.2.2.2.1
  have hN'hi := hfan.2.2.2.2.1
  have hsdiff : (N' \ V1).card + V1.card = N'.card :=
    card_sdiff_add_card_eq_card (filter_subset _ N')
  exact ⟨by omega, by omega⟩

private theorem bfs_nonempty_of_le_even {D : CH.Digraph} {W : Finset ℕ} {u : ℕ} (hu : u ∈ W) :
    ∀ {L i}, i ≤ L → (bfs D W u L).Nonempty → (bfs D W u i).Nonempty
  | 0, i, hi, hne => by rw [Nat.le_zero.mp hi]; exact hne
  | L + 1, i, hi, hne => by
      by_cases heq : i = L + 1
      · rw [heq]; exact hne
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨p, hp, _⟩ := bfs_parent hu (by omega : 1 ≤ L + 1) hz
        rw [Nat.add_sub_cancel] at hp
        exact bfs_nonempty_of_le_even hu (by omega) ⟨p, hp⟩

theorem wideFan11_dist_V1_le {D : CH.Digraph} {V N' T : Finset ℕ} {q x : ℕ}
    (hq30 : 30 ≤ q) (free : QFree D V q) (hfan : IsWideFan11 D V q N' T) (hx : x ∈ N') :
    ∃ v₁ ∈ N', (outN D N' v₁).card = 1 ∧ ∃ m ≤ 21, Walk D N' x v₁ m := by
  let V1 := N'.filter (fun w => (outN D N' w).card = 1)
  obtain ⟨hV1ge, hHle⟩ : q - 10 ≤ V1.card ∧ (N' \ V1).card ≤ 21 :=
    wideFan11_V1_card_ge (by omega) free hfan
  classical
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < V1.card)
  have hex : ∃ l, (ball D N' x l ∩ V1).Nonempty := by
    obtain ⟨l, wk⟩ := hfan.2.2.2.2.2.2.1 x hx v0 (mem_filter.mp hv0).1
    exact ⟨l, v0, mem_inter.mpr ⟨mem_ball.mpr ⟨(mem_filter.mp hv0).1, l, le_rfl, wk⟩, hv0⟩⟩
  let d := Nat.find hex
  obtain ⟨v₁, hv₁⟩ := Nat.find_spec hex
  obtain ⟨hv₁B, hv₁V1⟩ := mem_inter.mp hv₁
  have hd_le21 : d ≤ 21 := by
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
                card_pos.mpr (bfs_nonempty_of_le_even hx (by have := mem_range.mp hi; omega) ⟨v₁, hv₁Layer⟩)
      omega
  obtain ⟨_, m, hmd, wk⟩ := mem_ball.mp hv₁B
  exact ⟨v₁, (mem_filter.mp hv₁V1).1, (mem_filter.mp hv₁V1).2, m, by omega, wk⟩

theorem wideFan11_V1_complete_T {D : CH.Digraph} {V N' T : Finset ℕ} {q v₁ : ℕ}
    (hfan : IsWideFan11 D V q N' T) (reg : ∀ u ∈ V, (outN D V u).card = q + 3)
    (hv₁ : v₁ ∈ N') (hd1 : (outN D N' v₁).card = 1) :
    T ⊆ outN D V v₁ := by
  have hTcard := hfan.2.2.2.2.2.1
  have hsub : outN D V v₁ ⊆ outN D N' v₁ ∪ T := fun y hy => by
    rcases mem_union.mp (hfan.2.2.2.2.2.2.2 v₁ hv₁ hy) with hyN | hyT
    · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
    · exact mem_union_right _ hyT
  have hdisj : Disjoint (outN D N' v₁) T := hfan.2.2.1.mono_left outN_subset
  have hc1 := reg v₁ (hfan.1 hv₁)
  have hc_un : (outN D N' v₁ ∪ T).card = q + 3 := by
    rw [card_union_of_disjoint hdisj, hd1, hTcard]; omega
  have heq : outN D V v₁ = outN D N' v₁ ∪ T := eq_of_subset_of_card_le hsub (by omega)
  rw [heq]; exact subset_union_right

theorem wideFan11_ball_disj {D : CH.Digraph} {V N' T T₀ : Finset ℕ} {q s : ℕ}
    (hq60 : 60 ≤ q) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + 3)
    (hfan : IsWideFan11 D V q N' T) (hT₀ : T₀ ⊆ T)
    (hs1 : 1 ≤ s) (hsq : s ≤ q / 2 + 1) :
    Disjoint (setBall2 D V T₀ (s - 1)) N' := by
  refine disjoint_left.mpr fun x hxB hxN => ?_
  obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk (hT₀.trans hfan.2.1) (s - 1) x hxB
  obtain ⟨v₁, hv₁N, hv₁d1, r, hr21, wkr⟩ := wideFan11_dist_V1_le (by omega) free hfan hxN
  have hv₁t : D v₁ t = true := (mem_outN.mp (wideFan11_V1_complete_T hfan reg hv₁N hv₁d1 (hT₀ ht))).2
  exact free t (l + r + 1) (by omega) (by omega) ((wk.append (wkr.mono hfan.1)).snoc (hfan.2.1 (hT₀ ht)) hv₁t)

theorem wideFan11_internal_puncture_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q w s : ℕ}
    (hq20 : 20 ≤ q) (free : QFree D V q) (hfan : IsWideFan11 D V q N' T) (hw : w ∈ N')
    (hs1 : 1 ≤ s) (hsq : s ≤ q / 2 + 1) :
    s ≤ (puncture D N' w s).card := by
  have hfreeN : QFree D N' q := free.mono_set hfan.1
  have hmin1 := wideFan11_sinkFree hfan
  have hne : (outN D N' w).Nonempty := card_pos.mp (hmin1 w hw)
  have hgrow := setBall2_sinkFree_card_ge hfreeN outN_subset hne (s - 1)
    (fun r _ x hx => hmin1 x (setBall2_sub outN_subset r hx))
  have hsub : setBall2 D N' (outN D N' w) (s - 1) ⊆ puncture D N' w s := by
    intro x hx
    obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk outN_subset (s - 1) x hx
    have hwt : D w t = true := (mem_outN.mp ht).2
    have hxN : x ∈ N' := setBall2_sub outN_subset (s - 1) hx
    have hxne : x ≠ w := fun he => by
      subst he
      exact hfreeN x (l + 1) (by omega) (by omega) (.step (mem_outN.mp ht).1 hwt wk)
    have hb : x ∈ ball D N' w s := mem_ball.mpr ⟨hxN, l + 1, by omega, .step (mem_outN.mp ht).1 hwt wk⟩
    rw [ball_eq_insert_puncture hw s, mem_insert] at hb
    exact hb.resolve_left hxne
  have hc1 : 1 ≤ (outN D N' w).card := card_pos.mpr hne
  have hle := hgrow.trans (card_le_card hsub)
  have h1 : s ≤ min (q + 1) ((outN D N' w).card + 1 * (s - 1)) := by omega
  exact h1.trans hle

theorem wideFan11_disjoint_minFan3 {D : CH.Digraph} {V T N11 N3 : Finset ℕ} {q : ℕ}
    (hwide : IsWideFan11 D V q N11 T) (hmin3 : IsMinFanDelta D V q 3 N3 T) :
    Disjoint N11 N3 := by
  classical
  refine disjoint_left.mpr fun x hx11 hx3 => ?_
  have hsub11 : N11 ⊆ N3 := by
    intro y hy11
    obtain ⟨m, wk⟩ := hwide.2.2.2.2.2.2.1 x hx11 y hy11
    have hstay : ∀ {a c k}, a ∈ N3 → Walk D N11 a c k → c ∈ N3 := by
      intro a c k ha w
      induction w with
      | refl _ => exact ha
      | @step a₀ b₀ c₀ k₀ hb₀ ha0b _ ih =>
        have hb₀NT := hmin3.2.2.2.2.2.2.2 a₀ ha (mem_outN.mpr ⟨hwide.1 hb₀, ha0b⟩)
        rcases mem_union.mp hb₀NT with hb3 | hbT
        · exact ih hb3
        · exact (disjoint_left.mp hwide.2.2.1 hb₀ hbT).elim
    exact hstay hx3 wk
  have := card_le_card hsub11
  have := hwide.2.2.2.1
  have := hmin3.2.2.2.2.1
  omega

private def triBudgetQ3Even (q m : ℕ) : ℕ :=
  (m - q) * (m - q + 1) / 2

private theorem triBudgetQ3Even_mono {q m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    triBudgetQ3Even q m₁ ≤ triBudgetQ3Even q m₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private theorem triBudgetQ3Even_step {q m : ℕ} (hqm : q < m) :
    triBudgetQ3Even q (m - 1) + (m - q) = triBudgetQ3Even q m := by
  unfold triBudgetQ3Even
  set j := m - q
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have hm1 : m - 1 - q = j - 1 := by dsimp only [j]; omega
  rw [hm1, show j - 1 + 1 = j by omega]
  have hid : (j - 1) * j + 2 * j = j * (j + 1) := by
    cases j with
    | zero => omega
    | succ j' => simp only [Nat.add_sub_cancel]; ring
  rw [← hid, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Sharp Sink-SCC greedy peeling at `Δ = 3` under `¬ HasMinFanDelta` AND `¬ HasWideFan11`:
at `loss = 0` and `N.card ≤ q + 11`, total retained cross-arc budget is at most `66`
(`triBudgetQ3Even q (q + 11) = 11 * 12 / 2 = 66`). For `(N.card - 1) / q ≤ loss`, delegates to
`closed_shell_retained_budget_le_sq`. -/
theorem closed_shell_retained_budget_of_no_wideFan11
    {D : CH.Digraph} {V U N T : Finset ℕ} {q d h loss : ℕ}
    (free : QFree D V q) (hq20 : 20 ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V) (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 3 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 3 ≤ (outN D V z).card)
    (noMinFan : ¬ HasMinFanDelta D V q 3 N T)
    (noWideFan11 : ¬ HasWideFan11 D V q N T)
    (nq : N.card ≤ q * q) (hsize : h ≤ N.card) (width : N.card - h + d ≤ q + 3)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ q + 11))
    (d1 : 1 ≤ d) (short : T.card + loss < q + 3) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) +
          (if loss = 0 ∧ q < N.card then 66
           else peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  have hsafe_branch : (N.card - 1) / q ≤ loss →
      ∃ S ⊆ N, S.card = h ∧
        (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
        (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
          U.card + h + h * (d - (loss + 1)) +
            (if loss = 0 ∧ q < N.card then 66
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
            (∑ z ∈ S, (outN D (N \ S) z).card) ≤ triBudgetQ3Even q N.card - triBudgetQ3Even q (N.card - i) := by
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
                · exact noWideFan11 ⟨K, hKsub.trans hMsub, hKV, tv, nt.mono_left (hKsub.trans hMsub),
                    by omega, by omega, hTcard, hKsc, hKout⟩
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
              triBudgetQ3Even q N.card - triBudgetQ3Even q (N.card - (i + 1)) := by
            rw [show S' = insert w S from rfl, sum_insert hwNotS, hdiff_eq]
            have hmonoS : ∑ z ∈ S, (outN D (M.erase w) z).card ≤ ∑ z ∈ S, (outN D M z).card :=
              sum_le_sum fun z _ => card_le_card fun y hy =>
                mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            have hstep_tri : triBudgetQ3Even q (N.card - (i + 1)) + (if q < M.card then M.card - q else 0) =
                triBudgetQ3Even q (N.card - i) := by
              by_cases hMgtq : q < M.card
              · rw [ite_eq_left hMgtq]
                have hst := triBudgetQ3Even_step (q := q) (m := M.card) hMgtq
                rw [show N.card - (i + 1) = M.card - 1 by omega, show N.card - i = M.card by omega]
                exact hst
              · rw [ite_eq_right hMgtq, Nat.add_zero]
                unfold triBudgetQ3Even
                have h1 : N.card - (i + 1) - q = 0 := by omega
                have h2 : N.card - i - q = 0 := by omega
                rw [h1, h2]
            have htri_le : triBudgetQ3Even q (N.card - i) ≤ triBudgetQ3Even q N.card :=
              triBudgetQ3Even_mono (by omega)
            change ∑ z ∈ S, (outN D M z).card ≤ _ at hScross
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
      have hsum_def : ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤ h * (d - 1) + 66 := by
        rw [sum_union hUS_disj, sum_eq_zero hU_zero, Nat.zero_add]
        have h1 := sum_le_sum hS_pt
        rw [sum_add_distrib, sum_const, hScard, smul_eq_mul] at h1
        have htri_le : triBudgetQ3Even q N.card ≤ 66 := by
          calc triBudgetQ3Even q N.card ≤ triBudgetQ3Even q (q + 11) := triBudgetQ3Even_mono hNle
            _ = 66 := by unfold triBudgetQ3Even; rw [Nat.add_sub_cancel_left]
        omega
      refine ⟨S, hSN, hScard, hUS_pos, ?_⟩
      rw [ite_eq_left ⟨rfl, hqN⟩, hUS_card, Nat.zero_add]
      omega

/-- Exact deficiency completion bill for `Δ = 3` under `¬ HasMinFanDelta ∧ ¬ HasWideFan11`. -/
def billQ3Even (q loss nCard d : ℕ) : ℕ :=
  let h := max 1 (nCard + d - (q + 3))
  h + h * (d - (loss + 1)) +
    (if loss = 0 ∧ q < nCard then 66
     else peelCap q nCard - peelCap q (nCard - h))

def deltaQ3REven (q k R nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoSubdiag q (q + 3) d R P (k - j) - billQ3Even q loss nCard d

def gSuperQ3Even (q k b nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  max (ellTrue (q + 3) k (q - b) nCard loss P j) (deltaQ3REven q k (q - b) nCard loss d P j) +
  max (ellTrue (q + 3) k b nCard loss P j) (deltaQ3REven q k b nCard loss d P j)

theorem gSuperQ3Even_antitone_j {q k b nCard loss d : ℕ} {P : ℕ → ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ q + 3)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gSuperQ3Even q k b nCard loss d P j₂ ≤ gSuperQ3Even q k b nCard loss d P j₁ := by
  unfold gSuperQ3Even deltaQ3REven
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle)
      (Nat.sub_le_sub_right (dpMonoSubdiag_mono_t _ _ _ _ _ (by omega)) _))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle)
      (Nat.sub_le_sub_right (dpMonoSubdiag_mono_t _ _ _ _ _ (by omega)) _))

private theorem walk_in_layers_even {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 2 →
      y ∈ (Icc 1 j).biUnion L → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) y x m)
  | 0, j, y, _, _, _, hy, .refl _ => ⟨by simpa using hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        have hv1 := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; have := (mem_Icc.mp hi).2; omega⟩, hva⟩
      have hrec := walk_in_layers_even stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by simpa [show j + 1 + m = j + (m + 1) by omega] using hrec.1, fun hle => ?_⟩
      have hv_fin : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_fin hvy (by simpa [show j + 1 + m = j + (m + 1) by omega] using hrec.2 (by omega))

private theorem walk_into_US_even {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j y x}, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V y x m → Walk D ((Icc 1 k).biUnion L ∪ S) y x m
  | 0, _, _, _, _, _, _, _, .refl _ => .refl _
  | 1, j, y, x, _, _, _, hx, .step _ hyx (.refl _) => .step hx hyx (.refl x)
  | m + 2, j, y, x, hj1, hjm, hy, hx, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        have hv1 := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; have := (mem_Icc.mp hi).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step (mem_union_left _ hvU) hvy (walk_into_US_even stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_even {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (heMem : ∀ u ∈ U, e u ∈ Uc) (hFarc : ∀ u v, F (e u) (e v) = D u v) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl _ => .refl _
  | _, _, _, .step hb hab w => .step (heMem _ hb) (by rw [hFarc]; exact hab) (lift_walk_even heMem hFarc w)

private theorem proj_walk_even {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hpV : ∀ x ∈ Uc, p x ∈ V) (hFarc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {x y m}, Walk F Uc x y m → Walk D V (p x) (p y) m
  | _, _, _, .refl _ => .refl _
  | _, _, _, .step hb hab w => .step (hpV _ hb) (by rw [← hFarc]; exact hab) (proj_walk_even hpV hFarc w)

theorem closed_layer_super_relV_sum_q3_noWideFan11 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b loss d : ℕ} {P : ℕ → ℕ}
    (free : QFree D V q) (hq20 : 20 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (hd2 : 2 ≤ d) (hdq : d ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 3 ≤ (outN D V v).card)
    (noMinFan : ¬ HasMinFanDelta D V q 3 (L (k + 1)) (L (k + 2)))
    (noWideFan11 : ¬ HasWideFan11 D V q (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 3)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + 11)) :
    ∑ j ∈ Icc 1 k, (L j).card * gSuperQ3Even q k b (L (k + 1)).card loss d P j ≤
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
      have hx_in := (walk_in_layers_even stepL m j z x hj1 (by omega) hz_in hw).1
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
          have hx_in := (walk_in_layers_even stepL m j z x hj1 (by omega) hz_in hw).1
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
          have hx_in := (walk_in_layers_even stepL m j z x hj1 (by omega) hz_in hw).1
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
      deltaQ3REven q k R N.card loss d P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq
    let h := max 1 (N.card + d - (q + 3))
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_of_no_wideFan11 (U := U) (N := N) (T := T)
        (q := q) (d := d) (h := h) (loss := loss) free hq20
        hNV hTV hUN hNT hclosedU hclosedN
        (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noMinFan noWideFan11
        nq hdh (by dsimp only [h]; omega) hsafe_or (by omega) short
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billQ3Even q loss N.card d := by
      dsimp only [billQ3Even, h] at hcost ⊢; omega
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
        have ⟨hw_in, hwkU⟩ := walk_in_layers_even stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_even heMem hFarc_e hwkUS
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
        have hmem := (walk_in_layers_even stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hmem
          by_cases hak : a ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hwa⟩)
          · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from haeq ▸ hwa
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_even stepL hj1 (by omega) hz_in hwUS hwk
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_even heMem hFarc_e hwkUS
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
      have hwk := proj_walk_even hpV hFarc (bfs_depth m (eMap w) hwm)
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
    unfold deltaQ3REven; dsimp only [t] at hdp; omega
  have hrel_disj : ∀ z ∈ U, Disjoint (U.filter (fun x => RelV D V b x z))
      (U.filter (fun x => RelV D V (q - b) z x)) := by
    intro z _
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
  calc ∑ j ∈ Icc 1 k, (L j).card * gSuperQ3Even q k b N.card loss d P j
      = ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, gSuperQ3Even q k b N.card loss d P j :=
          sum_congr rfl fun j _ => by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun x => RelV D V (q - b) z x)).card +
          (U.filter (fun x => RelV D V b z x)).card) :=
          sum_le_sum fun j hj => sum_le_sum fun z hz => by
            unfold gSuperQ3Even
            have hqb_e := houtR_ell (q - b) (by omega) (by omega) j hj z hz
            have hqb_d := houtR_delta (q - b) (by omega) (by omega) j hj z hz
            have hb_e  := houtR_ell b hb1 hbq j hj z hz
            have hb_d  := houtR_delta b hb1 hbq j hj z hz
            exact Nat.add_le_add (max_le hqb_e hqb_d) (max_le hb_e hb_d)
    _ = ∑ z ∈ U, ((U.filter (fun x => RelV D V (q - b) z x)).card +
          (U.filter (fun x => RelV D V b z x)).card) :=
          (sum_biUnion hdisj_Icc).symm
    _ ≤ U.card * (U.card - 1) := hsym_le

theorem low_depth_q3_noWideFan11_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss dL : ℕ}
    (free : QFree D V q) (hq20 : 20 ≤ q) (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 3 ≤ (outN D V v).card)
    (noMinFan : ¬ HasMinFanDelta D V q 3 (L (k + 1)) (L (k + 2)))
    (noWideFan11 : ¬ HasWideFan11 D V q (L (k + 1)) (L (k + 2)))
    (hdL1 : 1 ≤ dL) (hdLq : dL ≤ q)
    (hNpos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + 11))
    (hbud : ((Icc 1 k).biUnion L).card + billQ3Even q loss (L (k + 1)).card dL ≤ q * dL) :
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
  obtain ⟨S, sn, sc, hpos, hcost⟩ :=
    closed_shell_retained_budget_of_no_wideFan11 (U := U) (N := N) (T := T)
      (q := q) (d := dL) (h := h) (loss := loss) free hq20
      hNV hTV hUN hNT hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noMinFan noWideFan11
      nq hdh (by dsimp only [h]; omega) hsafe_or hdL1 hshort
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  obtain ⟨F, Uc, eMap, _, hFfree, hFdeg, hUcsz, _, heMem, _, _, _⟩ :=
    exists_deficiency_completion_proj (d := dL) (free.mono_set hUSV) hpos
  obtain ⟨s0, hs0⟩ := card_pos.mp (show 0 < S.card by dsimp only [h] at sc; omega)
  have hbig := above_diagonal_all (q := q) (r := dL) hdLq F Uc ⟨eMap s0, heMem s0 (mem_union_right _ hs0)⟩ hFdeg hFfree
  dsimp only [billQ3Even, h, U, N] at hbud hcost hUcsz
  omega

private theorem sum_range_linear_even (n : ℕ) :
    2 * ∑ t ∈ range n, (t : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private theorem sum_range_sq_even (n : ℕ) :
    6 * ∑ t ∈ range n, (t : ℤ) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private theorem sum_Ico_phi8s_even {s1 rp b8 X1 Y1 : ℤ} {m1 m2 : ℕ} {g : ℕ → ℤ}
    (hm : m1 ≤ m2)
    (hg : ∀ t ∈ Ico m1 m2, b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * s1 ^ 2 * rp * (t : ℤ) ≤ 8 * s1 ^ 2 * g t) :
    6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
      3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
      Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
        (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)) ≤
    48 * s1 ^ 2 * ∑ t ∈ Ico m1 m2, g t := by
  have hsum := sum_le_sum hg
  have hexp : ∀ t ∈ Ico m1 m2, b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * s1 ^ 2 * rp * (t : ℤ) =
      (b8 - X1 ^ 2) + (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * (t : ℤ) - Y1 ^ 2 * (t : ℤ) ^ 2 := fun _ _ => by ring
  rw [sum_congr rfl hexp, sum_sub_distrib, sum_add_distrib, sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have hmul6 := mul_le_mul_of_nonneg_left hsum (by decide : (0 : ℤ) ≤ 6)
  have hlin1 := sum_range_linear_even m1
  have hlin2 := sum_range_linear_even m2
  have hsq1 := sum_range_sq_even m1
  have hsq2 := sum_range_sq_even m2
  have hsp1 : (∑ t ∈ range m1, (t : ℤ)) + (∑ t ∈ Ico m1 m2, (t : ℤ)) = ∑ t ∈ range m2, (t : ℤ) :=
    sum_range_add_sum_Ico (fun t : ℕ => (t : ℤ)) hm
  have hsp2 : (∑ t ∈ range m1, (t : ℤ) ^ 2) + (∑ t ∈ Ico m1 m2, (t : ℤ) ^ 2) = ∑ t ∈ range m2, (t : ℤ) ^ 2 :=
    sum_range_add_sum_Ico (fun t : ℕ => (t : ℤ) ^ 2) hm
  have hcardZ : ((m2 - m1 : ℕ) : ℤ) = (m2 : ℤ) - (m1 : ℤ) := Nat.cast_sub hm
  rw [hcardZ] at hmul6
  linear_combination hmul6 - 3 * (2 * X1 * Y1 - 16 * s1 ^ 2 * rp) * (hlin2 - hlin1 + 2 * hsp1) +
    Y1 ^ 2 * (hsq2 - hsq1 + 6 * hsp2)

/-- Even-`q` peak bound (`6000 ≤ q`, `e_next ≤ 7`):
`(r * (q - 4) + 15) ^ 2 ≤ 4 * (2 * (q + 2) * (2 * u) - 1) * (r ^ 2 - 56)`. -/
private theorem q3_peak_bound_even_6000 {q : ℕ} (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) :
    let u := q / 12
    let r : ℤ := ((q + 3 : ℕ) : ℤ)
    (r * ((q : ℤ) - 4) + 15) ^ 2 ≤ 4 * (2 * ((q + 2 : ℕ) : ℤ) * ((2 * u : ℕ) : ℤ) - 1) * (r ^ 2 - 56) := by
  intro u r
  have hrem : q % 12 = 0 ∨ q % 12 = 2 ∨ q % 12 = 4 ∨ q % 12 = 6 ∨ q % 12 = 8 ∨ q % 12 = 10 := by omega
  set v : ℤ := (u : ℤ) - 500
  have hv : 0 ≤ v := by dsimp only [v, u]; omega
  have huZ : (u : ℤ) = v + 500 := by dsimp only [v]; ring
  rcases hrem with hr | hr | hr | hr | hr | hr
  · have hqZ : (q : ℤ) = 12 * (v + 500) := by dsimp only [v, u]; omega
    have hpos : (0 : ℤ) ≤ 6912 * v ^ 4 + 13845888 * v ^ 3 + 10400823696 * v ^ 2 +
        3472407694280 * v + 434733923140179 := by positivity
    dsimp only [r]; push_cast; rw [hqZ, huZ]
    linarith [show 4 * (2 * (12 * (v + 500) + 2) * (2 * (v + 500)) - 1) * ((12 * (v + 500) + 3) ^ 2 - 56) -
        ((12 * (v + 500) + 3) * (12 * (v + 500) - 4) + 15) ^ 2 =
        6912 * v ^ 4 + 13845888 * v ^ 3 + 10400823696 * v ^ 2 + 3472407694280 * v + 434733923140179 by ring]
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 2 := by dsimp only [v, u]; omega
    have hpos : (0 : ℤ) ≤ 6912 * v ^ 4 + 13845888 * v ^ 3 + 10400830416 * v ^ 2 +
        3472414413176 * v + 434735602588099 := by positivity
    dsimp only [r]; push_cast; rw [hqZ, huZ]
    linarith [show 4 * (2 * (12 * (v + 500) + 2 + 2) * (2 * (v + 500)) - 1) * ((12 * (v + 500) + 2 + 3) ^ 2 - 56) -
        ((12 * (v + 500) + 2 + 3) * (12 * (v + 500) + 2 - 4) + 15) ^ 2 =
        6912 * v ^ 4 + 13845888 * v ^ 3 + 10400830416 * v ^ 2 + 3472414413176 * v + 434735602588099 by ring]
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 4 := by dsimp only [v, u]; omega
    have hpos : (0 : ℤ) ≤ 6912 * v ^ 4 + 13845888 * v ^ 3 + 10400834832 * v ^ 2 +
        3472418828136 * v + 434736706067803 := by positivity
    dsimp only [r]; push_cast; rw [hqZ, huZ]
    linarith [show 4 * (2 * (12 * (v + 500) + 4 + 2) * (2 * (v + 500)) - 1) * ((12 * (v + 500) + 4 + 3) ^ 2 - 56) -
        ((12 * (v + 500) + 4 + 3) * (12 * (v + 500) + 4 - 4) + 15) ^ 2 =
        6912 * v ^ 4 + 13845888 * v ^ 3 + 10400834832 * v ^ 2 + 3472418828136 * v + 434736706067803 by ring]
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 6 := by dsimp only [v, u]; omega
    have hpos : (0 : ℤ) ≤ 6912 * v ^ 4 + 13845888 * v ^ 3 + 10400836944 * v ^ 2 +
        3472420937624 * v + 434737232810811 := by positivity
    dsimp only [r]; push_cast; rw [hqZ, huZ]
    linarith [show 4 * (2 * (12 * (v + 500) + 6 + 2) * (2 * (v + 500)) - 1) * ((12 * (v + 500) + 6 + 3) ^ 2 - 56) -
        ((12 * (v + 500) + 6 + 3) * (12 * (v + 500) + 6 - 4) + 15) ^ 2 =
        6912 * v ^ 4 + 13845888 * v ^ 3 + 10400836944 * v ^ 2 + 3472420937624 * v + 434737232810811 by ring]
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 8 := by dsimp only [v, u]; omega
    have hpos : (0 : ℤ) ≤ 6912 * v ^ 4 + 13845888 * v ^ 3 + 10400836752 * v ^ 2 +
        3472420740104 * v + 434737182048259 := by positivity
    dsimp only [r]; push_cast; rw [hqZ, huZ]
    linarith [show 4 * (2 * (12 * (v + 500) + 8 + 2) * (2 * (v + 500)) - 1) * ((12 * (v + 500) + 8 + 3) ^ 2 - 56) -
        ((12 * (v + 500) + 8 + 3) * (12 * (v + 500) + 8 - 4) + 15) ^ 2 =
        6912 * v ^ 4 + 13845888 * v ^ 3 + 10400836752 * v ^ 2 + 3472420740104 * v + 434737182048259 by ring]
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 10 := by dsimp only [v, u]; omega
    have hpos : (0 : ℤ) ≤ 6912 * v ^ 4 + 13845888 * v ^ 3 + 10400834256 * v ^ 2 +
        3472418234040 * v + 434736553010899 := by positivity
    dsimp only [r]; push_cast; rw [hqZ, huZ]
    linarith [show 4 * (2 * (12 * (v + 500) + 10 + 2) * (2 * (v + 500)) - 1) * ((12 * (v + 500) + 10 + 3) ^ 2 - 56) -
        ((12 * (v + 500) + 10 + 3) * (12 * (v + 500) + 10 - 4) + 15) ^ 2 =
        6912 * v ^ 4 + 13845888 * v ^ 3 + 10400834256 * v ^ 2 + 3472418234040 * v + 434736553010899 by ring]

set_option maxHeartbeats 800000 in
/-- Pure-`ℤ` residue-mod-12 polynomial positivity core for `q3_pair_sum_cert_even_6000` (`e_next ≤ 7`, `bill_const = 66`). -/
private theorem q3_pair_sum_poly_strict_even_6000 {q : ℕ} (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) :
    let u := q / 12
    let d := 3 * u
    let s := d - 1
    let m1 := u - 1
    let m2 := 2 * u
    let r : ℤ := ((q + 3 : ℕ) : ℤ)
    let rp : ℤ := ((q + 2 : ℕ) : ℤ)
    let X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
    let Y1 : ℤ := 2 * (rp - (s : ℤ))
    let billA : ℤ := (d : ℤ) * ((d : ℤ) + 8) + 66
    let b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * billA) - (s : ℤ) ^ 2
    48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 4) * (2 * r + (q : ℤ) - 4 + 28) + 4 * r ^ 2) <
      4 * rp * (48 * (s : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s : ℤ) - 2 * billA) -
          (s : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) +
        (6 * ((m2 : ℤ) - (m1 : ℤ)) * (b8 - X1 ^ 2) +
          3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1) - (m1 : ℤ) * ((m1 : ℤ) - 1)) -
          Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1) -
            (m1 : ℤ) * ((m1 : ℤ) - 1) * (2 * (m1 : ℤ) - 1)))) := by
  intro u d s m1 m2 r rp X1 Y1 billA b8
  have hrem : q % 12 = 0 ∨ q % 12 = 2 ∨ q % 12 = 4 ∨ q % 12 = 6 ∨ q % 12 = 8 ∨ q % 12 = 10 := by omega
  set v : ℤ := (u : ℤ) - 500
  have hv : 0 ≤ v := by dsimp only [v, u]; omega
  have hm1Z : (m1 : ℤ) = (u : ℤ) - 1 := by dsimp only [m1, u]; omega
  have hm2Z : (m2 : ℤ) = 2 * (u : ℤ) := by dsimp only [m2]; push_cast; ring
  have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
  have hsZ : (s : ℤ) = 3 * (u : ℤ) - 1 := by dsimp only [s, d, u]; omega
  have hrZ : r = (q : ℤ) + 3 := by dsimp only [r]; push_cast; ring
  have hrpZ : rp = (q : ℤ) + 2 := by dsimp only [rp]; push_cast; ring
  have huZ : (u : ℤ) = v + 500 := by dsimp only [v]; ring
  dsimp only [b8, billA, X1, Y1]
  rw [hm1Z, hm2Z, hdZ, hsZ, hrZ, hrpZ, huZ]
  rcases hrem with hr | hr | hr | hr | hr | hr
  · have hqZ : (q : ℤ) = 12 * (v + 500) := by dsimp only [v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 1394931456 * v ^ 5 + 1737723563136 * v ^ 4 +
        1154518489879632 * v ^ 3 + 431456710115087664 * v ^ 2 +
        85993544273363490864 * v + 7141291146863829448272 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 2 := by dsimp only [v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 1395254592 * v ^ 5 + 1738529704416 * v ^ 4 +
        1155322931546176 * v ^ 3 + 431858080695645504 * v ^ 2 +
        86093674244013085952 * v + 7151282865367166986464 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 4 := by dsimp only [v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 1395577728 * v ^ 5 + 1739335926720 * v ^ 4 +
        1156127534808240 * v ^ 3 + 432259572133528656 * v ^ 2 +
        86193844387347980112 * v + 7161279591321826028016 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 6 := by dsimp only [v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 1395900864 * v ^ 5 + 1740142230048 * v ^ 4 +
        1156932299665440 * v ^ 3 + 432661184428097760 * v ^ 2 +
        86294054703016843680 * v + 7171281324663981723648 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 8 := by dsimp only [v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 1396224000 * v ^ 5 + 1740948614400 * v ^ 4 +
        1157737226117392 * v ^ 3 + 433062917578713456 * v ^ 2 +
        86394305190668346992 * v + 7181288065329809224080 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 10 := by dsimp only [v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) < 466560 * v ^ 6 + 1396547136 * v ^ 5 + 1741755079776 * v ^ 4 +
        1158542314163712 * v ^ 3 + 433464771584736384 * v ^ 2 +
        86494595849951160384 * v + 7191299813255483680032 := by positivity
    rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)

set_option maxHeartbeats 800000 in
/-- Shared even-`q` `SuperRelV` pair-sum certificate (`6000 ≤ q`, `e_next ≤ 7`, `billA = d*(d + 8) + 66`). -/
theorem q3_pair_sum_cert_even_6000 {q : ℕ} {g : ℕ → ℤ} (hq6000 : 6000 ≤ q) (heven : q % 2 = 0)
    (hg : ∀ t < 2 * (q / 12),
      ((dpMonoSubdiag q (q + 3) (3 * (q / 12)) (q - q / 2) (pLinC (q + 3) 1) t : ℤ) +
        (dpMonoSubdiag q (q + 3) (3 * (q / 12)) (q / 2) (pLinC (q + 3) 1) t : ℤ)) -
        2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
        2 * (((3 * (q / 12) : ℕ) : ℤ) * (((3 * (q / 12) : ℕ) : ℤ) + 8) + 66) ≤ g t) :
    ((q + 3 : ℕ) : ℤ) * ((q : ℤ) - 4) * (2 * ((q + 3 : ℕ) : ℤ) + (q : ℤ) - 4 + 28) +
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
  set billA : ℤ := (d : ℤ) * ((d : ℤ) + 8) + 66
  have hu500 : 500 ≤ u := by dsimp only [u]; omega
  have hd1500 : 1500 ≤ d := by dsimp only [d]; omega
  have hs1499 : 1499 ≤ s := by dsimp only [s]; omega
  have hm1_le_m2 : m1 ≤ m2 := by dsimp only [m1, m2]; omega
  have hS1 : ∀ t < m1,
      ((q : ℤ) * (s : ℤ) - 2 * billA - 2 * (s : ℤ) * (t : ℤ)) ≤ g t := by
    intro t ht
    have hcap : (q + 3 - 1) * t + d + (a - (t + 1)) * (d - 1) + (d - 1 - 1) * d ≤ q * d := by
      have hta : t + 1 ≤ a := by dsimp only [a, b, m1]; omega
      zify [show 1 ≤ q + 3 by omega, hta, show 1 ≤ d by omega, show 1 ≤ d - 1 by omega]
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
      have haZ : 2 * (a : ℤ) = (q : ℤ) := by dsimp only [a, b]; omega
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
      rw [Nat.cast_add, Nat.cast_mul, hsZ]; norm_num
    rw [hsub, hsZ, hqcast] at hdp
    dsimp only [d, b, a, rp, billA] at hdp hgt ⊢
    linarith
  have hsum1 : 48 * (s : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s : ℤ) - 2 * billA) -
        (s : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1)) ≤
      48 * (s : ℤ) ^ 2 * ∑ t ∈ range m1, g t := by
    have h1 := sum_le_sum fun t ht => hS1 t (mem_range.mp ht)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h1
    have hlin := sum_range_linear_even m1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 48 * (s : ℤ) ^ 2)
    linear_combination hmul + 48 * (s : ℤ) ^ 2 * (s : ℤ) * hlin
  set X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
  set Y1 : ℤ := 2 * (rp - (s : ℤ))
  set b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * billA) - (s : ℤ) ^ 2
  have hS2 : ∀ t ∈ Ico m1 m2,
      b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) ≤ 8 * (s : ℤ) ^ 2 * g t := by
    intro t ht
    have htm2 : t < m2 := (mem_Ico.mp ht).2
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
      have ha_le : (a : ℤ) ≤ 6 * (u : ℤ) + 6 := by dsimp only [a, b, u]; omega
      have ht_le : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
      have hq_lo : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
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
    have hid_g : 8 * (s : ℤ) ^ 2 * (Sdp - 2 * rp * (t : ℤ) - 2 - 2 * billA) =
        8 * (s : ℤ) ^ 2 * Sdp - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) -
          8 * (s : ℤ) ^ 2 * (2 + 2 * billA) := by ring
    have hid_b8 : b8 = 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) -
        8 * (s : ℤ) ^ 2 * (2 + 2 * billA) - (s : ℤ) ^ 2 := by
      dsimp only [b8]; ring
    dsimp only [Sdp, d, a, b, rp, billA] at hmul hid_g ⊢
    linarith
  have hsum2 := sum_Ico_phi8s_even hm1_le_m2 hS2
  have hsplit : (∑ t ∈ range m1, g t) + (∑ t ∈ Ico m1 m2, g t) = ∑ t ∈ range m2, g t :=
    sum_range_add_sum_Ico g hm1_le_m2
  have hsum_tot :
      48 * (s : ℤ) ^ 2 * ((m1 : ℤ) * ((q : ℤ) * (s : ℤ) - 2 * billA) -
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
  have hstrict := q3_pair_sum_poly_strict_even_6000 hq6000 heven
  have hmul_lt : 48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 4) * (2 * r + (q : ℤ) - 4 + 28) + 4 * r ^ 2) <
      48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by
    have hid : 4 * rp * (48 * (s : ℤ) ^ 2 * ∑ t ∈ range m2, g t) =
        48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by ring
    dsimp only [u, d, s, m1, m2, r, rp, X1, Y1, billA, b8] at hstrict hmul_rp hid ⊢
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt (by positivity : (0 : ℤ) ≤ 48 * (s : ℤ) ^ 2)

set_option maxHeartbeats 800000 in
/-- Pure-`ℤ` residue-mod-12 polynomial positivity core for `q3_caseC_phi_cert_even_6000` (`e_next ≤ 7`). -/
private theorem q3_caseC_phi_poly_strict_even_6000 {q d : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (hdlo : 3 * (q / 12) ≤ d) (hdhi : d ≤ q / 2) :
    let u := q / 12
    let s := d - 1
    let m2 := 2 * u
    let r : ℤ := ((q + 3 : ℕ) : ℤ)
    let rp : ℤ := ((q + 2 : ℕ) : ℤ)
    let X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
    let Y1 : ℤ := 2 * (rp - (s : ℤ))
    let billC : ℤ := 3 * (d : ℤ) + 3 * (u : ℤ) + 40
    let b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * billC) - (s : ℤ) ^ 2
    48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 4) * (2 * r + (q : ℤ) - 4 + 32 + 4 * (d : ℤ)) +
        4 * ((d : ℤ) + 7) * ((d : ℤ) + 8)) <
      4 * rp * (6 * (m2 : ℤ) * (b8 - X1 ^ 2) +
        3 * (2 * X1 * Y1 - 16 * (s : ℤ) ^ 2 * rp) * ((m2 : ℤ) * ((m2 : ℤ) - 1)) -
        Y1 ^ 2 * ((m2 : ℤ) * ((m2 : ℤ) - 1) * (2 * (m2 : ℤ) - 1))) := by
  intro u s m2 r rp X1 Y1 billC b8
  set v : ℤ := (u : ℤ) - 500
  have hv : 0 ≤ v := by dsimp only [v, u]; omega
  set y : ℤ := (d : ℤ) - 3 * (u : ℤ)
  have hy0 : 0 ≤ y := by dsimp only [y]; omega
  have hdZ : (d : ℤ) = 3 * (u : ℤ) + y := by dsimp only [y]; ring
  have hsZ : (s : ℤ) = 3 * (u : ℤ) + y - 1 := by dsimp only [s, y, u]; omega
  have hm2Z : (m2 : ℤ) = 2 * (u : ℤ) := by dsimp only [m2]; push_cast; ring
  have hrZ : r = (q : ℤ) + 3 := by dsimp only [r]; push_cast; ring
  have hrpZ : rp = (q : ℤ) + 2 := by dsimp only [rp]; push_cast; ring
  have huZ : (u : ℤ) = v + 500 := by dsimp only [v]; ring
  have hrem : q % 12 = 0 ∨ q % 12 = 2 ∨ q % 12 = 4 ∨ q % 12 = 6 ∨ q % 12 = 8 ∨ q % 12 = 10 := by omega
  dsimp only [b8, billC, X1, Y1]
  rw [hdZ, hsZ, hm2Z, hrZ, hrpZ, huZ]
  rcases hrem with hr | hr | hr | hr | hr | hr
  · have hqZ : (q : ℤ) = 12 * (v + 500) := by dsimp only [v, u]; omega
    set z : ℤ := 3 * (v + 500) - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 3540661632 * v ^ 5 + 4419331049088 * v ^ 4 + 2941888021131168 * v ^ 3 +
          1101582498064379712 * v ^ 2 + 219991246760003636256 * v + 18305486937302890136832) +
        (1257984 * v ^ 5 + 3140992512 * v ^ 4 + 3137022492672 * v ^ 3 + 1566524972032128 * v ^ 2 +
          391134358528227264 * v + 39063715840081613760) * y +
        (411648 * v ^ 4 + 822475264 * v ^ 3 + 616240360896 * v ^ 2 + 205207912876448 * v +
          25625274214233792) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 65622912 * v ^ 2 + 32790907968 * v + 5461725983808) +
        y ^ 3 * (2304 * v ^ 2 + 2304384 * v + 576192192) * z := by positivity
    dsimp only [z] at hpos; rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 2 := by dsimp only [v, u]; omega
    set z : ℤ := 3 * (v + 500) + 1 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 3541079808 * v ^ 5 + 4420374453888 * v ^ 4 + 2942929390169600 * v ^ 3 +
          1102102164422765952 * v ^ 2 + 220120908739565723392 * v + 18318427667291373704448) +
        (1257984 * v ^ 5 + 3141449472 * v ^ 4 + 3137934909568 * v ^ 3 + 1567208156785728 * v ^ 2 +
          391361710610124032 * v + 39092087804629998144) * y +
        (411648 * v ^ 4 + 822626816 * v ^ 3 + 616467411648 * v ^ 2 + 205321299486976 * v +
          25644148831498176) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 65641728 * v ^ 2 + 32809715136 * v + 5466425567232) +
        y ^ 3 * (2304 * v ^ 2 + 2304768 * v + 576384192) * z := by positivity
    dsimp only [z] at hpos; rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 4 := by dsimp only [v, u]; omega
    set z : ℤ := 3 * (v + 500) + 2 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 3541497984 * v ^ 5 + 4421417921664 * v ^ 4 + 2943970884608352 * v ^ 3 +
          1102621924417691712 * v ^ 2 + 220250601793427388384 * v + 18331372264334766181248) +
        (1257984 * v ^ 5 + 3141906432 * v ^ 4 + 3138847399680 * v ^ 3 + 1567891450960896 * v ^ 2 +
          391589117201568576 * v + 39120468820560306624) * y +
        (411648 * v ^ 4 + 822778368 * v ^ 3 + 616694485440 * v ^ 2 + 205434709069152 * v +
          25663029174570816) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 65660544 * v ^ 2 + 32828526144 * v + 5471127069120) +
        y ^ 3 * (2304 * v ^ 2 + 2305152 * v + 576576192) * z := by positivity
    dsimp only [z] at hpos; rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 6 := by dsimp only [v, u]; omega
    set z : ℤ := 3 * (v + 500) + 3 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 3541916160 * v ^ 5 + 4422461452416 * v ^ 4 + 2945012504442048 * v ^ 3 +
          1103141778041021568 * v ^ 2 + 220380325917485240256 * v + 18344320727743228072320) +
        (1257984 * v ^ 5 + 3142363392 * v ^ 4 + 3139759963008 * v ^ 3 + 1568574854553024 * v ^ 2 +
          391816578297902208 * v + 39148858886695209024) * y +
        (411648 * v ^ 4 + 822929920 * v ^ 3 + 616921582272 * v ^ 2 + 205548141620672 * v +
          25681915242292800) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 65679360 * v ^ 2 + 32847340992 * v + 5475830489472) +
        y ^ 3 * (2304 * v ^ 2 + 2305536 * v + 576768192) * z := by positivity
    dsimp only [z] at hpos; rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 8 := by dsimp only [v, u]; omega
    set z : ℤ := 3 * (v + 500) + 4 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 3542334336 * v ^ 5 + 4423505046144 * v ^ 4 + 2946054249665312 * v ^ 3 +
          1103661725284620096 * v ^ 2 + 220510081107635888032 * v + 18357273056826919882752) +
        (1257984 * v ^ 5 + 3142820352 * v ^ 4 + 3140672599552 * v ^ 3 + 1569258367557504 * v ^ 2 +
          392044093894466240 * v + 39177258001857375168) * y +
        (411648 * v ^ 4 + 823081472 * v ^ 3 + 617148702144 * v ^ 2 + 205661597139232 * v +
          25700807033505216) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 65698176 * v ^ 2 + 32866159680 * v + 5480535828288) +
        y ^ 3 * (2304 * v ^ 2 + 2305920 * v + 576960192) * z := by positivity
    dsimp only [z] at hpos; rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)
  · have hqZ : (q : ℤ) = 12 * (v + 500) + 10 := by dsimp only [v, u]; omega
    set z : ℤ := 3 * (v + 500) + 5 - y
    have hz : 0 ≤ z := by dsimp only [z, y, v, u]; omega
    rw [hqZ]
    have hpos : (0 : ℤ) <
        (1181952 * v ^ 6 + 3542752512 * v ^ 5 + 4424548702848 * v ^ 4 + 2947096120272768 * v ^ 3 +
          1104181766140351872 * v ^ 2 + 220639867359775940736 * v + 18370229250896002117632) +
        (1257984 * v ^ 5 + 3143277312 * v ^ 4 + 3141585309312 * v ^ 3 + 1569941989969728 * v ^ 2 +
          392271663986601984 * v + 39205666164869474880) * y +
        (411648 * v ^ 4 + 823233024 * v ^ 3 + 617375845056 * v ^ 2 + 205775075622528 * v +
          25719704547049152) * y ^ 2 +
        y ^ 3 * (43776 * v ^ 3 + 65716992 * v ^ 2 + 32884982208 * v + 5485243085568) +
        y ^ 3 * (2304 * v ^ 2 + 2306304 * v + 577152192) * z := by positivity
    dsimp only [z] at hpos; rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by ring)

set_option maxHeartbeats 800000 in
private theorem q3_caseC_phi_cert_even_6000 {q d : ℕ} {g : ℕ → ℤ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (hdlo : 3 * (q / 12) ≤ d) (hdhi : d ≤ q / 2)
    (hg : ∀ t < 2 * (q / 12),
      ((dpMonoSubdiag q (q + 3) d (q - q / 2) (pLinC (q + 3) 1) t : ℤ) +
        (dpMonoSubdiag q (q + 3) d (q / 2) (pLinC (q + 3) 1) t : ℤ)) -
        2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
        2 * (3 * (d : ℤ) + 3 * ((q / 12 : ℕ) : ℤ) + 40) ≤ g t) :
    ((q + 3 : ℕ) : ℤ) * ((q : ℤ) - 4) * (2 * ((q + 3 : ℕ) : ℤ) + (q : ℤ) - 4 + 32 + 4 * (d : ℤ)) +
      4 * ((d : ℤ) + 7) * ((d : ℤ) + 8) <
      4 * (((q + 2 : ℕ) : ℤ) * ∑ t ∈ range (2 * (q / 12)), g t) := by
  set u := q / 12
  set s := d - 1
  set m2 := 2 * u
  set b := q / 2
  set a := q - b
  set r : ℤ := ((q + 3 : ℕ) : ℤ)
  set rp : ℤ := ((q + 2 : ℕ) : ℤ)
  set billC : ℤ := 3 * (d : ℤ) + 3 * (u : ℤ) + 40
  set X1 : ℤ := 2 * (s : ℤ) ^ 2 + (4 - (q : ℤ)) * (s : ℤ) + 2 * ((q : ℤ) - 1) * (d : ℤ)
  set Y1 : ℤ := 2 * (rp - (s : ℤ))
  set b8 : ℤ := 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ) - 2 - 2 * billC) - (s : ℤ) ^ 2
  have hu500 : 500 ≤ u := by dsimp only [u]; omega
  have hd1500 : 1500 ≤ d := by omega
  have hs1499 : 1499 ≤ s := by dsimp only [s]; omega
  have hS : ∀ t ∈ Ico 0 m2,
      b8 - (X1 - Y1 * (t : ℤ)) ^ 2 - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) ≤ 8 * (s : ℤ) ^ 2 * g t := by
    intro t ht
    have htm2 : t < m2 := (mem_Ico.mp ht).2
    have hM0_le : (q + 3 - 1) * t + d ≤ q * d := by
      zify [show 1 ≤ q + 3 by omega]
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
      have hdloZ : 3 * (u : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdlo
      have htZ : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
      nlinarith
    have hcap_s : (d - 1) * d ≤ q * d - ((q + 3 - 1) * t + d) := by
      have htot : (d - 1) * d + ((q + 3 - 1) * t + d) ≤ q * d := by
        zify [show 1 ≤ d by omega, show 1 ≤ q + 3 by omega]
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdloZ : 3 * (u : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdlo
        have hdhiZ : 2 * (d : ℤ) ≤ (q : ℤ) := by omega
        have htZ : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
        nlinarith
      omega
    have hAa_nn : (0 : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * (((d - 1 : ℕ) : ℤ) + 2 - (a : ℤ)) +
        ((q - 1 : ℕ) : ℤ) * (d : ℤ) - (((q + 3 - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ)) * (t : ℤ) := by
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      have hrp1 : ((q + 3 - 1 : ℕ) : ℤ) = (q : ℤ) + 2 := by omega
      have ha_eq : 2 * (a : ℤ) = (q : ℤ) := by dsimp only [a, b]; omega
      have ht_le : (t : ℤ) ≤ 2 * (u : ℤ) - 1 := by dsimp only [m2] at htm2; omega
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
      have hdloZ : 3 * (u : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdlo
      have hdhiZ : 2 * (d : ℤ) ≤ (q : ℤ) := by omega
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
    have hid_g : 8 * (s : ℤ) ^ 2 * (Sdp - 2 * rp * (t : ℤ) - 2 - 2 * billC) =
        8 * (s : ℤ) ^ 2 * Sdp - 16 * (s : ℤ) ^ 2 * rp * (t : ℤ) -
          8 * (s : ℤ) ^ 2 * (2 + 2 * billC) := by ring
    have hid_b8 : b8 = 8 * (s : ℤ) ^ 2 * (2 * (q : ℤ) * (d : ℤ)) -
        8 * (s : ℤ) ^ 2 * (2 + 2 * billC) - (s : ℤ) ^ 2 := by
      dsimp only [b8]; ring
    dsimp only [Sdp, a, b, rp, billC] at hmul hid_g ⊢
    linarith
  have hsum2 := sum_Ico_phi8s_even (Nat.zero_le m2) hS
  have hIco_eq : Ico 0 m2 = range m2 := by ext t; simp [mem_range]
  rw [hIco_eq] at hsum2
  simp only [Nat.cast_zero, sub_zero, zero_mul] at hsum2
  have hmul_rp := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℤ) ≤ 4 * rp)
  have hstrict := q3_caseC_phi_poly_strict_even_6000 hq6000 heven hdlo hdhi
  have hmul_lt : 48 * (s : ℤ) ^ 2 * (r * ((q : ℤ) - 4) * (2 * r + (q : ℤ) - 4 + 32 + 4 * (d : ℤ)) +
        4 * ((d : ℤ) + 7) * ((d : ℤ) + 8)) <
      48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by
    have hid : 4 * rp * (48 * (s : ℤ) ^ 2 * ∑ t ∈ range m2, g t) =
        48 * (s : ℤ) ^ 2 * (4 * (rp * ∑ t ∈ range m2, g t)) := by ring
    dsimp only [u, s, m2, r, rp, X1, Y1, billC, b8] at hstrict hmul_rp hid ⊢
    linarith
  exact lt_of_mul_lt_mul_left hmul_lt (by positivity : (0 : ℤ) ≤ 48 * (s : ℤ) ^ 2)

private theorem abel_superQ3_even {L : ℕ → Finset ℕ} {q k shift dTop nCard e x m2 : ℕ}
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
            exact disjoint_left.mp (hdisj (j'' + 1 + 1) a (by omega) (by omega) (mem_Icc.mp ha).1
              (by have := (mem_Icc.mp ha).2; omega) (by have := (mem_Icc.mp ha).2; omega)) hy2 hya
        rw [heq, biUnion_insert, card_union_of_disjoint hd]; omega
  have hS_mono : ∀ j, j < k → S j ≤ S (j + 1) := by
    intro j hjk
    cases j with
    | zero => simp [S]
    | succ j' =>
      dsimp only [S]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact card_le_card (biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right (Nat.le_succ _)))
  have hP_step : ∀ j, 2 ≤ j → j ≤ k → q + 2 ≤ P_root j - P_root (j - 1) := by
    intro j hj2 hjk
    dsimp only [P_root]
    rw [ite_eq_right (by omega : j ≠ 0), ite_eq_right (by omega : j - 1 ≠ 0)]
    have hmul : (q + 3) * j = (q + 3) * (j - 1) + (q + 3) := by
      rw [← Nat.mul_add_one, show j - 1 + 1 = j by omega]
    have hstep := hfc_step (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hstep
    have hsub : shift + fc (j - 1) ≤ (q + 3) * (j - 1) := by
      have := hfc_pred (j - 1)
      have : (q + 3) * (j - 1) = q * (j - 1) + 3 * (j - 1) := by ring
      have : j - 1 ≤ q * (j - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega
  have hP_le_S : ∀ j, j ≤ k → P_root j ≤ S j := by
    intro j hjk
    cases j with
    | zero => simp [P_root, S]
    | succ j' =>
      dsimp only [P_root, S]; simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact hS_lo (j' + 1) (by omega) hjk
  -- Abel summation comparing `∑ |L j| * g j` with `∑ (P_root j - P_root (j-1)) * g j + x * g k`!
  have habel_nat : (∑ j ∈ Icc 1 k, (P_root j - P_root (j - 1)) * g j) + x * g k ≤
      ∑ j ∈ Icc 1 k, (L j).card * g j := by
    have habel_id : ∀ (A : ℕ → ℕ), A 0 = 0 → (∀ j < k, A j ≤ A (j + 1)) →
        ∑ j ∈ Icc 1 k, (A j - A (j - 1)) * g j =
          A k * g k + ∑ j ∈ Icc 1 (k - 1), A j * (g j - g (j + 1)) := by
      intro A hA0 hAmono
      suffices ∀ m, 1 ≤ m → m ≤ k →
          ∑ j ∈ Icc 1 m, (A j - A (j - 1)) * g j =
            A m * g m + ∑ j ∈ Icc 1 (m - 1), A j * (g j - g (j + 1)) from this k hk1 le_rfl
      intro m hm1 hmk
      induction m, hm1 using Nat.le_induction with
      | base => simp [hA0]
      | succ m hm1 ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega)]
        rw [show m + 1 - 1 = m by omega]
        cases m with
        | zero => omega
        | succ m' =>
          have heq : Icc 1 (m' + 1) = insert (m' + 1) (Icc 1 m') := by
            ext a; simp only [mem_Icc, mem_insert]; omega
          have hnot : m' + 1 ∉ Icc 1 m' := by simp [mem_Icc]
          rw [heq, sum_insert hnot, Nat.add_sub_cancel]
          have h1 : A (m' + 1) ≤ A (m' + 1 + 1) := hAmono (m' + 1) (by omega)
          have h2 : g (m' + 1 + 1) ≤ g (m' + 1) := hg_anti (m' + 1) (m' + 1 + 1) (by omega) (by omega) hmk
          zify [h1, h2]
          ring
    have hPmono : ∀ j < k, P_root j ≤ P_root (j + 1) := by
      intro j hjk
      cases j with
      | zero => simp [P_root]
      | succ j' => have := hP_step (j' + 1 + 1) (by omega) (by omega); rw [Nat.add_sub_cancel] at this; omega
    have hLHS : ∑ j ∈ Icc 1 k, (L j).card * g j =
        S k * g k + ∑ j ∈ Icc 1 (k - 1), S j * (g j - g (j + 1)) := by
      have hrew : ∀ j ∈ Icc 1 k, (L j).card * g j = (S j - S (j - 1)) * g j := fun j hj => by
        rw [hS_step j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2]
      rw [sum_congr rfl hrew]
      exact habel_id S (by simp [S]) hS_mono
    have hRHS : ∑ j ∈ Icc 1 k, (P_root j - P_root (j - 1)) * g j =
        P_root k * g k + ∑ j ∈ Icc 1 (k - 1), P_root j * (g j - g (j + 1)) :=
      habel_id P_root (by simp [P_root]) hPmono
    have hSkP : S k = P_root k + x := by dsimp only [S, P_root]; simp only [show k ≠ 0 by omega, ↓reduceIte]; exact hSk_eq
    have hmid : ∑ j ∈ Icc 1 (k - 1), P_root j * (g j - g (j + 1)) ≤
        ∑ j ∈ Icc 1 (k - 1), S j * (g j - g (j + 1)) :=
      sum_le_sum fun j hj => Nat.mul_le_mul_right _ (hP_le_S j (by have := (mem_Icc.mp hj).2; omega))
    rw [hLHS, hRHS, hSkP, Nat.add_mul]; omega
  -- Split `g j = 2 * (pLinC (k - j + 1) - nCard) + ex j` in `ℤ`:
  set ell_Z : ℕ → ℤ := fun j => 2 * ((pLinC (q + 3) 1 (k - j + 1) : ℤ) - (nCard : ℤ))
  have hg_ge_ellZ : ∀ j, 1 ≤ j → j ≤ k → ell_Z j ≤ (g j : ℤ) := by
    intro j hj1 hjk
    have h1 := hg_ell j hj1 hjk
    have hZ : ((2 * (pLinC (q + 3) 1 (k - j + 1) - nCard) : ℕ) : ℤ) ≤ (g j : ℤ) := by exact_mod_cast h1
    dsimp only [ell_Z]; omega
  have hP_stepZ : ∀ j, 1 ≤ j → j ≤ k → (P_root j - P_root (j - 1) : ℕ) ≤ q + 3 := by
    intro j hj1 hjk
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero => dsimp only [P_root]; simp; omega
      | succ j'' =>
        dsimp only [P_root]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hmul : (q + 3) * (j'' + 1 + 1) = (q + 3) * (j'' + 1) + (q + 3) := by ring
        have hfm := hfc_mono (j'' + 1) (by omega)
        have hsub : shift + fc (j'' + 1) ≤ (q + 3) * (j'' + 1) := by
          have := hfc_pred (j'' + 1)
          have : (q + 3) * (j'' + 1) = q * (j'' + 1) + 3 * (j'' + 1) := by ring
          have : j'' + 1 ≤ q * (j'' + 1) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
  -- Exact lower bound on `∑_{j=1}^k (P_root j - P_root (j-1)) * ell_Z j + x * ell_Z k`:
  have hell_sum_id : ∑ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * ell_Z j =
      2 * (P_root k : ℤ) * (r - (nCard : ℤ)) + 2 * rp * ∑ j ∈ Icc 1 (k - 1), (P_root j : ℤ) := by
    have hrew : ∀ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * ell_Z j =
        ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (2 * rp * ((k : ℤ) - (j : ℤ)) + 2 * (r - (nCard : ℤ))) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hPm : P_root (j - 1) ≤ P_root j := by
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => simp [P_root]
          | succ j'' => have := hP_step (j'' + 1 + 1) (by omega) hjk; rw [Nat.add_sub_cancel] at this ⊢; omega
      rw [Nat.cast_sub hPm]
      congr 1
      dsimp only [ell_Z]; unfold pLinC
      simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
      push_cast [Nat.cast_sub hjk]
      dsimp only [rp, r]; push_cast; ring
    rw [sum_congr rfl hrew]
    suffices ∀ m, 1 ≤ m → m ≤ k →
        ∑ j ∈ Icc 1 m, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
            (2 * rp * ((k : ℤ) - (j : ℤ)) + 2 * (r - (nCard : ℤ))) =
          (P_root m : ℤ) * (2 * rp * ((k : ℤ) - (m : ℤ)) + 2 * (r - (nCard : ℤ))) +
          2 * rp * ∑ j ∈ Icc 1 (m - 1), (P_root j : ℤ) by
      have h := this k hk1 le_rfl; simp only [sub_self, mul_zero, zero_add] at h; linarith
    intro m hm1 hmk
    induction m, hm1 using Nat.le_induction with
    | base => simp [P_root]
    | succ m hm1 ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih (by omega), Nat.add_sub_cancel]
      have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by ext a; simp only [mem_Icc, mem_insert]; omega
      have hnot : m ∉ Icc 1 (m - 1) := by simp [mem_Icc]; omega
      rw [hIcc, sum_insert hnot]; push_cast; ring
  have hPk_def : (P_root k : ℤ) = r * (k : ℤ) - (shift : ℤ) - (fc k : ℤ) := by
    dsimp only [P_root]
    rw [ite_eq_right (by omega : k ≠ 0)]
    have hsub : shift + fc k ≤ (q + 3) * k := by
      have := hfc_pred k
      have : (q + 3) * k = q * k + 3 * k := by ring
      have : k ≤ q * k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
  have hPj_lb : ∀ j ∈ Icc 1 (k - 1), r * (j : ℤ) - (shift : ℤ) - (fc k : ℤ) ≤ (P_root j : ℤ) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    dsimp only [P_root]; rw [ite_eq_right (by omega : j ≠ 0)]
    have hsub : shift + fc j ≤ (q + 3) * j := by
      have := hfc_pred j
      have : (q + 3) * j = q * j + 3 * j := by ring
      have : j ≤ q * j := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hfc_le : fc j ≤ fc k := by
      have hinc : ∀ d, j + d ≤ k → fc j ≤ fc (j + d) := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ d ih => intro hd; exact (ih (by omega)).trans (hfc_mono (j + d) (by omega))
      simpa [show j + (k - j) = k by omega] using hinc (k - j) (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
    dsimp only [r]; omega
  set Dk : ℤ := (shift : ℤ) + (fc k : ℤ)
  have hDk_nn : 0 ≤ Dk := by dsimp only [Dk]; positivity
  have hDk_le : Dk ≤ (k : ℤ) + 2 := by have := hfc_pred k; dsimp only [Dk]; omega
  have hsum_P_lb : r * (k : ℤ) * ((k : ℤ) - 1) - 2 * ((k : ℤ) - 1) * Dk ≤
      2 * ∑ j ∈ Icc 1 (k - 1), (P_root j : ℤ) := by
    have h1 := sum_le_sum hPj_lb
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul] at h1
    have hmul2 := mul_le_mul_of_nonneg_left h1 (by decide : (0 : ℤ) ≤ 2)
    have hlin : 2 * ∑ j ∈ Icc 1 (k - 1), (j : ℤ) = ((k : ℤ) - 1) * (k : ℤ) := by
      have hid : ∀ m : ℕ, 2 * ∑ j ∈ Icc 1 m, (j : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring
      have h := hid (k - 1)
      have hkZ : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub hk1
      rw [hkZ] at h; linarith
    have hcard : ((k - 1 + 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hcard] at hmul2
    dsimp only [Dk]; linear_combination hmul2 - r * hlin
  -- Extract the top `m2` excess terms (`j = k - t`, `t ∈ range m2`, `2 ≤ k - t` since `m2 < k`):
  have htop_ex : rp * (∑ t ∈ range m2, ((g (k - t) : ℤ) - ell_Z (k - t))) ≤
      ∑ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * ((g j : ℤ) - ell_Z j) := by
    have hsub_top : (range m2).image (fun t => k - t) ⊆ Icc 1 k := by
      intro j hj; obtain ⟨t, ht, rfl⟩ := mem_image.mp hj; have := mem_range.mp ht
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun t : ℕ => k - t) (range m2 : Set ℕ) := fun t₁ ht₁ t₂ ht₂ he => by
      have := mem_range.mp ht₁; have := mem_range.mp ht₂; dsimp only at he; omega
    have h1 : ∑ j ∈ (range m2).image (fun t => k - t),
          ((P_root j - P_root (j - 1) : ℕ) : ℤ) * ((g j : ℤ) - ell_Z j) ≤
        ∑ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * ((g j : ℤ) - ell_Z j) :=
      sum_le_sum_of_subset_of_nonneg hsub_top fun j hj _ =>
        mul_nonneg (Nat.cast_nonneg _) (by linarith [hg_ge_ellZ j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2])
    rw [sum_image hinj] at h1
    have h2 : rp * ∑ t ∈ range m2, ((g (k - t) : ℤ) - ell_Z (k - t)) ≤
        ∑ t ∈ range m2, ((P_root (k - t) - P_root (k - t - 1) : ℕ) : ℤ) * ((g (k - t) : ℤ) - ell_Z (k - t)) := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have htm := mem_range.mp ht
      have hge : rp ≤ ((P_root (k - t) - P_root (k - t - 1) : ℕ) : ℤ) := by
        dsimp only [rp]; exact_mod_cast hP_step (k - t) (by omega) (by omega)
      exact mul_le_mul_of_nonneg_right hge (by linarith [hg_ge_ellZ (k - t) (by omega) (by omega)])
    exact h2.trans h1
  have habel_Z : (∑ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * (g j : ℤ)) +
      (x : ℤ) * (g k : ℤ) ≤ (((Icc 1 k).biUnion L).card : ℤ) * ((((Icc 1 k).biUnion L).card : ℤ) - 1) := by
    have h1 : (∑ j ∈ Icc 1 k, (P_root j - P_root (j - 1)) * g j) + x * g k ≤
        ((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1) := habel_nat.trans hsum_le
    have hne0 : 1 ≤ ((Icc 1 k).biUnion L).card := by
      have := hS_lo 1 le_rfl hk1
      have := hfc_pred 1
      have : ((Icc 1 1).biUnion L).card ≤ ((Icc 1 k).biUnion L).card :=
        card_le_card (biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right hk1))
      omega
    have hZ : (((∑ j ∈ Icc 1 k, (P_root j - P_root (j - 1)) * g j) + x * g k : ℕ) : ℤ) ≤
        ((((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1) : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hne0] at hZ
    push_cast at hZ; exact hZ
  have hx_ell : (x : ℤ) * ell_Z k ≤ (x : ℤ) * (g k : ℤ) :=
    mul_le_mul_of_nonneg_left (hg_ge_ellZ k hk1 le_rfl) (Nat.cast_nonneg x)
  have hell_k : ell_Z k = 2 * (r - (nCard : ℤ)) := by
    dsimp only [ell_Z]; rw [Nat.sub_self, Nat.zero_add]; unfold pLinC
    simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
    dsimp only [r]; push_cast; ring
  have hSkZ : (((Icc 1 k).biUnion L).card : ℤ) = r * (k : ℤ) - Dk + (x : ℤ) := by
    have h1 : (((Icc 1 k).biUnion L).card : ℤ) = (P_root k : ℤ) + (x : ℤ) := by
      have : ((Icc 1 k).biUnion L).card = P_root k + x := by
        dsimp only [P_root]; simp only [show k ≠ 0 by omega, ↓reduceIte]; exact hSk_eq
      exact_mod_cast this
    dsimp only [Dk]; linarith
  have hNxZ : (nCard : ℤ) + (x : ℤ) = r - (dTop : ℤ) + (e : ℤ) := by
    have hZ : ((nCard + x : ℕ) : ℤ) = (((q + 3 - dTop) + e : ℕ) : ℤ) := by exact_mod_cast hNx
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)] at hZ
    dsimp only [r]; push_cast at hZ ⊢; exact hZ
  have hsum_split : ∑ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * ((g j : ℤ) - ell_Z j) =
      (∑ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * (g j : ℤ)) -
      (∑ j ∈ Icc 1 k, ((P_root j - P_root (j - 1) : ℕ) : ℤ) * ell_Z j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hrp_eq : rp = r - 1 := by dsimp only [rp, r]; omega
  have hmul_P := mul_le_mul_of_nonneg_left hsum_P_lb (by positivity : (0 : ℤ) ≤ rp)
  have hDk_nonpos : Dk * (Dk - 2 * (k : ℤ) - 2 * (e : ℤ) - 2 * r + 3 + 2 * (dTop : ℤ)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos hDk_nn ?_
    have : (dTop : ℤ) ≤ 1 := by exact_mod_cast hdTop
    have : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
    dsimp only [r]; omega
  have hid_big : (r * (k : ℤ) - Dk + (x : ℤ)) * (r * (k : ℤ) - Dk + (x : ℤ) - 1) -
      (2 * (r * (k : ℤ) - Dk) * (r - (nCard : ℤ)) +
        (r - 1) * (r * (k : ℤ) * ((k : ℤ) - 1) - 2 * ((k : ℤ) - 1) * Dk) +
        (x : ℤ) * (2 * (r - (nCard : ℤ)))) -
      (r * (k : ℤ) * (r + (k : ℤ) - 2 + 2 * (e : ℤ)) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((nCard : ℤ) - r) * (x : ℤ)) =
      Dk * (Dk - 2 * (k : ℤ) - 2 * (e : ℤ) - 2 * r + 3 + 2 * (dTop : ℤ)) -
        2 * r * (k : ℤ) * (dTop : ℤ) := by
    have hnCard : (nCard : ℤ) = r - (x : ℤ) - (dTop : ℤ) + (e : ℤ) := by linarith
    rw [hnCard]; ring
  have hdTop_term : 0 ≤ 2 * r * (k : ℤ) * (dTop : ℤ) := by positivity
  have hrew_top : ∑ t ∈ range m2, ((g (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (nCard : ℤ))) =
      ∑ t ∈ range m2, ((g (k - t) : ℤ) - ell_Z (k - t)) :=
    sum_congr rfl fun t ht => by
      have := mem_range.mp ht; dsimp only [ell_Z]; rw [show k - (k - t) = t by omega]
  rw [hrew_top]
  rw [hSkZ] at habel_Z
  rw [hrp_eq] at hmul_P hell_sum_id
  have hP_eq_Dk : (P_root k : ℤ) = r * (k : ℤ) - Dk := by dsimp only [Dk]; linarith
  rw [hP_eq_Dk] at hell_sum_id
  rw [hell_k] at hx_ell
  linarith

set_option maxHeartbeats 1000000 in
/-- **Even-`q` Excess-Drop Kill (`excess_drop_step_contra_even_6000`, with `e_next ≤ 7`!):**
If `6000 ≤ q` is even, `¬ HasMinFanDelta (L (k + 1)) (L (k + 2))`, `¬ HasWideFan11 (L (k + 1)) (L (k + 2))`,
`e_next ≤ 7`, and `e_next < e`, then `False`! -/
theorem excess_drop_step_contra_even_6000 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift k : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hk1 : 1 ≤ k) (hkb : k ≤ q / 2 - 2)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hIH : ∀ j, 1 ≤ j → j ≤ k + 2 →
      (q + 3) * j - shift - layerFanDeltaCount D V q 3 L j ≤ ((Icc 1 j).biUnion L).card)
    (hnoFan : ¬ HasMinFanDelta D V q 3 (L (k + 1)) (L (k + 2)))
    (hnoWide11 : ¬ HasWideFan11 D V q (L (k + 1)) (L (k + 2)))
    (he_next_le : ((Icc 1 (k + 2)).biUnion L).card -
      ((q + 3) * (k + 2) - shift - layerFanDeltaCount D V q 3 L (k + 2)) ≤ 7)
    (hdrop_strict : ((Icc 1 (k + 2)).biUnion L).card -
        ((q + 3) * (k + 2) - shift - layerFanDeltaCount D V q 3 L (k + 2)) <
      ((Icc 1 (k + 1)).biUnion L).card -
        ((q + 3) * (k + 1) - shift - layerFanDeltaCount D V q 3 L (k + 1))) :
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
  set e_next := ((Icc 1 (k + 2)).biUnion L).card - ((q + 3) * (k + 2) - shift - fc (k + 2))
  set drop := e - e_next
  have hdrop1 : 1 ≤ drop := by dsimp only [drop, e, e_next]; omega
  set loss := drop - 1
  have he_eq : e = loss + 1 + e_next := by dsimp only [loss, drop]; omega
  have hmul_k2 : (q + 3) * (k + 2) = (q + 3) * (k + 1) + (q + 3) := by ring
  have hsub_k1 : shift + fc (k + 1) ≤ (q + 3) * (k + 1) := by
    have : (q + 3) * (k + 1) = q * (k + 1) + 3 * (k + 1) := by ring
    have : k + 1 ≤ q * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hIH_k1 := hIH (k + 1) (by omega) (by omega)
  have hIH_k2 := hIH (k + 2) (by omega) le_rfl
  have hT_eq : T.card + drop = q + 3 := by
    dsimp only [drop, e, e_next] at hIH_k1 hIH_k2 ⊢
    rw [hcard_k2, hfc_k2, hmul_k2] at hIH_k2 ⊢; omega
  have hshort : T.card + loss < q + 3 := by omega
  have hloss_le : loss ≤ q + 2 := by omega
  have he_le : e ≤ q + 10 := by omega
  set x := U.card - ((q + 3) * k - shift - fc k)
  have hU_eq : U.card = ((q + 3) * k - shift - fc k) + x := by
    have h1 := hIH k hk1 (by omega); dsimp only [x, U, fc] at h1 ⊢; omega
  set dTop := fc (k + 1) - fc k
  have hdTop_le : dTop ≤ 1 := by have := hfc_step k (by omega); dsimp only [dTop]; omega
  have hmul_k1 : (q + 3) * (k + 1) = (q + 3) * k + (q + 3) := by ring
  have hsub_k : shift + fc k ≤ (q + 3) * k := by
    have : (q + 3) * k = q * k + 3 * k := by ring
    have : k ≤ q * k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hNx : N.card + x = (q + 3 - dTop) + e := by
    have hfk_le : fc k ≤ fc (k + 1) := hfc_mono k (by omega)
    dsimp only [e, x, dTop] at hcard_k1 hU_eq hIH_k1 ⊢; omega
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
    have hUle : U.card ≤ (q + 3) * (q / 2 - 1) + (q + 10) := by
      have h1 : U.card ≤ ((Icc 1 (k + 1)).biUnion L).card := by omega
      have h2 : ((Icc 1 (k + 1)).biUnion L).card ≤ (q + 3) * (k + 1) + (q + 10) := by omega
      have h3 : (q + 3) * (k + 1) ≤ (q + 3) * (q / 2 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have : (q + 3) * (q / 2 - 1) + (q + 10) ≤ q * q := by
      zify [show 1 ≤ q / 2 by omega]
      have h1 : 2 * ((q : ℤ) / 2) = (q : ℤ) := by omega
      have hqZ : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
      nlinarith only [h1, hqZ]
    omega
  have hN_le_e : N.card ≤ q + 3 + e := by omega
  have hnq : N.card ≤ q * q := by
    have h1 : N.card ≤ 2 * q + 13 := by omega
    zify at h1 ⊢
    have hqZ : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
    nlinarith only [h1, hqZ]
  have hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ q + 11) := by
    by_cases hloss0 : loss = 0
    · right; exact ⟨hloss0, by omega⟩
    · left
      by_cases hloss1 : loss = 1
      · rw [hloss1]; exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      · have hdiv2 : (N.card - 1) / q ≤ 2 :=
          (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
        omega
  have hdeg_ge : ∀ v ∈ V, q + 3 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have hlow_global : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pLinC (q + 3) 1 s ≤ (puncture D V v s).card := by
    have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
      have hqZ : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
      nlinarith
    have hraw := subdiag_pLin_collar_floor_70 (q := q) (r := q + 3) (by omega) (by omega) hwedge free reg
    intro v hv s hs
    cases s with
    | zero => simp [pLinC_zero]
    | succ s' =>
      have h := hraw (s' + 1) (by omega) (by omega) v hv
      unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
      exact h
  set u := q / 12
  have hu500 : 500 ≤ u := by dsimp only [u]; omega
  set b := q / 2
  -- ==================== CASE D (`q / 2 + 1 ≤ loss`): Low-Depth Kill ====================
  by_cases hCaseD : q / 2 + 1 ≤ loss
  · set dL := min (loss + 1) q
    have hbud : U.card + billQ3Even q loss N.card dL ≤ q * dL := by
      unfold billQ3Even; dsimp only
      rw [ite_eq_right (by omega : ¬ (loss = 0 ∧ q < N.card))]
      have hdL_sub : dL - (loss + 1) = 0 := by dsimp only [dL]; omega
      rw [hdL_sub, Nat.mul_zero, Nat.add_zero]
      have hSk1_le : U.card + N.card ≤ (q + 3) * (k + 1) + e := by omega
      by_cases hsm : N.card + dL ≤ q + 3
      · have hh1 : max 1 (N.card + dL - (q + 3)) = 1 := by omega
        have hNq : N.card ≤ q := by dsimp only [dL] at hsm; omega
        have hpeel0 : peelCap q N.card - peelCap q (N.card - 1) = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
        rw [hh1, hpeel0, Nat.add_zero]
        have h1 : U.card + 1 ≤ (q + 3) * (q / 2 - 1) + (loss + 8) := by
          have : (q + 3) * (k + 1) ≤ (q + 3) * (q / 2 - 1) := Nat.mul_le_mul_left _ (by omega)
          omega
        by_cases hltq : loss + 1 ≤ q
        · have hdLeq : dL = loss + 1 := by dsimp only [dL]; omega
          rw [hdLeq]
          suffices (q + 3) * (q / 2 - 1) + (loss + 8) ≤ q * (loss + 1) by omega
          zify [show 1 ≤ q / 2 by omega]
          set bZ : ℤ := (q : ℤ) / 2
          have hqZ : (q : ℤ) = 2 * bZ := by dsimp only [bZ]; omega
          have hLge : bZ + 1 ≤ (loss : ℤ) := by dsimp only [bZ]; omega
          have hbZ : (3000 : ℤ) ≤ bZ := by dsimp only [bZ]; omega
          have hm : (2 * bZ - 1) * (bZ + 1) ≤ (2 * bZ - 1) * (loss : ℤ) :=
            mul_le_mul_of_nonneg_left hLge (by omega)
          rw [hqZ]
          nlinarith only [hm, hbZ]
        · have hdLeq : dL = q := by dsimp only [dL]; omega
          rw [hdLeq]
          suffices (q + 3) * (q / 2 - 1) + (loss + 8) ≤ q * q by omega
          zify [show 1 ≤ q / 2 by omega]
          have hqZ : (q : ℤ) = 2 * ((q : ℤ) / 2) := by omega
          have hLle : (loss : ℤ) ≤ (q : ℤ) + 2 := by omega
          have hq6Z : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
          nlinarith only [hqZ, hLle, hq6Z]
      · have hh_eq : max 1 (N.card + dL - (q + 3)) = N.card + dL - (q + 3) := by omega
        rw [hh_eq]
        have hUh : U.card + (N.card + dL - (q + 3)) ≤ (q + 3) * k + (loss + 8) + dL := by omega
        by_cases h2q : N.card ≤ 2 * q
        · have hpeel : peelCap q N.card ≤ loss + 11 := by
            have := peelCap_le_of_le_two_q h2q; omega
          have h1 : (q + 3) * k ≤ (q + 3) * (q / 2 - 2) := Nat.mul_le_mul_left _ hkb
          by_cases hltq : loss + 1 ≤ q
          · have hdLeq : dL = loss + 1 := by dsimp only [dL]; omega
            rw [hdLeq]
            suffices (q + 3) * (q / 2 - 2) + (loss + 8) + (loss + 1) + (loss + 11) ≤ q * (loss + 1) by omega
            zify [show 2 ≤ q / 2 by omega]
            set bZ : ℤ := (q : ℤ) / 2
            have hqZ : (q : ℤ) = 2 * bZ := by dsimp only [bZ]; omega
            have hLge : bZ + 1 ≤ (loss : ℤ) := by dsimp only [bZ]; omega
            have hbZ : (3000 : ℤ) ≤ bZ := by dsimp only [bZ]; omega
            have hm : (2 * bZ - 3) * (bZ + 1) ≤ (2 * bZ - 3) * (loss : ℤ) :=
              mul_le_mul_of_nonneg_left hLge (by omega)
            rw [hqZ]
            nlinarith only [hm, hbZ]
          · have hdLeq : dL = q := by dsimp only [dL]; omega
            rw [hdLeq]
            suffices (q + 3) * (q / 2 - 2) + (loss + 8) + q + (loss + 11) ≤ q * q by omega
            zify [show 2 ≤ q / 2 by omega]
            have hqZ : (q : ℤ) = 2 * ((q : ℤ) / 2) := by omega
            have hLle : (loss : ℤ) ≤ (q : ℤ) + 2 := by omega
            have hq6Z : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
            nlinarith only [hqZ, hLle, hq6Z]
        · have hN3q : N.card ≤ 2 * q + 13 := by omega
          have hpeel : peelCap q N.card ≤ 2 * q := by
            have hsq := peelCap_le_sq_sub (q := q) (M := N.card) (by omega) (by omega)
            have hle : N.card * N.card - q * q ≤ 4 * q * q := by
              zify [Nat.mul_le_mul (show q ≤ N.card by omega) (show q ≤ N.card by omega)]
              have hNleZ : (N.card : ℤ) ≤ 2 * (q : ℤ) + 13 := by omega
              have hN0Z : (0 : ℤ) ≤ (N.card : ℤ) := Nat.cast_nonneg _
              have hq6Z : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
              nlinarith only [hNleZ, hN0Z, hq6Z]
            have hmul : 2 * q * peelCap q N.card ≤ 2 * q * (2 * q) := by
              have : 4 * q * q = 2 * q * (2 * q) := by ring
              omega
            exact Nat.le_of_mul_le_mul_left hmul (by omega)
          have hdL_ge : q - 9 ≤ dL := by dsimp only [dL]; omega
          have h1 : (q + 3) * k ≤ (q + 3) * (q / 2 - 2) := Nat.mul_le_mul_left _ hkb
          suffices (q + 3) * (q / 2 - 2) + (loss + 8) + dL + 2 * q ≤ q * dL by omega
          zify [show 2 ≤ q / 2 by omega]
          have hqZ : (q : ℤ) = 2 * ((q : ℤ) / 2) := by omega
          have hLle : (loss : ℤ) ≤ (q : ℤ) + 2 := by omega
          have hdLgeZ : (q : ℤ) - 9 ≤ (dL : ℤ) := by omega
          have hq6Z : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
          nlinarith only [hqZ, hLle, hdLgeZ, hq6Z]
    have hcontra := low_depth_q3_noWideFan11_step free (by omega) hk1 sub disj stepL hdeg_ge
      hnoFan hnoWide11 (by dsimp only [dL]; omega) (by dsimp only [dL]; omega)
      hNpos hnq hsafe_or hbud
    dsimp only [T] at hshort; omega
  -- ==================== CASE A + B1 (`loss ≤ 3 * u - 2`, `d = 3 * u`) ====================
  by_cases hAB1 : loss ≤ 3 * u - 2
  · set d := 3 * u
    have hd1500 : 1500 ≤ d := by dsimp only [d]; omega
    have hN2q : N.card ≤ 2 * q := by omega
    have hbill_Z : (billQ3Even q loss N.card d : ℤ) + ((q + 3 : ℤ) - (N.card : ℤ)) ≤
        (d : ℤ) * ((d : ℤ) + 8) + 66 - (loss : ℤ) ^ 2 := by
      unfold billQ3Even; dsimp only
      by_cases hsm : N.card + d ≤ q + 3
      · have hh1 : max 1 (N.card + d - (q + 3)) = 1 := by omega
        have hNq : N.card ≤ q := by omega
        have hnot0 : ¬ (loss = 0 ∧ q < N.card) := by omega
        have hpeel0 : peelCap q N.card - peelCap q (N.card - 1) = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
        rw [hh1, ite_eq_right hnot0, hpeel0, Nat.add_zero]
        have hsub : 1 + 1 * (d - (loss + 1)) = d - loss := by omega
        rw [hsub, Nat.cast_sub (by omega : loss ≤ d)]
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
        have hlossZ : (loss : ℤ) ≤ (d : ℤ) - 2 := by omega
        have hloss0Z : (0 : ℤ) ≤ (loss : ℤ) := Nat.cast_nonneg _
        have hN1Z : (1 : ℤ) ≤ (N.card : ℤ) := by exact_mod_cast hNpos
        have huZ : (500 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu500
        nlinarith only [hql.1, hql.2, hdZ, hlossZ, hloss0Z, hN1Z, huZ]
      · have hh_eq : max 1 (N.card + d - (q + 3)) = N.card + d - (q + 3) := by omega
        rw [hh_eq]
        set h := N.card + d - (q + 3)
        have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (dTop : ℤ) - (x : ℤ) := by dsimp only [h]; omega
        have hmul : h + h * (d - (loss + 1)) = h * (d - loss) := by
          have : 1 + (d - (loss + 1)) = d - loss := by omega
          calc h + h * (d - (loss + 1)) = h * (1 + (d - (loss + 1))) := by ring
            _ = h * (d - loss) := by rw [this]
        rw [hmul]
        have hdlZ : ((d - loss : ℕ) : ℤ) = (d : ℤ) - (loss : ℤ) := Nat.cast_sub (by omega)
        have hprodZ : ((h * (d - loss) : ℕ) : ℤ) =
            ((d : ℤ) + (e : ℤ) - (dTop : ℤ) - (x : ℤ)) * ((d : ℤ) - (loss : ℤ)) := by
          rw [Nat.cast_mul, hhZ, hdlZ]
        have hqN : (q + 3 : ℤ) - (N.card : ℤ) = (x : ℤ) + (dTop : ℤ) - (e : ℤ) := by omega
        have heZ : (e : ℤ) ≤ (loss : ℤ) + 8 := by omega
        have hpeel_le : ((if loss = 0 ∧ q < N.card then 66
            else peelCap q N.card - peelCap q (N.card - h) : ℕ) : ℤ) ≤ 66 + (loss : ℤ) := by
          split_ifs with hc
          · push_cast; linarith [Nat.cast_nonneg (α := ℤ) loss]
          · have := peelCap_le_of_le_two_q hN2q; omega
        rw [Nat.cast_add, hprodZ, hqN]
        have hxd : (0 : ℤ) ≤ ((x : ℤ) + (dTop : ℤ)) * ((d : ℤ) - (loss : ℤ) - 1) :=
          mul_nonneg (by positivity) (by omega)
        have he_mul : (e : ℤ) * ((d : ℤ) - (loss : ℤ) - 1) ≤ ((loss : ℤ) + 8) * ((d : ℤ) - (loss : ℤ) - 1) :=
          mul_le_mul_of_nonneg_right heZ (by omega)
        have hloss0Z : (0 : ℤ) ≤ (loss : ℤ) := Nat.cast_nonneg _
        nlinarith only [hpeel_le, hxd, he_mul, hloss0Z]
    by_cases hk_sm : k ≤ 2 * u
    · have hbud : U.card + billQ3Even q loss N.card d ≤ q * d := by
        have h1 : (U.card : ℤ) + (billQ3Even q loss N.card d : ℤ) ≤
            ((q + 3 : ℤ) * (k : ℤ) + (x : ℤ)) + ((d : ℤ) * ((d : ℤ) + 8) + 66 - ((q + 3 : ℤ) - (N.card : ℤ))) := by
          have hUnat : U.card ≤ (q + 3) * k + x := by rw [hU_eq]; omega
          have hUZ : (U.card : ℤ) ≤ ((q : ℤ) + 3) * (k : ℤ) + (x : ℤ) := by exact_mod_cast hUnat
          have hlsq : (0 : ℤ) ≤ (loss : ℤ) ^ 2 := sq_nonneg _
          linarith
        have hNxZ : (N.card : ℤ) + (x : ℤ) ≤ (q + 3 : ℤ) + (loss : ℤ) + 8 := by omega
        have hkZ : (k : ℤ) ≤ 2 * (u : ℤ) := by exact_mod_cast hk_sm
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
        have hlossZ : (loss : ℤ) ≤ 3 * (u : ℤ) - 2 := by omega
        have huZ : (500 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu500
        have htot : (U.card : ℤ) + (billQ3Even q loss N.card d : ℤ) ≤ (q : ℤ) * (d : ℤ) := by
          nlinarith only [h1, hNxZ, hkZ, hql.1, hql.2, hdZ, hlossZ, huZ]
        exact_mod_cast htot
      have hcontra := low_depth_q3_noWideFan11_step free (by omega) hk1 sub disj stepL hdeg_ge
        hnoFan hnoWide11 (by omega) (by omega) hNpos hnq hsafe_or hbud
      dsimp only [T] at hshort; omega
    · have hsum := closed_layer_super_relV_sum_q3_noWideFan11 (b := b) (d := d) (P := pLinC (q + 3) 1)
        free (by omega) hk1 (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        (by omega) (by omega) sub disj stepL hdeg_ge hnoFan hnoWide11
        (pLinC_mono (q + 3) 1) hlow_global hshort hNpos hnq hsafe_or
      set gNat : ℕ → ℕ := gSuperQ3Even q k b N.card loss d (pLinC (q + 3) 1)
      have hg_ell : ∀ j, 1 ≤ j → j ≤ k → 2 * (pLinC (q + 3) 1 (k - j + 1) - N.card) ≤ gNat j := by
        intro j hj1 hjk
        have hR_ell : ∀ R, k - j + 1 ≤ R → pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            ellTrue (q + 3) k R N.card loss (pLinC (q + 3) 1) j := by
          intro R hR; unfold ellTrue; dsimp only
          by_cases hRt : R ≤ k - j
          · omega
          · rw [ite_eq_right hRt, ite_eq_left hR]
            split_ifs
            · exact (le_max_right _ _).trans (le_max_left _ _)
            · exact le_max_right _ _
        unfold gNat gSuperQ3Even
        rw [Nat.two_mul]
        exact Nat.add_le_add
          ((hR_ell (q - b) (by dsimp only [b]; omega)).trans (le_max_left _ _))
          ((hR_ell b (by dsimp only [b]; omega)).trans (le_max_left _ _))
      have habel := abel_superQ3_even (L := L) (q := q) (k := k) (shift := shift) (dTop := dTop)
        (nCard := N.card) (e := e) (x := x) (m2 := 2 * u) (fc := fc) (g := gNat)
        (by omega) hk1 hshift hdTop_le (by omega)
        (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
        (fun j hjk => hfc_mono j (by omega)) (fun j hjk => hfc_step j (by omega))
        (fun j => layerFanDeltaCount_le_pred D V q 3 L j)
        (fun j hj1 hjk => hIH j hj1 (by omega)) hU_eq hNx
        (fun j₁ j₂ _ hle _ => gSuperQ3Even_antitone_j (pLinC_mono (q + 3) 1) (by omega) hle)
        hg_ell hsum
      dsimp only at habel
      set g_ex : ℕ → ℤ := fun t => (gNat (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (N.card : ℤ))
      set g_shift : ℕ → ℤ := fun t => g_ex t - 2 * (loss : ℤ) ^ 2
      have hg_pt : ∀ t < 2 * u,
          ((dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) +
            (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)) -
            2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
            2 * ((d : ℤ) * ((d : ℤ) + 8) + 66) ≤ g_shift t := by
        intro t ht
        have hkt : k - (k - t) = t := by omega
        have hg_dp : (deltaQ3REven q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) +
            (deltaQ3REven q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) ≤ (gNat (k - t) : ℤ) := by
          unfold gNat gSuperQ3Even
          exact_mod_cast Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
        have hsub1 : (dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) -
            (billQ3Even q loss N.card d : ℤ) ≤
            (deltaQ3REven q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3REven; rw [hkt]; omega
        have hsub2 : (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ) -
            (billQ3Even q loss N.card d : ℤ) ≤
            (deltaQ3REven q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3REven; rw [hkt]; omega
        have hp_eq : (pLinC (q + 3) 1 (t + 1) : ℤ) = ((q + 2 : ℕ) : ℤ) * (t : ℤ) + (q + 3 : ℤ) := by
          unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
          push_cast; ring
        dsimp only [g_shift, g_ex]; rw [hp_eq]
        linarith [show 2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) = 2 * (((q + 2 : ℕ) : ℤ) * (t : ℤ)) by ring]
      have hcert := q3_pair_sum_cert_even_6000 hq6000 heven (g := g_shift) hg_pt
      have hsum_shift : ∑ t ∈ range (2 * u), g_shift t =
          (∑ t ∈ range (2 * u), g_ex t) - ((2 * u : ℕ) : ℤ) * (2 * (loss : ℤ) ^ 2) := by
        dsimp only [g_shift]; rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have hx_quad : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤
          ((loss : ℤ) + 7) * ((loss : ℤ) + 8) := by
        have hNle : (N.card : ℤ) - ((q + 3 : ℕ) : ℤ) ≤ (loss : ℤ) + 8 - (x : ℤ) := by omega
        have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
        have h1 : 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤ 2 * ((loss : ℤ) + 8 - (x : ℤ)) * (x : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
        have hsq : (0 : ℤ) ≤ ((x : ℤ) - ((loss : ℤ) + 7)) * ((x : ℤ) - ((loss : ℤ) + 8)) := by
          have : (x : ℤ) ≤ (loss : ℤ) + 7 ∨ (loss : ℤ) + 8 ≤ (x : ℤ) := by omega
          rcases this with h | h
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · exact mul_nonneg (by linarith) (by linarith)
        nlinarith only [h1, hsq]
      set rZ : ℤ := ((q + 3 : ℕ) : ℤ)
      set rpZ : ℤ := ((q + 2 : ℕ) : ℤ)
      have h2k_le : 2 * (k : ℤ) ≤ (q : ℤ) - 4 := by dsimp only [b] at hkb; omega
      have hloss_debt : 2 * rZ * (k : ℤ) * (loss : ℤ) + ((loss : ℤ) + 7) * ((loss : ℤ) + 8) -
          2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 ≤ rZ ^ 2 := by
        have hpeak := q3_peak_bound_even_6000 hq6000 heven
        dsimp only at hpeak
        have h1 : 2 * rZ * (k : ℤ) * (loss : ℤ) ≤ rZ * ((q : ℤ) - 4) * (loss : ℤ) := by
          have h := mul_le_mul_of_nonneg_left h2k_le (by positivity : (0 : ℤ) ≤ rZ)
          have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg loss)
          have hid : rZ * (2 * (k : ℤ)) * (loss : ℤ) = 2 * rZ * (k : ℤ) * (loss : ℤ) := by ring
          linarith
        set A : ℤ := 2 * rpZ * ((2 * u : ℕ) : ℤ) - 1
        have hApos : 0 < A := by
          have hu1000 : (1000 : ℤ) ≤ ((2 * u : ℕ) : ℤ) := by omega
          have hrp6 : (6002 : ℤ) ≤ rpZ := by dsimp only [rpZ]; omega
          dsimp only [A]; nlinarith only [hu1000, hrp6]
        have hsq : 0 ≤ (2 * A * (loss : ℤ) - (rZ * ((q : ℤ) - 4) + 15)) ^ 2 := sq_nonneg _
        have h4A : 4 * A * ((rZ * ((q : ℤ) - 4) + 15) * (loss : ℤ) - A * (loss : ℤ) ^ 2) ≤
            (rZ * ((q : ℤ) - 4) + 15) ^ 2 := by
          have hid : (rZ * ((q : ℤ) - 4) + 15) ^ 2 -
              4 * A * ((rZ * ((q : ℤ) - 4) + 15) * (loss : ℤ) - A * (loss : ℤ) ^ 2) =
              (2 * A * (loss : ℤ) - (rZ * ((q : ℤ) - 4) + 15)) ^ 2 := by ring
          linarith
        have hle_r2 : 4 * A * (2 * rZ * (k : ℤ) * (loss : ℤ) + ((loss : ℤ) + 7) * ((loss : ℤ) + 8) -
            2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2) ≤ 4 * A * rZ ^ 2 := by
          have hid : (rZ * ((q : ℤ) - 4) + 15) * (loss : ℤ) - A * (loss : ℤ) ^ 2 + 56 =
              rZ * ((q : ℤ) - 4) * (loss : ℤ) + ((loss : ℤ) + 7) * ((loss : ℤ) + 8) -
                2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 := by dsimp only [A]; ring
          have hmulA := mul_le_mul_of_nonneg_left (show 2 * rZ * (k : ℤ) * (loss : ℤ) +
              ((loss : ℤ) + 7) * ((loss : ℤ) + 8) - 2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 ≤
              (rZ * ((q : ℤ) - 4) + 15) * (loss : ℤ) - A * (loss : ℤ) ^ 2 + 56 by linarith)
              (by linarith : 0 ≤ 4 * A)
          have hdist1 : 4 * A * ((rZ * ((q : ℤ) - 4) + 15) * (loss : ℤ) - A * (loss : ℤ) ^ 2 + 56) =
              4 * A * ((rZ * ((q : ℤ) - 4) + 15) * (loss : ℤ) - A * (loss : ℤ) ^ 2) + 4 * A * 56 := by ring
          have hdist2 : 4 * A * (rZ ^ 2 - 56) = 4 * A * rZ ^ 2 - 4 * A * 56 := by ring
          dsimp only [A, rpZ, rZ, u] at hpeak h4A hmulA hdist1 hdist2 ⊢
          linarith
        exact le_of_mul_le_mul_left hle_r2 (by linarith : 0 < 4 * A)
      have hrk_le : 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) + 14)) ≤
          rZ * ((q : ℤ) - 4) * (2 * rZ + (q : ℤ) - 4 + 28) := by
        have h1 : 2 * (rZ * (k : ℤ)) ≤ rZ * ((q : ℤ) - 4) := by
          have := mul_le_mul_of_nonneg_left h2k_le (by positivity : (0 : ℤ) ≤ rZ)
          have hid : rZ * (2 * (k : ℤ)) = 2 * (rZ * (k : ℤ)) := by ring
          linarith
        have h2 : 2 * (rZ + (k : ℤ) + 14) ≤ 2 * rZ + (q : ℤ) - 4 + 28 := by linarith
        have hp := mul_le_mul h1 h2 (by dsimp only [rZ]; omega) (mul_nonneg (by dsimp only [rZ]; omega) (by omega))
        have hid : 2 * (rZ * (k : ℤ)) * (2 * (rZ + (k : ℤ) + 14)) =
            4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) + 14)) := by ring
        linarith
      have heZ : (e : ℤ) ≤ (loss : ℤ) + 8 := by omega
      have habel_ex : rpZ * ∑ t ∈ range (2 * u), g_ex t ≤
          rZ * (k : ℤ) * (rZ + (k : ℤ) + 14) + 2 * rZ * (k : ℤ) * (loss : ℤ) +
            ((loss : ℤ) + 7) * ((loss : ℤ) + 8) := by
        have h1 : rZ * (k : ℤ) * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ)) ≤
            rZ * (k : ℤ) * (rZ + (k : ℤ) + 14) + 2 * rZ * (k : ℤ) * (loss : ℤ) := by
          have hm := mul_le_mul_of_nonneg_left (show rZ + (k : ℤ) - 2 + 2 * (e : ℤ) ≤
              rZ + (k : ℤ) + 14 + 2 * (loss : ℤ) by linarith) (by positivity : (0 : ℤ) ≤ rZ * (k : ℤ))
          linarith [show rZ * (k : ℤ) * (rZ + (k : ℤ) + 14 + 2 * (loss : ℤ)) =
            rZ * (k : ℤ) * (rZ + (k : ℤ) + 14) + 2 * rZ * (k : ℤ) * (loss : ℤ) by ring]
        dsimp only [g_ex, rpZ, rZ] at h1 habel hx_quad ⊢
        linarith
      have hshift_eq : rpZ * ∑ t ∈ range (2 * u), g_shift t =
          rpZ * ∑ t ∈ range (2 * u), g_ex t - 2 * rpZ * ((2 * u : ℕ) : ℤ) * (loss : ℤ) ^ 2 := by
        rw [hsum_shift]; ring
      dsimp only [rZ, rpZ, u] at hcert hshift_eq habel_ex hloss_debt hrk_le
      linarith
  -- ==================== CASE C (`3 * u - 1 ≤ loss ≤ b`, `d = min (loss + 1) b`) ====================
  · set d := min (loss + 1) (q / 2)
    have hdlo : 3 * u ≤ d := by dsimp only [d, u]; omega
    have hdhi : d ≤ q / 2 := by dsimp only [d]; omega
    have hloss_le_d : loss ≤ d := by dsimp only [d]; omega
    have hN2q : N.card ≤ 2 * q := by omega
    have hbill_Z : (billQ3Even q loss N.card d : ℤ) + ((q + 3 : ℤ) - (N.card : ℤ)) ≤
        3 * (d : ℤ) + 3 * (u : ℤ) + 40 := by
      unfold billQ3Even; dsimp only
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
        have hpeel_le : peelCap q N.card - peelCap q (N.card - (N.card + d - (q + 3))) ≤ 11 + loss := by
          have := peelCap_le_of_le_two_q hN2q; omega
        omega
    by_cases hk_sm : k ≤ 2 * u
    · have hbud : U.card + billQ3Even q loss N.card d ≤ q * d := by
        have h1 : (U.card : ℤ) + (billQ3Even q loss N.card d : ℤ) ≤
            ((q + 3 : ℤ) * (k : ℤ) + (x : ℤ)) + (3 * (d : ℤ) + 3 * (u : ℤ) + 40 - ((q + 3 : ℤ) - (N.card : ℤ))) := by
          have hUnat : U.card ≤ (q + 3) * k + x := by rw [hU_eq]; omega
          have hUZ : (U.card : ℤ) ≤ ((q : ℤ) + 3) * (k : ℤ) + (x : ℤ) := by exact_mod_cast hUnat
          linarith
        have hNxZ : (N.card : ℤ) + (x : ℤ) ≤ (q + 3 : ℤ) + (d : ℤ) + 8 := by omega
        have hkZ : (k : ℤ) ≤ 2 * (u : ℤ) := by exact_mod_cast hk_sm
        have hql : 12 * (u : ℤ) ≤ (q : ℤ) ∧ (q : ℤ) ≤ 12 * (u : ℤ) + 11 := by dsimp only [u]; omega
        have hdloZ : 3 * (u : ℤ) ≤ (d : ℤ) := by exact_mod_cast hdlo
        have hdhiZ : 2 * (d : ℤ) ≤ (q : ℤ) := by omega
        have huZ : (500 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu500
        have htot : (U.card : ℤ) + (billQ3Even q loss N.card d : ℤ) ≤ (q : ℤ) * (d : ℤ) := by
          nlinarith only [h1, hNxZ, hkZ, hql.1, hql.2, hdloZ, hdhiZ, huZ]
        exact_mod_cast htot
      have hcontra := low_depth_q3_noWideFan11_step free (by omega) hk1 sub disj stepL hdeg_ge
        hnoFan hnoWide11 (by omega) (by omega) hNpos hnq hsafe_or hbud
      dsimp only [T] at hshort; omega
    · have hsum := closed_layer_super_relV_sum_q3_noWideFan11 (b := b) (d := d) (P := pLinC (q + 3) 1)
        free (by omega) hk1 (by dsimp only [b]; omega) (by dsimp only [b]; omega)
        (by omega) (by omega) sub disj stepL hdeg_ge hnoFan hnoWide11
        (pLinC_mono (q + 3) 1) hlow_global hshort hNpos hnq hsafe_or
      set gNat : ℕ → ℕ := gSuperQ3Even q k b N.card loss d (pLinC (q + 3) 1)
      have hg_ell : ∀ j, 1 ≤ j → j ≤ k → 2 * (pLinC (q + 3) 1 (k - j + 1) - N.card) ≤ gNat j := by
        intro j hj1 hjk
        have hR_ell : ∀ R, k - j + 1 ≤ R → pLinC (q + 3) 1 (k - j + 1) - N.card ≤
            ellTrue (q + 3) k R N.card loss (pLinC (q + 3) 1) j := by
          intro R hR; unfold ellTrue; dsimp only
          by_cases hRt : R ≤ k - j
          · omega
          · rw [ite_eq_right hRt, ite_eq_left hR]
            split_ifs
            · exact (le_max_right _ _).trans (le_max_left _ _)
            · exact le_max_right _ _
        unfold gNat gSuperQ3Even
        rw [Nat.two_mul]
        exact Nat.add_le_add
          ((hR_ell (q - b) (by dsimp only [b]; omega)).trans (le_max_left _ _))
          ((hR_ell b (by dsimp only [b]; omega)).trans (le_max_left _ _))
      have habel := abel_superQ3_even (L := L) (q := q) (k := k) (shift := shift) (dTop := dTop)
        (nCard := N.card) (e := e) (x := x) (m2 := 2 * u) (fc := fc) (g := gNat)
        (by omega) hk1 hshift hdTop_le (by omega)
        (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
        (fun j hjk => hfc_mono j (by omega)) (fun j hjk => hfc_step j (by omega))
        (fun j => layerFanDeltaCount_le_pred D V q 3 L j)
        (fun j hj1 hjk => hIH j hj1 (by omega)) hU_eq hNx
        (fun j₁ j₂ _ hle _ => gSuperQ3Even_antitone_j (pLinC_mono (q + 3) 1) (by omega) hle)
        hg_ell hsum
      dsimp only at habel
      set g_ex : ℕ → ℤ := fun t => (gNat (k - t) : ℤ) - 2 * ((pLinC (q + 3) 1 (t + 1) : ℤ) - (N.card : ℤ))
      have hg_pt : ∀ t < 2 * u,
          ((dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) +
            (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)) -
            2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) - 2 -
            2 * (3 * (d : ℤ) + 3 * (u : ℤ) + 40) ≤ g_ex t := by
        intro t ht
        have hkt : k - (k - t) = t := by omega
        have hg_dp : (deltaQ3REven q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) +
            (deltaQ3REven q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) ≤ (gNat (k - t) : ℤ) := by
          unfold gNat gSuperQ3Even
          exact_mod_cast Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
        have hsub1 : (dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) -
            (billQ3Even q loss N.card d : ℤ) ≤
            (deltaQ3REven q k (q - b) N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3REven; rw [hkt]; omega
        have hsub2 : (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ) -
            (billQ3Even q loss N.card d : ℤ) ≤
            (deltaQ3REven q k b N.card loss d (pLinC (q + 3) 1) (k - t) : ℤ) := by
          unfold deltaQ3REven; rw [hkt]; omega
        have hp_eq : (pLinC (q + 3) 1 (t + 1) : ℤ) = ((q + 2 : ℕ) : ℤ) * (t : ℤ) + (q + 3 : ℤ) := by
          unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
          push_cast; ring
        dsimp only [g_ex]; rw [hp_eq]
        linarith [show 2 * ((q + 2 : ℕ) : ℤ) * (t : ℤ) = 2 * (((q + 2 : ℕ) : ℤ) * (t : ℤ)) by ring]
      have hcert := q3_caseC_phi_cert_even_6000 hq6000 heven hdlo hdhi (g := g_ex) hg_pt
      have hx_quad : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤
          ((d : ℤ) + 7) * ((d : ℤ) + 8) := by
        have hNle : (N.card : ℤ) - ((q + 3 : ℕ) : ℤ) ≤ (d : ℤ) + 8 - (x : ℤ) := by omega
        have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
        have h1 : 2 * ((N.card : ℤ) - ((q + 3 : ℕ) : ℤ)) * (x : ℤ) ≤ 2 * ((d : ℤ) + 8 - (x : ℤ)) * (x : ℤ) :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
        have hsq : (0 : ℤ) ≤ ((x : ℤ) - ((d : ℤ) + 7)) * ((x : ℤ) - ((d : ℤ) + 8)) := by
          have : (x : ℤ) ≤ (d : ℤ) + 7 ∨ (d : ℤ) + 8 ≤ (x : ℤ) := by omega
          rcases this with h | h
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · exact mul_nonneg (by linarith) (by linarith)
        nlinarith only [h1, hsq]
      set rZ : ℤ := ((q + 3 : ℕ) : ℤ)
      have h2k_le : 2 * (k : ℤ) ≤ (q : ℤ) - 4 := by dsimp only [b] at hkb; omega
      have heZ : (e : ℤ) ≤ (d : ℤ) + 8 := by omega
      have hrk_le : 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ))) ≤
          rZ * ((q : ℤ) - 4) * (2 * rZ + (q : ℤ) - 4 + 32 + 4 * (d : ℤ)) := by
        have h1 : 2 * (rZ * (k : ℤ)) ≤ rZ * ((q : ℤ) - 4) := by
          have := mul_le_mul_of_nonneg_left h2k_le (by positivity : (0 : ℤ) ≤ rZ)
          have hid : rZ * (2 * (k : ℤ)) = 2 * (rZ * (k : ℤ)) := by ring
          linarith
        have h2 : 2 * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ)) ≤
            2 * rZ + (q : ℤ) - 4 + 32 + 4 * (d : ℤ) := by linarith
        have hp := mul_le_mul h1 h2 (by dsimp only [rZ]; omega) (mul_nonneg (by dsimp only [rZ]; omega) (by omega))
        have hid : 2 * (rZ * (k : ℤ)) * (2 * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ))) =
            4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) - 2 + 2 * (e : ℤ))) := by ring
        linarith
      have hid4 : 4 * ((d : ℤ) + 7) * ((d : ℤ) + 8) = 4 * (((d : ℤ) + 7) * ((d : ℤ) + 8)) := by ring
      dsimp only [rZ, g_ex, u] at habel hcert hx_quad hrk_le
      linarith

open Classical in
/-- **Bounded-Excess Layer Structure (`bounded_excess_layer_structure_even`):**
For ANY `Δ = 3` layer system `L` (`1 ≤ b_lim ≤ q / 2`, `shift ≤ 3`, `|L 1| = q + 3 - shift`),
if `E_top ≤ 3` AND `k_wide := ((Icc 1 (b_lim - 1)).filter (fun i => HasWideFan11 (L i) (L (i + 1)))).card ≤ 3`,
then:
1. For EVERY `1 ≤ s ≤ b_lim`, the excess `e_s ≤ E_top + k_wide ≤ 6` (`≤ 7`),
2. For EVERY `2 ≤ i ≤ b_lim`, `q + 2 ≤ (L i).card`,
3. For EVERY `1 ≤ a ≤ c ≤ b_lim`, `((Icc a c).biUnion L).card ≤ (q + 3) * (c + 1 - a) + 6`,
4. The set of non-exact indices `BadIdx := (Icc 2 b_lim).filter (fun i => (L i).card ≠ if HasMinFanDelta (L (i - 1)) (L i) then q + 2 else q + 3)` has cardinality `≤ E_top + 2 * k_wide`! -/
theorem bounded_excess_layer_structure_even {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift b_lim : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hb1 : 1 ≤ b_lim) (hblim : b_lim ≤ q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ b_lim → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ b_lim → 1 ≤ j → j ≤ b_lim → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ b_lim - 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hfloor : ∀ s, 1 ≤ s → s ≤ b_lim →
      (q + 3) * s - shift - layerFanDeltaCount D V q 3 L s ≤ ((Icc 1 s).biUnion L).card)
    (hE_top : ((Icc 1 b_lim).biUnion L).card -
      ((q + 3) * b_lim - shift - layerFanDeltaCount D V q 3 L b_lim) ≤ 3)
    (hk_wide : ((Icc 1 (b_lim - 1)).filter (fun i => HasWideFan11 D V q (L i) (L (i + 1)))).card ≤ 3) :
    let fc := layerFanDeltaCount D V q 3 L
    let e : ℕ → ℕ := fun s => ((Icc 1 s).biUnion L).card - ((q + 3) * s - shift - fc s)
    let Wide := (Icc 1 (b_lim - 1)).filter (fun i => HasWideFan11 D V q (L i) (L (i + 1)))
    (∀ s, 1 ≤ s → s ≤ b_lim → e s ≤ e b_lim + (Wide.filter (fun i => s ≤ i)).card) ∧
    (∀ i, 2 ≤ i → i ≤ b_lim → q + 2 ≤ (L i).card) ∧
    (∀ a c, 1 ≤ a → a ≤ c → c ≤ b_lim → ((Icc a c).biUnion L).card ≤ (q + 3) * (c + 1 - a) + 6) ∧
    (((Icc 2 b_lim).filter (fun i =>
      (L i).card ≠ if HasMinFanDelta D V q 3 (L (i - 1)) (L i) then q + 2 else q + 3)).card ≤
      e b_lim + 2 * Wide.card) := by
  classical
  intro fc e Wide
  -- Helper: `|S(m + 1)| = |S(m)| + |L(m + 1)|` and exact step relation for `e`:
  have hcard_succ : ∀ m, 1 ≤ m → m < b_lim →
      ((Icc 1 (m + 1)).biUnion L).card = ((Icc 1 m).biUnion L).card + (L (m + 1)).card := by
    intro m hm1 hmb
    have hdisj : Disjoint (L (m + 1)) ((Icc 1 m).biUnion L) :=
      disjoint_right.mpr fun y hy hym => by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        exact disjoint_left.mp (disj (m + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
          (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hym hyi
    have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [heq, biUnion_insert, card_union_of_disjoint hdisj]; omega
  have hsub_le : ∀ s, 1 ≤ s → s ≤ b_lim → shift + fc s ≤ (q + 3) * s := fun s hs1 hsb => by
    have := layerFanDeltaCount_le_pred D V q 3 L s
    have : (q + 3) * s = q * s + 3 * s := by ring
    have : s ≤ q * s := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [fc]; omega
  -- Part 1: Downward induction on `d = b_lim - s`: `e s ≤ e b_lim + |Wide ∩ [s, b_lim - 1]|` (so `e s ≤ 6 ≤ 7`)!
  have he_bound : ∀ s, 1 ≤ s → s ≤ b_lim → e s ≤ e b_lim + (Wide.filter (fun i => s ≤ i)).card := by
    intro s hs1 hsb
    suffices ∀ d, d ≤ b_lim - 1 →
        e (b_lim - d) ≤ e b_lim + (Wide.filter (fun i => b_lim - d ≤ i)).card by
      have h := this (b_lim - s) (by omega)
      rwa [show b_lim - (b_lim - s) = s by omega] at h
    intro d
    induction d with
    | zero => intro _; simp [show b_lim - 0 = b_lim by omega]
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      set m := b_lim - (d + 1)
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have hmb : m < b_lim := by dsimp only [m]; omega
      have hms : b_lim - d = m + 1 := by dsimp only [m]; omega
      rw [hms] at hnext
      have hnext_le6 : e (m + 1) ≤ 6 := by
        have hfw : (Wide.filter (fun i => m + 1 ≤ i)).card ≤ Wide.card := card_le_card (filter_subset _ _)
        dsimp only [e, fc, Wide] at hnext hfw hE_top hk_wide ⊢; omega
      have hWsub : Wide.filter (fun i => m + 1 ≤ i) ⊆ Wide.filter (fun i => m ≤ i) :=
        fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, by have := (mem_filter.mp hi).2; omega⟩
      by_cases hm_eq1 : m = 1
      · have he1 : e 1 = 0 := by
          dsimp only [e, fc]
          rw [layerFanDeltaCount_one, Nat.mul_one, Nat.sub_zero, Icc_self, singleton_biUnion, hL1_eq]
          omega
        rw [hm_eq1, he1]; exact Nat.zero_le _
      · by_cases hfan : HasMinFanDelta D V q 3 (L m) (L (m + 1))
        · obtain ⟨N', _, hN'fan⟩ := hfan
          have hTcard : (L (m + 1)).card = q + 2 := by have := hN'fan.2.2.2.2.2.1; omega
          have hfc_next := layerFanDeltaCount_succ_of_fan D V q 3 L hm1 ⟨N', ‹_›, hN'fan⟩
          have hc := hcard_succ m hm1 hmb
          have hmul : (q + 3) * (m + 1) = (q + 3) * m + (q + 3) := by ring
          have hfl_m := hfloor m hm1 (by omega)
          have hfl_m1 := hfloor (m + 1) (by omega) (by omega)
          have hsub_m := hsub_le m hm1 (by omega)
          have hem_eq : e m = e (m + 1) := by dsimp only [e, fc] at *; omega
          have hWc := card_le_card hWsub
          omega
        · by_cases hwide : HasWideFan11 D V q (L m) (L (m + 1))
          · obtain ⟨N', _, hN'wide⟩ := hwide
            have hTcard : (L (m + 1)).card = q + 2 := hN'wide.2.2.2.2.2.1
            have hfc_next := layerFanDeltaCount_succ_of_not_fan D V q 3 L hm1 hfan
            have hc := hcard_succ m hm1 hmb
            have hmul : (q + 3) * (m + 1) = (q + 3) * m + (q + 3) := by ring
            have hfl_m := hfloor m hm1 (by omega)
            have hfl_m1 := hfloor (m + 1) (by omega) (by omega)
            have hsub_m := hsub_le m hm1 (by omega)
            have hem_eq : e m = e (m + 1) + 1 := by dsimp only [e, fc] at *; omega
            have hm_mem : m ∈ Wide.filter (fun i => m ≤ i) :=
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, by omega⟩, ⟨N', ‹_›, hN'wide⟩⟩, le_rfl⟩
            have hm_not : m ∉ Wide.filter (fun i => m + 1 ≤ i) := by simp [mem_filter]
            have hins : insert m (Wide.filter (fun i => m + 1 ≤ i)) ⊆ Wide.filter (fun i => m ≤ i) :=
              insert_subset hm_mem hWsub
            have hWc := card_le_card hins
            rw [card_insert_of_notMem hm_not] at hWc
            omega
          · -- Neither `HasMinFanDelta` nor `HasWideFan11`: `e m ≤ e (m + 1)` by `excess_drop_step_contra_even_6000`!
            have hem_le : e m ≤ e (m + 1) := by
              by_contra hgt
              push Not at hgt
              set k := m - 1
              have hkm : k + 1 = m := by dsimp only [k]; omega
              have hkm2 : k + 2 = m + 1 := by omega
              exact excess_drop_step_contra_even_6000 (L := L) (q := q) (shift := shift) (k := k)
                hq6000 heven free reg hshift (by omega) (by omega)
                (fun i hi1 hik => sub i hi1 (by omega))
                (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
                (fun i hi1 hik => stepL i hi1 (by omega))
                (fun j hj1 hjk => hfloor j hj1 (by omega))
                (by rw [hkm, hkm2]; exact hfan)
                (by rw [hkm, hkm2]; exact hwide)
                (by rw [hkm2]; exact hnext_le6.trans (by omega))
                (by rw [hkm, hkm2]; exact hgt)
            have hWc := card_le_card hWsub
            omega
  have he_le6 : ∀ s, 1 ≤ s → s ≤ b_lim → e s ≤ 6 := fun s hs1 hsb => by
    have h1 := he_bound s hs1 hsb
    have h2 : (Wide.filter (fun i => s ≤ i)).card ≤ Wide.card := card_le_card (filter_subset _ _)
    dsimp only [e, fc, Wide] at h1 h2 hE_top hk_wide ⊢; omega
  -- Exact step identity for `L (m + 1)` (`1 ≤ m < b_lim`):
  have hstep_L : ∀ m, 1 ≤ m → m < b_lim →
      (L (m + 1)).card + e m = (if HasMinFanDelta D V q 3 (L m) (L (m + 1)) then q + 2 else q + 3) + e (m + 1) := by
    intro m hm1 hmb
    have hc := hcard_succ m hm1 hmb
    have hmul : (q + 3) * (m + 1) = (q + 3) * m + (q + 3) := by ring
    have hfl_m := hfloor m hm1 (by omega)
    have hfl_m1 := hfloor (m + 1) (by omega) (by omega)
    have hsub_m := hsub_le m hm1 (by omega)
    split_ifs with hfan
    · have hfc_next := layerFanDeltaCount_succ_of_fan D V q 3 L hm1 hfan
      dsimp only [e, fc] at *; omega
    · have hfc_next := layerFanDeltaCount_succ_of_not_fan D V q 3 L hm1 hfan
      dsimp only [e, fc] at *; omega
  -- Helper: if `m ∈ Wide`, then `e m = e (m + 1) + 1` and `(L (m + 1)).card = q + 2`!
  -- If `m ∉ Wide`, then `e m ≤ e (m + 1)`!
  have hdrop_only_wide : ∀ m, 1 ≤ m → m < b_lim →
      (m ∈ Wide → (L (m + 1)).card = q + 2 ∧ e m ≤ e (m + 1) + 1) ∧
      (m ∉ Wide → e m ≤ e (m + 1)) := by
    intro m hm1 hmb
    constructor
    · intro hmW
      dsimp only [Wide] at hmW
      obtain ⟨N', _, hN'wide⟩ := (mem_filter.mp hmW).2
      have hTcard : (L (m + 1)).card = q + 2 := hN'wide.2.2.2.2.2.1
      have hst := hstep_L m hm1 hmb
      split_ifs at hst <;> omega
    · intro hmNotW
      have hnoW : ¬ HasWideFan11 D V q (L m) (L (m + 1)) := fun hw =>
        hmNotW (by dsimp only [Wide]; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, by omega⟩, hw⟩)
      by_cases hfan : HasMinFanDelta D V q 3 (L m) (L (m + 1))
      · obtain ⟨N', _, hN'fan⟩ := hfan
        have hTcard : (L (m + 1)).card = q + 2 := by have := hN'fan.2.2.2.2.2.1; omega
        have hst := hstep_L m hm1 hmb
        rw [ite_eq_left ⟨N', ‹_›, hN'fan⟩] at hst; omega
      · by_cases hm1eq : m = 1
        · have he1 : e 1 = 0 := by
            dsimp only [e, fc]
            rw [layerFanDeltaCount_one, Nat.mul_one, Nat.sub_zero, Icc_self, singleton_biUnion, hL1_eq]; omega
          rw [hm1eq, he1]; exact Nat.zero_le _
        · by_contra hgt
          push Not at hgt
          set k := m - 1
          have hkm : k + 1 = m := by dsimp only [k]; omega
          have hkm2 : k + 2 = m + 1 := by omega
          exact excess_drop_step_contra_even_6000 (L := L) (q := q) (shift := shift) (k := k)
            hq6000 heven free reg hshift (by omega) (by omega)
            (fun i hi1 hik => sub i hi1 (by omega))
            (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
            (fun i hi1 hik => stepL i hi1 (by omega))
            (fun j hj1 hjk => hfloor j hj1 (by omega))
            (by rw [hkm, hkm2]; exact hfan)
            (by rw [hkm, hkm2]; exact hnoW)
            (by rw [hkm2]; exact (he_le6 (m + 1) (by omega) (by omega)).trans (by omega))
            (by rw [hkm, hkm2]; exact hgt)
  -- Part 2: `q + 2 ≤ (L i).card` for EVERY `2 ≤ i ≤ b_lim`!
  have hL_ge : ∀ i, 2 ≤ i → i ≤ b_lim → q + 2 ≤ (L i).card := by
    intro i hi2 hib
    set m := i - 1
    have hms : m + 1 = i := by dsimp only [m]; omega
    by_cases hmW : m ∈ Wide
    · have := ((hdrop_only_wide m (by omega) (by omega)).1 hmW).1
      rw [hms] at this; exact this.ge
    · have hle := (hdrop_only_wide m (by omega) (by omega)).2 hmW
      have hst := hstep_L m (by omega) (by omega)
      rw [hms] at hst hle; split_ifs at hst <;> omega
  -- Part 3: `((Icc a c).biUnion L).card ≤ (q + 3) * (c + 1 - a) + 6` for ALL `1 ≤ a ≤ c ≤ b_lim`!
  have hinterval : ∀ a c, 1 ≤ a → a ≤ c → c ≤ b_lim → ((Icc a c).biUnion L).card ≤ (q + 3) * (c + 1 - a) + 6 := by
    intro a c ha1 hac hcb
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      have hec := he_le6 c (by omega) hcb
      have hflc := hfloor c (by omega) hcb
      have hsc : shift + fc c ≤ (q + 3) * c := hsub_le c (by omega) hcb
      dsimp only [e, fc] at hec
      rw [show c + 1 - 1 = c by omega]; omega
    · have hdisj_ac : Disjoint ((Icc 1 (a - 1)).biUnion L) ((Icc a c).biUnion L) :=
        disjoint_left.mpr fun y h1 h2 => by
          obtain ⟨i1, hi1, hy1⟩ := mem_biUnion.mp h1
          obtain ⟨i2, hi2, hy2⟩ := mem_biUnion.mp h2
          exact disjoint_left.mp (disj i1 i2 (mem_Icc.mp hi1).1 (by have := (mem_Icc.mp hi1).2; omega)
            (by have := (mem_Icc.mp hi2).1; omega) (by have := (mem_Icc.mp hi2).2; omega)
            (by have := (mem_Icc.mp hi1).2; have := (mem_Icc.mp hi2).1; omega)) hy1 hy2
      have hun_eq : Icc 1 c = Icc 1 (a - 1) ∪ Icc a c := by
        ext i; simp only [mem_Icc, mem_union]; omega
      have hcard_un : ((Icc 1 c).biUnion L).card = ((Icc 1 (a - 1)).biUnion L).card + ((Icc a c).biUnion L).card := by
        rw [hun_eq, union_biUnion, card_union_of_disjoint hdisj_ac]
      have hfl_a1 := hfloor (a - 1) (by omega) (by omega)
      have he_c := he_le6 c (by omega) hcb
      have hfl_c := hfloor c (by omega) hcb
      have hsub_a1 := hsub_le (a - 1) (by omega) (by omega)
      have hsub_c := hsub_le c (by omega) hcb
      have hfc_le : fc (a - 1) ≤ fc c := layerFanDeltaCount_mono D V q 3 L (by omega)
      have hmul : (q + 3) * c = (q + 3) * (a - 1) + (q + 3) * (c + 1 - a) := by
        rw [← Nat.mul_add]; congr 1; omega
      dsimp only [e, fc] at he_c hfc_le hsub_a1 hsub_c ⊢; omega
  -- Part 4: Count non-exact indices `BadIdx`: each `i ∈ BadIdx` has `i - 1 ∈ Wide` OR `e (i - 1) < e i`!
  -- By telescoping `∑_{m=1}^{b_lim - 1} (e (m + 1) - e m) ≤ e b_lim + Wide.card`, at most `e b_lim + Wide.card`
  -- steps have `e m < e (m + 1)`, plus at most `Wide.card` wide steps -> total `≤ e b_lim + 2 * Wide.card`!
  have hbad_card : ((Icc 2 b_lim).filter (fun i =>
      (L i).card ≠ if HasMinFanDelta D V q 3 (L (i - 1)) (L i) then q + 2 else q + 3)).card ≤
      e b_lim + 2 * Wide.card := by
    let Up := (Icc 1 (b_lim - 1)).filter (fun m => e m < e (m + 1))
    have hUp_card : Up.card ≤ e b_lim + Wide.card := by
      have hsum_step : ∑ m ∈ Icc 1 (b_lim - 1), (e (m + 1) - e m) ≤ e b_lim + Wide.card := by
        have hZ : ∑ m ∈ Icc 1 (b_lim - 1), ((e (m + 1) - e m : ℕ) : ℤ) ≤
            ∑ m ∈ Icc 1 (b_lim - 1), (((e (m + 1) : ℤ) - (e m : ℤ)) + (if m ∈ Wide then 1 else 0)) := by
          refine sum_le_sum fun m hm => ?_
          have hm1 := (mem_Icc.mp hm).1; have hmb := (mem_Icc.mp hm).2
          by_cases hmW : m ∈ Wide
          · rw [ite_eq_left hmW]
            have := ((hdrop_only_wide m hm1 (by omega)).1 hmW).2
            omega
          · rw [ite_eq_right hmW]
            have := (hdrop_only_wide m hm1 (by omega)).2 hmW
            omega
        have htele : ∑ m ∈ Icc 1 (b_lim - 1), ((e (m + 1) : ℤ) - (e m : ℤ)) = (e b_lim : ℤ) - (e 1 : ℤ) := by
          suffices ∀ n, 1 ≤ n → ∑ m ∈ Icc 1 (n - 1), ((e (m + 1) : ℤ) - (e m : ℤ)) = (e n : ℤ) - (e 1 : ℤ) from
            this b_lim hb1
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ n hn ih =>
            rw [Nat.add_sub_cancel]
            have hIcc : Icc 1 n = insert n (Icc 1 (n - 1)) := by
              ext a; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, sum_insert (by simp [mem_Icc]; omega), ih]; ring
        have hWsum : ∑ m ∈ Icc 1 (b_lim - 1), (if m ∈ Wide then (1 : ℤ) else 0) = (Wide.card : ℤ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext m; simp only [mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨filter_subset _ _ h, h⟩⟩
        rw [sum_add_distrib, htele, hWsum] at hZ
        have hnatZ : ((∑ m ∈ Icc 1 (b_lim - 1), (e (m + 1) - e m) : ℕ) : ℤ) ≤ (e b_lim : ℤ) + (Wide.card : ℤ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℤ) (e 1)]
        exact_mod_cast hnatZ
      have hUp_le : Up.card ≤ ∑ m ∈ Icc 1 (b_lim - 1), (e (m + 1) - e m) := by
        calc Up.card = ∑ _m ∈ Up, 1 := by simp
          _ ≤ ∑ m ∈ Up, (e (m + 1) - e m) := sum_le_sum fun m hm => by have := (mem_filter.mp hm).2; omega
          _ ≤ ∑ m ∈ Icc 1 (b_lim - 1), (e (m + 1) - e m) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      omega
    have hBad_sub : ((Icc 2 b_lim).filter (fun i =>
        (L i).card ≠ if HasMinFanDelta D V q 3 (L (i - 1)) (L i) then q + 2 else q + 3)) ⊆
        (Wide ∪ Up).image (fun m => m + 1) := by
      intro i hi
      obtain ⟨hiI, hne⟩ := mem_filter.mp hi
      obtain ⟨hi2, hib⟩ := mem_Icc.mp hiI
      refine mem_image.mpr ⟨i - 1, ?_, by omega⟩
      by_cases hmW : i - 1 ∈ Wide
      · exact mem_union_left _ hmW
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
        have hle := (hdrop_only_wide (i - 1) (by omega) (by omega)).2 hmW
        have hst := hstep_L (i - 1) (by omega) (by omega)
        rw [show i - 1 + 1 = i by omega] at hst hle ⊢
        omega
    have h1 := (card_le_card hBad_sub).trans card_image_le
    have h2 := card_union_le Wide Up
    omega
  exact ⟨he_bound, hL_ge, hinterval, hbad_card⟩


/-! ### 2. Even-`q` Excess-7 Pillars 1–3 & Non-Circular `F_weak_even` Membership -/

/-- **Even-`q` Pillar 1 (Excess-7 Version, `80 ≤ q`):**
Allows `((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 3) + 7` (covering ALL bounded-excess
layer systems with `e ≤ 6`) using the exact all-positive degree-5 polynomial in `v = q - 80`! -/
theorem even_interior_no_backarc_excess7 {D : CH.Digraph} {V M_j : Finset ℕ} {L : ℕ → Finset ℕ}
    {q j z0 : ℕ}
    (hq80 : 80 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hj2 : 2 ≤ j) (_hjb : j ≤ q / 2)
    (sub : ∀ i, 1 ≤ i → i ≤ j + 1 → L i ⊆ V)
    (stepL : ∀ i, 1 ≤ i → i ≤ j → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 3) + 7)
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
  have hno_hit_Nprev : ∀ x ∈ Nprev, ∀ m, m + 7 ≤ q → ¬ Walk D V z0 x m := fun x hx m hm wk =>
    minFan3_no_short_walk_T_to_N' (by omega) free reg hNprev_fan hz0_Lj hx (by omega) wk
  set U_prev := (Icc 1 (j - 2)).biUnion L
  set R_prev := L (j - 1) \ Nprev
  have hR_le2 : R_prev.card ≤ 2 := by
    have := card_sdiff_add_card_eq_card hNprev_sub
    have := hNprev_fan.2.2.2.1; dsimp only [R_prev]; omega
  refine disjoint_left.mpr fun u1 hu1_out hu1_Uj => ?_
  have hz0_u1 : D z0 u1 = true := (mem_outN.mp hu1_out).2
  have hu1_V : u1 ∈ V := (mem_outN.mp hu1_out).1
  have hu1_not_Nprev : u1 ∉ Nprev := fun hm =>
    hno_hit_Nprev u1 hm 1 (by omega) (.step hu1_V hz0_u1 (.refl u1))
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
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (j - 1) (by omega) (by omega) u1 hu1_Lprev hy_out)
        obtain ⟨ha1, haj⟩ := mem_Icc.mp ha
        by_cases ha_prev : a ≤ j - 2
        · exact (hy_notU (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩)).elim
        · by_cases ha_j1 : a = j - 1
          · have hyL : y ∈ L (j - 1) := ha_j1 ▸ hya
            have hyne : y ≠ u1 := fun he => loopfree free (by omega) hu1_V (he ▸ hu1y)
            have hyNotN : y ∉ Nprev := fun hm =>
              hno_hit_Nprev y hm 2 (by omega) (.step hu1_V hz0_u1 (.step hyV hu1y (.refl y)))
            exact mem_union_left _ (mem_erase.mpr ⟨hyne, mem_sdiff.mpr ⟨hyL, hyNotN⟩⟩)
          · have hyLj : y ∈ L j := (show a = j by omega) ▸ hya
            rw [hLj_eq, mem_insert] at hyLj
            rcases hyLj with hyz | hyM
            · rw [hyz] at hu1y
              exact (free z0 2 (by omega) (by omega)
                (Walk.step hu1_V hz0_u1 (Walk.step hz0_V hu1y (.refl z0)))).elim
            · exact mem_union_right _ hyM
      have hcard_rhs : (R_prev.erase u1 ∪ M_j).card ≤ q + 2 := by
        have h1 := card_union_le (R_prev.erase u1) M_j
        have h2 : (R_prev.erase u1).card = R_prev.card - 1 := card_erase_of_mem hu1_R
        omega
      have hex_in : (outN D V u1 ∩ U_prev).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        have hsub_s : outN D V u1 ⊆ outN D V u1 \ U_prev := fun y hy =>
          mem_sdiff.mpr ⟨hy, fun hU => by
            have : y ∈ outN D V u1 ∩ U_prev := mem_inter.mpr ⟨hy, hU⟩
            rw [h0] at this; exact notMem_empty y this⟩
        have := (reg u1 hu1_V).ge.trans ((card_le_card (hsub_s.trans hsub_out)).trans hcard_rhs)
        omega
      obtain ⟨uStar, huStar⟩ := hex_in
      obtain ⟨huStar_out, huStar_U⟩ := mem_inter.mp huStar
      exact ⟨uStar, huStar_U, 2, le_rfl,
        .step hu1_V hz0_u1 (.step (mem_outN.mp huStar_out).1 (mem_outN.mp huStar_out).2 (.refl uStar))⟩
  obtain ⟨uStar, huStar_U, lStar, hlStar, wkStar⟩ := hex_uStar
  have hU_sub_V : U_prev ⊆ V := biUnion_subset.mpr fun i hi =>
    sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hdeg_U : ∀ s < q - 10, ∀ x ∈ ball D U_prev uStar s, q + 1 ≤ (outN D U_prev x).card := by
    intro s hs x hxB
    obtain ⟨hxU, m, hms, wk_x⟩ := mem_ball.mp hxB
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    have hxV : x ∈ V := hU_sub_V hxU
    have hsplit : outN D V x ⊆ outN D U_prev x ∪ R_prev := by
      intro y hy
      have hyV : y ∈ V := (mem_outN.mp hy).1
      have hxy : D x y = true := (mem_outN.mp hy).2
      obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) x hxi hy)
      obtain ⟨ha1, _⟩ := mem_Icc.mp ha
      by_cases ha_prev : a ≤ j - 2
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩, hxy⟩)
      · have hyL : y ∈ L (j - 1) := (show a = j - 1 by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega) ▸ hya
        have hyNotN : y ∉ Nprev := fun hm =>
          hno_hit_Nprev y hm (lStar + m + 1) (by omega) ((wkStar.append (wk_x.mono hU_sub_V)).snoc hyV hxy)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hyL, hyNotN⟩)
    have hc := (reg x hxV).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  have hrec := above_diag_ball_recurrence_even (D := D) (W := U_prev) (q := q) (u₀ := uStar) (t_max := q - 10)
    (by omega) (by omega) (free.mono_set hU_sub_V) huStar_U hdeg_U (q - 11) (by omega)
  rw [show q - 11 + 1 = q - 10 by omega] at hrec
  have hSp_le : (puncture D U_prev uStar (q - 10)).card ≤ U_prev.card :=
    card_le_card fun x hx => puncture_sub huStar_U hx
  set m := q - 11
  set Den := 6 * (q - 1) ^ 3 + 6 * m * (q - 1) ^ 2 + 3 * m * (m - 1) * (q - 1) + m * (m - 1) * (m - 2)
  have hbin := binomial_three_term_nat_even (q := q) (by omega) m (by dsimp only [m]; omega)
  have hrec' : q ^ m * (q * q - U_prev.card) ≤ (q - 1) ^ m * ((q - 1) * q) :=
    (Nat.mul_le_mul_left (q ^ m) (Nat.sub_le_sub_left hSp_le _)).trans hrec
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
  have hDen_le : Den * (q * q - U_prev.card) ≤ 6 * (q - 1) ^ 3 * ((q - 1) * q) :=
    Nat.le_of_mul_le_mul_left hmul6 (pow_pos (by omega) _)
  have h2U_le : 2 * U_prev.card ≤ (q - 4) * (q + 3) + 14 := by
    have : 2 * (q / 2 - 2) = q - 4 := by omega
    calc 2 * U_prev.card ≤ 2 * ((q / 2 - 2) * (q + 3) + 7) := Nat.mul_le_mul_left 2 hU_prev_card
      _ = (2 * (q / 2 - 2)) * (q + 3) + 14 := by ring
      _ = (q - 4) * (q + 3) + 14 := by rw [this]
  have h2UZ : 2 * (U_prev.card : ℤ) ≤ ((q : ℤ) - 4) * ((q : ℤ) + 3) + 14 := by
    have hZ : ((2 * U_prev.card : ℕ) : ℤ) ≤ (((q - 4) * (q + 3) + 14 : ℕ) : ℤ) := by exact_mod_cast h2U_le
    push_cast [Nat.cast_sub (by omega : 4 ≤ q)] at hZ; exact hZ
  have hU_lt : U_prev.card ≤ q * q := by zify; nlinarith
  have hDenZ : (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - (((q : ℤ) - 4) * ((q : ℤ) + 3) + 14)) ≤
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by
    have h1 : (Den : ℤ) * (2 * ((q * q - U_prev.card : ℕ) : ℤ)) ≤
        12 * (((q - 1 : ℕ) : ℤ) ^ 3 * (((q - 1 : ℕ) : ℤ) * (q : ℤ))) := by
      have hZ : ((Den * (q * q - U_prev.card) : ℕ) : ℤ) ≤
          ((6 * (q - 1) ^ 3 * ((q - 1) * q) : ℕ) : ℤ) := by exact_mod_cast hDen_le
      push_cast at hZ; linarith
    have h2 : 2 * (q : ℤ) * (q : ℤ) - (((q : ℤ) - 4) * ((q : ℤ) + 3) + 14) ≤
        2 * ((q * q - U_prev.card : ℕ) : ℤ) := by
      rw [Nat.cast_sub hU_lt]; push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Den)
    have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hq1Z] at h1
    have hid : 12 * (((q : ℤ) - 1) ^ 3 * (((q : ℤ) - 1) * (q : ℤ))) =
        12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by ring
    linarith
  set v : ℤ := (q : ℤ) - 80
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
  have hqZ : (q : ℤ) = v + 80 := by dsimp only [v]; ring
  have hpoly : (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - (((q : ℤ) - 4) * ((q : ℤ) + 3) + 14)) -
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) =
      4 * v ^ 5 + 1460 * v ^ 4 + 211944 * v ^ 3 + 15281884 * v ^ 2 + 546652340 * v + 7749061968 := by
    rw [hDen_cast, hqZ]; ring
  have hpos : (0 : ℤ) < (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - (((q : ℤ) - 4) * ((q : ℤ) + 3) + 14)) -
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by rw [hpoly]; positivity
  linarith

/-- **Even-`q` Excess-7 Backward-Ball Disjointness (`setBall2_L2_disj_PU_even_excess7`):**
For ANY `w ∈ U_j ∪ {z_other}` reached from `z` in `≤ b` steps (`b = q / 2`, even `q ≥ 80`),
with `|U_j| ≤ (b - 2) * (q + 3) + 7`, `w` CANNOT lie in `setBall2 D V L2 (b - 1)`! -/
theorem setBall2_L2_disj_PU_even_excess7 {D : CH.Digraph} {V U_j M_j L1 L2 N1 : Finset ℕ}
    {q z z_other w : ℕ}
    (hq80 : 80 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hUV : U_j ⊆ V) (hUcard : U_j.card ≤ (q / 2 - 2) * (q + 3) + 7)
    (hfanM : IsMinFanDelta D V q 3 M_j L1) (hMcard : M_j.card = q + 1)
    (hN1L1 : N1 ⊆ L1) (hfan1 : IsMinFanDelta D V q 3 N1 L2)
    (hL1_cl : ∀ x ∈ L1, x ∉ N1 → outN D V x ⊆ N1 ∪ L2)
    (hU_out : ∀ x ∈ U_j, outN D V x ⊆ U_j ∪ M_j ∪ {z, z_other})
    (hzo_out : outN D V z_other ⊆ U_j ∪ M_j ∪ {z, z_other} ∪ L1)
    (hzV : z ∈ V) (hzoV : z_other ∈ V) (hw : w ∈ U_j ∪ {z_other})
    (hwalk_zw : ∃ l ≤ q / 2, Walk D V z w l) :
    w ∉ setBall2 D V L2 (q / 2 - 1) := by
  classical
  set b := q / 2
  have hq_eq : q = 2 * b := by dsimp only [b]; omega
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
  obtain ⟨v1_0, hv1_0⟩ := card_pos.mp (by omega : 0 < V1.card)
  have hv1_0N1 : v1_0 ∈ N1 := (mem_filter.mp hv1_0).1
  have hv1_0d1 : (outN D N1 v1_0).card = 1 := (mem_filter.mp hv1_0).2
  have hv1_0_t2 : D v1_0 t2 = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv1_0N1 hv1_0d1 ht2L2)).2
  have hM_deg1 : ∀ y ∈ M_j, (outN D M_j y).card = 1 :=
    qfree_card_succ_outdeg_one (by omega) (free.mono_set hfanM.1) hMcard (minFan3_sinkFree (by omega) hfanM)
  have hno_M : ∀ y ∈ M_j, y ∉ ball D V w (b - 1) := by
    intro y hyM hyB
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp hyB
    have hy_v1 : D y v1_0 = true :=
      (mem_outN.mp (minFan3_V1_complete_T hfanM reg hyM (hM_deg1 y hyM) (hN1L1 hv1_0N1))).2
    exact free y (m0 + s + 1 + 1) (by omega) (by omega)
      (.step (hfan1.1 hv1_0N1) hy_v1 (.step (hfan1.2.1 ht2L2) hv1_0_t2 (wk_t2w.append wks)))
  have hno_arc_z : ∀ u ∈ ball D V w (b - 2), D u z ≠ true := by
    intro u huB huz
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp huB
    exact free z (lzw + s + 1) (by omega) (by omega) ((wk_zw.append wks).snoc hzV huz)
  have hno_zo_L1_early : z_other ∈ ball D V w (b - 3) → ∀ x ∈ L1, D z_other x ≠ true := by
    intro hzoB x hxL1 hzox
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp hzoB
    obtain ⟨v₁, hv₁V1, r, hr2, wkr⟩ := hL1_to_V1 x hxL1
    have hv₁N1 : v₁ ∈ N1 := (mem_filter.mp hv₁V1).1
    have hv₁d1 : (outN D N1 v₁).card = 1 := (mem_filter.mp hv₁V1).2
    have hv₁t2 : D v₁ t2 = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv₁N1 hv₁d1 ht2L2)).2
    have hcyc := ((wk_t2w.append wks).snoc (hfanM.2.1 hxL1) hzox).append (wkr.snoc (hfan1.2.1 ht2L2) hv₁t2)
    exact free t2 (m0 + s + 1 + (r + 1)) (by omega) (by omega) hcyc
  have hno_zo_V1 : z_other ∈ ball D V w (b - 2) → ∀ v₁ ∈ V1, D z_other v₁ ≠ true := by
    intro hzoB v₁ hv₁V1 hzov1
    obtain ⟨_, s, hs, wks⟩ := mem_ball.mp hzoB
    have hv₁N1 : v₁ ∈ N1 := (mem_filter.mp hv₁V1).1
    have hv₁d1 : (outN D N1 v₁).card = 1 := (mem_filter.mp hv₁V1).2
    have hv₁t2 : D v₁ t2 = true := (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv₁N1 hv₁d1 ht2L2)).2
    exact free t2 (m0 + s + 1 + 1) (by omega) (by omega)
      (((wk_t2w.append wks).snoc (hfan1.1 hv₁N1) hzov1).snoc (hfan1.2.1 ht2L2) hv₁t2)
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
  have hpunc_ub : (puncture D V w (b - 1)).card ≤ (b - 2) * (q + 3) + 11 := by
    have h1 := card_le_card hpunc_sub
    have h2 := card_union_le (U_j ∪ {z_other}) (L1 \ V1)
    have h3 := card_union_le U_j {z_other}
    rw [card_singleton] at h3
    omega
  have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
    have hqZ : (80 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq80
    set v : ℤ := (q : ℤ) - 80
    have hv : 0 ≤ v := by dsimp only [v]; linarith
    have hid : (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 =
        v ^ 3 + 170 * v ^ 2 + 7580 * v + 29770 := by dsimp only [v]; ring
    have hpos : (0 : ℤ) < (q : ℤ) ^ 3 - 70 * ((q : ℤ) + 3) ^ 2 := by rw [hid]; positivity
    exact_mod_cast (show 70 * ((q : ℤ) + 3) ^ 2 < (q : ℤ) ^ 3 by linarith)
  have hlow := subdiag_pLin_collar_floor_70 (q := q) (r := q + 3) (by omega) (by omega) hwedge free reg
    (b - 1) (by omega) (by omega) w hwV
  have hcontr : (b - 2) * (q + 3) + 11 < (q + 3 - 1) * (b - 1) + 1 := by
    rw [hq_eq, show 2 * b + 3 - 1 = 2 * b + 2 by omega]
    zify [show 2 ≤ b by omega, show 1 ≤ b by omega]
    have hb40 : (40 : ℤ) ≤ (b : ℤ) := by dsimp only [b]; omega
    nlinarith
  omega

/-- Corollary of `setBall2_L2_disj_PU_even_excess7`: `w ∉ setBall2 D V L1 (b - 1)` whenever `w ∉ L1`! -/
theorem setBall2_L1_disj_PU_even_excess7 {D : CH.Digraph} {V U_j M_j L1 L2 N1 : Finset ℕ}
    {q z z_other w : ℕ}
    (hq80 : 80 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hUV : U_j ⊆ V) (hUcard : U_j.card ≤ (q / 2 - 2) * (q + 3) + 7)
    (hfanM : IsMinFanDelta D V q 3 M_j L1) (hMcard : M_j.card = q + 1)
    (hN1L1 : N1 ⊆ L1) (hfan1 : IsMinFanDelta D V q 3 N1 L2)
    (hL1_cl : ∀ x ∈ L1, x ∉ N1 → outN D V x ⊆ N1 ∪ L2)
    (hU_out : ∀ x ∈ U_j, outN D V x ⊆ U_j ∪ M_j ∪ {z, z_other})
    (hzo_out : outN D V z_other ⊆ U_j ∪ M_j ∪ {z, z_other} ∪ L1)
    (hzV : z ∈ V) (hzoV : z_other ∈ V) (hw : w ∈ U_j ∪ {z_other}) (hwNotL1 : w ∉ L1)
    (hwalk_zw : ∃ l ≤ q / 2, Walk D V z w l) :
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
          · have hstep : x ∈ setBall2 D V L2 m := by
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              rw [Nat.add_sub_cancel] at hu2
              unfold setBall2
              exact mem_union_right _ (mem_filter.mpr ⟨hxV, u, hu2, hux⟩)
            exact mem_union_right _ hstep
  rcases mem_union.mp (hsub hmem) with hxL1 | hx2
  · exact hwNotL1 hxL1
  · exact setBall2_L2_disj_PU_even_excess7 hq80 heven free reg hUV hUcard hfanM hMcard hN1L1 hfan1
      hL1_cl hU_out hzo_out hzV hzoV hw hwalk_zw (setBall2_mono D V L2 (by omega) hx2)

/-- Case `j = 2` of Double Back-Arc (parity-free `CHdegAt q 2` in 4 lines). -/
private theorem double_backarc_j2_contra_even {D : CH.Digraph} {V L1 M2 L2 T1 N1 : Finset ℕ}
    {q z1 z2 : ℕ}
    (hq4 : 4 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hL1V : L1 ⊆ V) (hL2V : L2 ⊆ V) (hL1le : L1.card ≤ q + 3)
    (hL2_eq : L2 = M2 ∪ {z1, z2}) (hM2card : M2.card = q + 1)
    (hz1_ne : z1 ≠ z2)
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
  have ha_sub : outN D V a ⊆ L1.erase pa ∪ (T1 \ N1) := by
    intro y hy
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
  have ha_all : ∀ x ∈ L1.erase pa, D a x = true := by
    intro x hx
    by_contra hnot
    have hsub' : outN D V a ⊆ (L1.erase pa).erase x ∪ (T1 \ N1) := fun y hy => by
      rcases mem_union.mp (ha_sub hy) with hy1 | hy2
      · exact mem_union_left _ (mem_erase.mpr ⟨fun he => hnot (he ▸ (mem_outN.mp hy).2), hy1⟩)
      · exact mem_union_right _ hy2
    have hc := (reg a haV).ge.trans ((card_le_card hsub').trans (card_union_le _ _))
    rw [card_erase_of_mem hx] at hc; omega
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

private theorem abel_weighted_sum_even (S : ℕ → ℕ) (rpZ : ℤ) (k : ℕ) (hk1 : 1 ≤ k) (hS0 : S 0 = 0) :
    ∑ i ∈ Icc 1 k, ((S i : ℤ) - (S (i - 1) : ℤ)) * (2 * rpZ * ((k : ℤ) - (i : ℤ))) =
      2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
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
/-- **Even-`q` Pillar 2 (Excess-6 Version, `6000 ≤ q`):**
Under bounded excess (`q + 2 ≤ (L i).card` for `2 ≤ i ≤ j` and interval bound
`((Icc a c).biUnion L).card ≤ (q + 3) * (c + 1 - a) + 6` for `1 ≤ a ≤ c ≤ j`),
it is IMPOSSIBLE for both `z1` and `z2` in `L j = M_j ∪ {z1, z2}` to skip `M_j ∪ N1`!
Reuses `q3_pair_sum_cert_even_6000` directly with ZERO new polynomial certificates! -/
theorem double_backarc_impossible_even_excess7 {D : CH.Digraph} {V M_j N1 : Finset ℕ}
    {L : ℕ → Finset ℕ} {q shift j z1 z2 : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hj1 : 1 ≤ j) (hjb : j ≤ q / 2 - 1)
    (sub : ∀ i, 1 ≤ i → i ≤ j + 1 → L i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ j + 1 → 1 ≤ i₂ → i₂ ≤ j + 1 → i₁ ≠ i₂ → Disjoint (L i₁) (L i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ j → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hL_ge : ∀ i, 2 ≤ i → i ≤ j → q + 2 ≤ (L i).card)
    (hinterval : ∀ a c, 1 ≤ a → a ≤ c → c ≤ j → ((Icc a c).biUnion L).card ≤ (q + 3) * (c + 1 - a) + 6)
    (hLj_eq : L j = M_j ∪ {z1, z2}) (hMcard : M_j.card = q + 1)
    (hz1_ne : z1 ≠ z2)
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
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    have hemp : Icc 1 0 = ∅ := by decide
    rw [show 1 - 1 = 0 by omega, hemp, biUnion_empty, empty_union] at hz1_out
    have hc := (reg z1 hz1V).ge.trans ((card_le_card hz1_out).trans (card_union_le _ _))
    have hpair : ({z1, z2} : Finset ℕ).card ≤ 2 := card_le_two
    omega
  by_cases hj_eq2 : j = 2
  · subst hj_eq2
    rw [show 2 - 1 = 1 by omega, Icc_self, singleton_biUnion] at hz1_out hz2_out
    obtain ⟨hp1, hp2⟩ := hpar2 rfl
    exact double_backarc_j2_contra_even (by omega) free reg (sub 1 le_rfl (by omega))
      (sub 2 (by omega) (by omega)) (by omega) hLj_eq hMcard hz1_ne
      hT1card hN1sub hN1ge
      (fun x hx y hy => by
        have h := stepL 1 le_rfl (by omega) x hx hy
        rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h)
      hp1 hp2 hz1_out hz2_out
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
  have hu500 : 500 ≤ u := by dsimp only [u]; omega
  have hd1500 : 1500 ≤ d := by dsimp only [d]; omega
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
    have hxLj : x ∈ L j := by rw [hLj_eq]; exact mem_union_right _ hxZ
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
  have hNcard_lo : q + 2 ≤ N.card := hL_ge (k + 1) (by omega) (by omega)
  have hNcard_hi : N.card ≤ q + 9 := by
    have h1 := hinterval (k + 1) (k + 1) (by omega) le_rfl (by omega)
    rw [Icc_self, singleton_biUnion, show k + 1 + 1 - (k + 1) = 1 by omega, Nat.mul_one] at h1
    exact h1
  set h := max 1 (N.card + d - (q + 3))
  have hh_le_d6 : h ≤ d + 6 := by dsimp only [h]; omega
  have hh_le_N : h ≤ N.card := by dsimp only [h]; omega
  obtain ⟨S, hSN, hScard, hSpt, hStot⟩ :=
    cheap_segment_le_sq (by omega) (free.mono_set hNV)
      (by have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega); omega : N.card ≤ q * q) h hh_le_N
  have hNdiv1 : (N.card - 1) / q ≤ 1 :=
    (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hpeel_le9 : peelCap q N.card - peelCap q (N.card - h) ≤ 9 := by
    have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
  have hNS_le : (N \ S).card ≤ q + 3 - d := by
    have := card_sdiff_add_card_eq_card hSN; dsimp only [h] at hScard; omega
  have hUS_disj : Disjoint U' S := hU'N.mono_right hSN
  have hU'SV : U' ∪ S ⊆ V := union_subset hU'V (hSN.trans hNV)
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
      U'.card + (d + 6) * (d - 1) + 11 := by
    rw [card_union_of_disjoint hUS_disj, hScard, sum_union hUS_disj, sum_union hUZ2]
    have hU0 : ∑ v ∈ U, (d - (outN D (U' ∪ S) v).card) = 0 :=
      sum_eq_zero fun v hv => by have := hU_deg_d v hv; omega
    have hZ2_sum : ∑ v ∈ Z2, (d - (outN D (U' ∪ S) v).card) ≤ 2 := by
      calc ∑ v ∈ Z2, (d - (outN D (U' ∪ S) v).card)
          ≤ ∑ _v ∈ Z2, 1 := sum_le_sum fun v hv => by have := hZ2_deg v hv; omega
        _ = 2 := by rw [sum_const, hZ2card, smul_eq_mul, mul_one]
    have hS_sum : ∑ v ∈ S, (d - (outN D (U' ∪ S) v).card) ≤ h * (d - 2) + 9 := by
      calc ∑ v ∈ S, (d - (outN D (U' ∪ S) v).card)
          ≤ ∑ v ∈ S, ((d - 2) + (outN D (N \ S) v).card) := sum_le_sum fun v hv => by
              have := hS_deg v hv; omega
        _ = h * (d - 2) + ∑ v ∈ S, (outN D (N \ S) v).card := by
              rw [sum_add_distrib, sum_const, hScard, smul_eq_mul]
        _ ≤ h * (d - 2) + 9 := by omega
    have hmul : h + h * (d - 2) = h * (d - 1) := by
      have : 1 + (d - 2) = d - 1 := by omega
      calc h + h * (d - 2) = h * (1 + (d - 2)) := by ring
        _ = h * (d - 1) := by rw [this]
    have hhd : h * (d - 1) ≤ (d + 6) * (d - 1) := Nat.mul_le_mul_right _ hh_le_d6
    omega
  obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
    exists_deficiency_completion_proj (d := d) (free.mono_set hU'SV) hpos_U'S
  have hUc_le : Uc.card ≤ U'.card + (d + 6) * (d - 1) + 11 := by omega
  have hU_le_rk : U.card ≤ (q + 3) * k + 6 := by
    have h1 := hinterval 1 k le_rfl hk1 (by omega)
    rwa [show k + 1 - 1 = k by omega] at h1
  by_cases hk_sm : k ≤ 2 * u
  · obtain ⟨s0, hs0⟩ := card_pos.mp (by dsimp only [h] at hScard; omega : 0 < S.card)
    have hbig := above_diagonal_all (q := q) (r := d) (by omega) F Uc
      ⟨eMap s0, heMem s0 (mem_union_right _ hs0)⟩ hFdeg hFfree
    have h1 : (q + 3) * k ≤ (q + 3) * (2 * u) := Nat.mul_le_mul_left _ hk_sm
    have : U'.card + (d + 6) * (d - 1) + 11 ≤ q * d := by
      zify [show 1 ≤ d by omega]
      have h1z : (U'.card : ℤ) ≤ ((q : ℤ) + 3) * (2 * (u : ℤ)) + 8 := by
        have : U'.card ≤ (q + 3) * (2 * u) + 8 := by omega
        exact_mod_cast this
      have hdZ : (d : ℤ) = 3 * (u : ℤ) := by dsimp only [d]; push_cast; ring
      have hql : 12 * (u : ℤ) ≤ (q : ℤ) := by dsimp only [u]; omega
      have hu500Z : (500 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu500
      nlinarith only [h1z, hdZ, hql, hu500Z]
    omega
  set b := q / 2
  set a := q - b
  have hwedge : 70 * (q + 3) ^ 2 < q ^ 3 := by
    have hqZ : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
    nlinarith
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
  have houtR_ell : ∀ R, 1 ≤ R → R < q → ∀ i ∈ Icc 1 k, ∀ z ∈ L i,
      k - i + 1 ≤ R → pLinC (q + 3) 1 (k - i + 1) - (q + 9) ≤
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
      have hx_in := (walk_in_layers_even (k := k) (fun c hc1 hck => stepL c hc1 (by omega))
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
      dpMonoSubdiag q (q + 3) d R (pLinC (q + 3) 1) (k - i) - ((d + 6) * (d - 1) + 11) ≤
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
        have ⟨hw_in, hwkU⟩ := walk_in_layers_even (k := k) (fun c hc1 hck => stepL c hc1 (by omega))
          m i z w hi1 (by omega) hz_in hwk
        have hwkUS : Walk D (U' ∪ S) z w m :=
          (hwkU (by omega)).mono fun y hy => by
            obtain ⟨c, hc, hyc⟩ := mem_biUnion.mp hy
            exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, hyc⟩))
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_even heMem hFarc_e hwkUS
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
        have hmem := (walk_in_layers_even (k := k) (fun c hc1 hck => stepL c hc1 (by omega))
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
        have hwkUS : Walk D (U' ∪ S) z w m := (walk_into_US_even (k := k) (fun c hc1 hck => stepL c hc1 (by omega))
          hi1 (by omega) hz_in hwUS hwk).mono (fun y hy => by
            rcases mem_union.mp hy with hyU | hyS
            · exact mem_union_left _ (mem_union_left _ hyU)
            · exact mem_union_right _ hyS)
        have hlift : Walk F Uc (eMap z) (eMap w) m := lift_walk_even heMem hFarc_e hwkUS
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
      have hwk := proj_walk_even hpV hFarc (bfs_depth m (eMap w) hwm)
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
  set g_reg : ℕ → ℕ := fun i =>
    max (pLinC (q + 3) 1 (k - i + 1) - (q + 9))
      (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) (k - i) - ((d + 6) * (d - 1) + 11)) +
    max (pLinC (q + 3) 1 (k - i + 1) - (q + 9))
      (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) (k - i) - ((d + 6) * (d - 1) + 11))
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
  have hS_lower : ∀ i, 1 ≤ i → i ≤ k → rZ * (i : ℤ) - (rZ * (k : ℤ) + 6 - (U.card : ℤ)) ≤ (S i : ℤ) := by
    intro i hi1 hik
    have htail : U.card - S i ≤ (q + 3) * (k - i) + 6 := by
      by_cases hik_eq : i = k
      · subst hik_eq; dsimp only [U, S]; simp only [show k ≠ 0 by omega, ↓reduceIte]; omega
      · have hsplit_Icc : Icc 1 k = Icc 1 i ∪ Icc (i + 1) k := by
          ext c; simp only [mem_Icc, mem_union]; omega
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
        have htail_le := hinterval (i + 1) k (by omega) (by omega) (by omega)
        rw [show k + 1 - (i + 1) = k - i by omega] at htail_le
        omega
    have hS_le_U : S i ≤ U.card := by
      dsimp only [U, S]; simp only [show i ≠ 0 by omega, ↓reduceIte]
      exact card_le_card (biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right hik))
    zify [hS_le_U, hik] at htail
    dsimp only [rZ]; push_cast; nlinarith
  have hsum_ell : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (2 * rpZ * ((k - i : ℕ) : ℤ)) =
      2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by
    have hrew : ∀ i ∈ Icc 1 k, ((L i).card : ℤ) * (2 * rpZ * ((k - i : ℕ) : ℤ)) =
        ((S i : ℤ) - (S (i - 1) : ℤ)) * (2 * rpZ * ((k : ℤ) - (i : ℤ))) := by
      intro i hi
      obtain ⟨hi1, hik⟩ := mem_Icc.mp hi
      rw [hS_step i hi1 hik, Nat.cast_sub hik]
    rw [sum_congr rfl hrew]
    exact abel_weighted_sum_even S rpZ k hk1 (by simp [S])
  set Dk : ℤ := rZ * (k : ℤ) + 6 - (U.card : ℤ)
  have hDk_nn : 0 ≤ Dk := by
    have hUZ : (U.card : ℤ) ≤ rZ * (k : ℤ) + 6 := by dsimp only [rZ]; exact_mod_cast hU_le_rk
    dsimp only [Dk]; linarith
  have hDk_le : Dk ≤ (k : ℤ) + 8 := by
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
                exact hL_ge i (by omega) (by omega)
      have hmul : (q + 2) * k = (q + 2) + (k - 1) * (q + 2) := by zify [hk1]; ring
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
  -- Split `∑ |L i| * g_reg i` into `∑ |L i| * (2 * rp * (k - i) - 12)` + `rp * ∑_{t ∈ range (2*u)} g_ex t`:
  set g_ex : ℕ → ℤ := fun t => (g_reg (k - t) : ℤ) - (2 * rpZ * (t : ℤ) - 12)
  have hsplit_ex : rpZ * ∑ t ∈ range (2 * u), g_ex t ≤
      ((U.card : ℤ) + 2) * ((U.card : ℤ) + 1) - 2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) + 12 * (U.card : ℤ) := by
    have hdiff_nn : ∀ i ∈ Icc 1 k, (0 : ℤ) ≤ ((L i).card : ℤ) * ((g_reg i : ℤ) - (2 * rpZ * ((k - i : ℕ) : ℤ) - 12)) := by
      intro i hi
      have h1 : 2 * (pLinC (q + 3) 1 (k - i + 1) - (q + 9)) ≤ g_reg i := by
        have hsum2 := Nat.add_le_add (le_max_left (pLinC (q + 3) 1 (k - i + 1) - (q + 9))
          (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) (k - i) - ((d + 6) * (d - 1) + 11)))
          (le_max_left (pLinC (q + 3) 1 (k - i + 1) - (q + 9))
          (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) (k - i) - ((d + 6) * (d - 1) + 11)))
        dsimp only [g_reg]; omega
      have hp_eq : pLinC (q + 3) 1 (k - i + 1) = (q + 2) * (k - i) + (q + 3) := by
        unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte, show q + 3 - 1 = q + 2 by omega]
        rw [Nat.mul_succ]; omega
      have h2 : 2 * rpZ * ((k - i : ℕ) : ℤ) - 12 ≤ (g_reg i : ℤ) := by
        have h3 : 2 * ((q + 2) * (k - i)) ≤ g_reg i + 12 := by rw [hp_eq] at h1; omega
        have hZ : ((2 * ((q + 2) * (k - i)) : ℕ) : ℤ) ≤ ((g_reg i + 12 : ℕ) : ℤ) := by exact_mod_cast h3
        dsimp only [rpZ]; push_cast at hZ ⊢; linarith
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hsub_top : (range (2 * u)).image (fun t => k - t) ⊆ Icc 1 k := by
      intro i hi; obtain ⟨t, ht, rfl⟩ := mem_image.mp hi; have := mem_range.mp ht
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun t : ℕ => k - t) (range (2 * u) : Set ℕ) := fun t₁ ht₁ t₂ ht₂ he => by
      have := mem_range.mp ht₁; have := mem_range.mp ht₂; dsimp only at he; omega
    have hle1 : ∑ i ∈ (range (2 * u)).image (fun t => k - t),
          ((L i).card : ℤ) * ((g_reg i : ℤ) - (2 * rpZ * ((k - i : ℕ) : ℤ) - 12)) ≤
        ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * ((g_reg i : ℤ) - (2 * rpZ * ((k - i : ℕ) : ℤ) - 12)) :=
      sum_le_sum_of_subset_of_nonneg hsub_top (fun i hi _ => hdiff_nn i hi)
    rw [sum_image hinj] at hle1
    have hle2 : rpZ * ∑ t ∈ range (2 * u), g_ex t ≤
        ∑ t ∈ range (2 * u), ((L (k - t)).card : ℤ) * ((g_reg (k - t) : ℤ) - (2 * rpZ * ((k - (k - t) : ℕ) : ℤ) - 12)) := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have htm := mem_range.mp ht
      have hkt : k - (k - t) = t := by omega
      rw [hkt]
      have hLge : rpZ ≤ ((L (k - t)).card : ℤ) := by
        dsimp only [rpZ]; exact_mod_cast hL_ge (k - t) (by omega) (by omega)
      have hnn : 0 ≤ g_ex t := by
        have h := hdiff_nn (k - t) (mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [hkt] at h
        have hpos : (0 : ℤ) < ((L (k - t)).card : ℤ) := by
          have := hL_ge (k - t) (by omega) (by omega); omega
        exact nonneg_of_mul_nonneg_right h hpos
      exact mul_le_mul_of_nonneg_right hLge hnn
    have hsum_regZ : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (g_reg i : ℤ) ≤
        ((U.card : ℤ) + 2) * ((U.card : ℤ) + 1) := by exact_mod_cast hsum_reg
    have hsum_U : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) = (U.card : ℤ) := by
      have hdisj_Icc : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i₁ hi₁ i₂ hi₂ hne =>
        disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
          (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
      have hU_eq : U.card = ∑ i ∈ Icc 1 k, (L i).card := card_biUnion hdisj_Icc
      exact_mod_cast hU_eq.symm
    have hsub_sum : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) * ((g_reg i : ℤ) - (2 * rpZ * ((k - i : ℕ) : ℤ) - 12)) =
        (∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (g_reg i : ℤ)) -
        (∑ i ∈ Icc 1 k, ((L i).card : ℤ) * (2 * rpZ * ((k - i : ℕ) : ℤ))) +
        12 * (∑ i ∈ Icc 1 k, ((L i).card : ℤ)) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [hsum_ell, hsum_U] at hsub_sum
    linarith
  have hrhs_le : ((U.card : ℤ) + 2) * ((U.card : ℤ) + 1) - 2 * rpZ * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) + 12 * (U.card : ℤ) ≤
      rZ * (k : ℤ) * (rZ + (k : ℤ) + 26) + 128 := by
    have hmul_S := mul_le_mul_of_nonneg_left hsum_S_lb (by positivity : (0 : ℤ) ≤ rpZ)
    have hU_eq : (U.card : ℤ) = rZ * (k : ℤ) + 6 - Dk := by dsimp only [Dk]; ring
    have hrp_eq : rpZ = rZ - 1 := by dsimp only [rpZ, rZ]; omega
    have hDk_prod : Dk * (Dk - 2 * (k : ℤ) - 2 * rZ - 25) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hDk_nn (by dsimp only [rZ]; omega)
    have hid : (rZ * (k : ℤ) + 6 - Dk + 2) * (rZ * (k : ℤ) + 6 - Dk + 1) -
        (rZ - 1) * (rZ * (k : ℤ) * ((k : ℤ) - 1) - 2 * ((k : ℤ) - 1) * Dk) +
        12 * (rZ * (k : ℤ) + 6 - Dk) =
        rZ * (k : ℤ) * (rZ + (k : ℤ) + 26) + 128 + Dk * (Dk - 2 * (k : ℤ) - 2 * rZ - 25) := by ring
    rw [hrp_eq] at hmul_S ⊢
    rw [hU_eq]
    have hmul_eq : (rZ - 1) * (2 * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ)) =
        2 * (rZ - 1) * ∑ i ∈ Icc 1 (k - 1), (S i : ℤ) := by ring
    linarith
  set g_shift : ℕ → ℤ := fun t => g_ex t - 100
  have hg_pt : ∀ t < 2 * u,
      ((dpMonoSubdiag q (q + 3) d (q - b) (pLinC (q + 3) 1) t : ℤ) +
        (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ)) -
        2 * rpZ * (t : ℤ) - 2 - 2 * ((d : ℤ) * ((d : ℤ) + 8) + 66) ≤ g_shift t := by
    intro t ht
    have hkt : k - (k - t) = t := by omega
    have h1 : (dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t - ((d + 6) * (d - 1) + 11)) +
        (dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t - ((d + 6) * (d - 1) + 11)) ≤ g_reg (k - t) := by
      dsimp only [g_reg]; rw [hkt]; exact Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
    have h1Z : ((dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t : ℤ) - (((d + 6) * (d - 1) + 11 : ℕ) : ℤ)) +
        ((dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t : ℤ) - (((d + 6) * (d - 1) + 11 : ℕ) : ℤ)) ≤
        (g_reg (k - t) : ℤ) := by
      have hZ : ((dpMonoSubdiag q (q + 3) d a (pLinC (q + 3) 1) t - ((d + 6) * (d - 1) + 11) : ℕ) : ℤ) +
          ((dpMonoSubdiag q (q + 3) d b (pLinC (q + 3) 1) t - ((d + 6) * (d - 1) + 11) : ℕ) : ℤ) ≤
          (g_reg (k - t) : ℤ) := by exact_mod_cast h1
      omega
    have hbill_le : (((d + 6) * (d - 1) + 11 : ℕ) : ℤ) + 50 ≤ (d : ℤ) * ((d : ℤ) + 8) + 66 := by
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; nlinarith only [hd0]
    dsimp only [g_shift, g_ex, a]; linarith
  have hcert := q3_pair_sum_cert_even_6000 hq6000 heven (g := g_shift) hg_pt
  have hsum_shift : ∑ t ∈ range (2 * u), g_shift t =
      (∑ t ∈ range (2 * u), g_ex t) - 100 * ((2 * u : ℕ) : ℤ) := by
    dsimp only [g_shift]; rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have hrhs_cmp : 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) + 26) + 128) ≤
      rZ * ((q : ℤ) - 4) * (2 * rZ + (q : ℤ) - 4 + 28) + 4 * rZ ^ 2 +
        400 * rpZ * ((2 * u : ℕ) : ℤ) := by
    have hk_le : 2 * (k : ℤ) ≤ (q : ℤ) - 6 := by dsimp only [b] at hkb3; omega
    have hr_eq : rZ = (q : ℤ) + 3 := by dsimp only [rZ]; push_cast; ring
    have hrp_eq : rpZ = (q : ℤ) + 2 := by dsimp only [rpZ]; push_cast; ring
    have hq_ge : (6000 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq6000
    have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    have h2u_ge : (q : ℤ) - 11 ≤ 6 * ((2 * u : ℕ) : ℤ) := by dsimp only [u]; omega
    have hmon : 4 * (rZ * (k : ℤ) * (rZ + (k : ℤ) + 26)) ≤
        rZ * ((q : ℤ) - 6) * (2 * rZ + (q : ℤ) - 6 + 52) := by
      have h1' : 2 * (rZ * (k : ℤ)) ≤ rZ * ((q : ℤ) - 6) := by nlinarith only [hk_le, hr_eq, hq_ge]
      have h2' : 2 * (rZ + (k : ℤ) + 26) ≤ 2 * rZ + (q : ℤ) - 6 + 52 := by linarith only [hk_le]
      have hp := mul_le_mul h1' h2' (by linarith only [hr_eq, hq_ge, hk_nn]) (by nlinarith only [hr_eq, hq_ge])
      linarith only [hp]
    nlinarith only [hmon, hr_eq, hrp_eq, hq_ge, h2u_ge]
  have hcert' : rZ * ((q : ℤ) - 4) * (2 * rZ + (q : ℤ) - 4 + 28) + 4 * rZ ^ 2 +
      400 * rpZ * ((2 * u : ℕ) : ℤ) < 4 * (rpZ * ∑ t ∈ range (2 * u), g_ex t) := by
    dsimp only [rZ, rpZ, u] at hcert hsum_shift ⊢
    rw [hsum_shift] at hcert; linarith
  linarith only [hcert', hsplit_ex, hrhs_le, hrhs_cmp]

/-- Even-`q` radius-`b` run-start weak-fan structural predicate (only requires `b = q / 2`, no `b + 1`!). -/
def IsRunStartWeakEven (D : CH.Digraph) (V : Finset ℕ) (q z : ℕ) : Prop :=
  ∃ (T_seed Q_b : Finset ℕ),
    T_seed ⊆ V ∧ q ≤ T_seed.card ∧ T_seed.card ≤ q + 2 ∧
    Q_b ⊆ puncture D V z (q / 2) ∧
    setBall2 D V T_seed (q / 2 - 2) ⊆ puncture D V z (q / 2) ∧
    Disjoint Q_b (setBall2 D V T_seed (q / 2 - 2)) ∧
    (q + 3) + (q / 2 - 4) + (q + 3 - T_seed.card) ≤ Q_b.card + 1 ∧
    q / 2 ≤ (Q_b ∩ fanN3 D V q).card

set_option maxHeartbeats 800000 in
/-- **Universal Zero-Split `F_weak_even` Membership Certificate (`mem_F_weak_even_of_floor`):**
For ANY `z ∈ V \ F_full` (`6000 ≤ q` even, `b = q / 2`, `r = q + 3`, `M = b * r`) with `c1 ≤ b - 1`
satisfying:
1. `M + (b - 4) - c1 ≤ (puncture D V z b).card`, AND
2. `(q + 1) * c1 - (b + 1) ≤ (puncture D V z b ∩ F_full).card`,
proves **`z ∈ F_weak_even D V q`** unconditionally across ALL possible boundary sizes `|bfs D V z b|`! -/
theorem mem_F_weak_even_of_floor {D : CH.Digraph} {V : Finset ℕ} {q z c1 : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hzV : z ∈ V) (hzNotF : z ∉ F_full D V q) (hc1_le : c1 ≤ q / 2 - 1)
    (hP_lo : q / 2 * (q + 3) + (q / 2 - 4) - c1 ≤ (puncture D V z (q / 2)).card)
    (hF_lo : (q + 1) * c1 - (q / 2 + 1) ≤ (puncture D V z (q / 2) ∩ F_full D V q).card) :
    z ∈ F_weak_even D V q := by
  classical
  set b := q / 2
  set r := q + 3
  have hq_eq : q = 2 * b := by dsimp only [b]; omega
  have hr_eq : r = 2 * b + 3 := by dsimp only [r]; omega
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
  -- Universal radius-`(b - 1)` floor on `bfs D V z` gives `|P(z, b)| ≥ (b - 1) * r - (b - 2) + |bfs z b|`:
  have hP_bfs : (b - 1) * r - (b - 2) + (bfs D V z b).card ≤ (puncture D V z b).card := by
    set Lz := bfs D V z
    have hL1 : (Lz 1).card = q + 3 - 0 := by
      dsimp only [Lz]; rw [bfs_one_eq_outN free (by omega) hzV, reg z hzV, Nat.sub_zero]
    have hcl1 : ∀ x ∈ Lz 1, outN D V x ⊆ Lz 1 ∪ Lz 2 := fun x hx y hy => by
      have h := puncture_step (k := 1) free hzV (by omega) (mem_biUnion.mpr ⟨1, by decide, hx⟩) hy
      unfold puncture at h
      rw [show Icc 1 (1 + 1) = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
    have hL12 := seedLayer_hL12_q3 (by omega) free reg (by omega : 0 ≤ 3)
      (bfs_sub hzV 1) (bfs_sub hzV 2) (bfs_disj 1 2 (by decide)) hcl1 hL1
    have hfl := rootStratQ3_floor_ge_77 (L := Lz) (shift := 0) (by omega) free reg (by omega)
      (fun i _ _ => bfs_sub hzV i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 _ x hx y hy => puncture_step (k := i) free hzV (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy) (by omega) hL12 (b - 1) (by omega) (by omega)
    have hfc_le : layerFanDeltaCount D V q 3 Lz (b - 1) ≤ b - 2 := layerFanDeltaCount_le_pred D V q 3 Lz (b - 1)
    have hsplit : (puncture D V z b).card = ((Icc 1 (b - 1)).biUnion Lz).card + (bfs D V z b).card := by
      have hnext := puncture_next_card D V z (b - 1)
      rw [show b - 1 + 1 = b by omega] at hnext
      exact hnext
    rw [Nat.sub_zero] at hfl
    have hmul_comm : (q + 3) * (b - 1) = (b - 1) * r := by dsimp only [r]; ring
    rw [hmul_comm] at hfl
    dsimp only [Lz] at *
    omega
  unfold F_weak_even
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzV, hzNotF⟩, ?_⟩
  dsimp only
  set bR : ℝ := (b : ℝ)
  set rR : ℝ := (r : ℝ)
  set MR : ℝ := ((b * r : ℕ) : ℝ)
  set eps : ℝ := 1 / (bR + 1)
  set αw : ℝ := 1 - 13 / bR
  set δfull : ℝ := ((bfs D V z b ∩ F_full D V q).card : ℝ) / rR
  set δcore : ℝ := ((bfs D V z b ∩ V1Clean D V q).card : ℝ) / rR
  set δexc : ℝ := δcore - min 1 δcore
  have hbR3000 : (3000 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb3000
  have hbpos : 0 < bR := by linarith
  have hrR_eq : rR = 2 * bR + 3 := by dsimp only [rR, bR]; rw [hr_eq]; push_cast; ring
  have hrpos : 0 < rR := by linarith
  have hMR_eq : MR = bR * rR := by dsimp only [MR, bR, rR]; push_cast; ring
  have hMR_pos : 0 < MR := by rw [hMR_eq]; positivity
  set tN : ℕ := (bfs D V z b).card - r
  set tR : ℝ := (tN : ℝ)
  have htR_nn : 0 ≤ tR := Nat.cast_nonneg _
  have hbfs_le : ((bfs D V z b).card : ℝ) ≤ rR + tR := by
    have : (bfs D V z b).card ≤ r + tN := by dsimp only [tN]; omega
    dsimp only [rR, tR]; exact_mod_cast this
  have hδfull_le : δfull ≤ 1 + tR / rR := by
    dsimp only [δfull]
    have h1 : ((bfs D V z b ∩ F_full D V q).card : ℝ) ≤ ((bfs D V z b).card : ℝ) := by
      exact_mod_cast card_le_card inter_subset_left
    rw [show 1 + tR / rR = (rR + tR) / rR by field_simp [hrpos.ne']]
    exact div_le_div_of_nonneg_right (h1.trans hbfs_le) hrpos.le
  have hδexc_le : δexc ≤ tR / rR := by
    dsimp only [δexc, δcore]
    have h1 : ((bfs D V z b ∩ V1Clean D V q).card : ℝ) ≤ ((bfs D V z b).card : ℝ) := by
      exact_mod_cast card_le_card inter_subset_left
    have hcore_le : ((bfs D V z b ∩ V1Clean D V q).card : ℝ) / rR ≤ 1 + tR / rR := by
      rw [show 1 + tR / rR = (rR + tR) / rR by field_simp [hrpos.ne']]
      exact div_le_div_of_nonneg_right (h1.trans hbfs_le) hrpos.le
    by_cases h1c : ((bfs D V z b ∩ V1Clean D V q).card : ℝ) / rR ≤ 1
    · rw [min_eq_right h1c, sub_self]; exact div_nonneg htR_nn hrpos.le
    · rw [min_eq_left (le_of_not_ge h1c)]; linarith
  set c1R : ℝ := (c1 : ℝ)
  have hc1R_nn : 0 ≤ c1R := Nat.cast_nonneg _
  have hc1R_le : c1R ≤ bR - 1 := by
    have : (c1 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  set x : ℝ := c1R / bR
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 := by dsimp only [x]; rw [div_le_one hbpos]; linarith
  set s : ℝ := max 0 (tR - (2 * bR - 6 - c1R))
  have hs0 : 0 ≤ s := le_max_left _ _
  have ht_le_s : tR ≤ 2 * bR - c1R + s := by
    have : tR - (2 * bR - 6 - c1R) ≤ s := le_max_right _ _
    linarith
  have hP_ge_s : MR + bR - 4 - c1R + s ≤ ((puncture D V z b).card : ℝ) := by
    have hP1 : MR + bR - 4 - c1R ≤ ((puncture D V z b).card : ℝ) := by
      have hcast : ((b * r + (b - 4) - c1 : ℕ) : ℝ) ≤ ((puncture D V z b).card : ℝ) := by
        exact_mod_cast hP_lo
      have hle_sub : c1 ≤ b * r + (b - 4) := by
        have : b ≤ b * r := Nat.le_mul_of_pos_right b (by omega); omega
      rw [Nat.cast_sub hle_sub, Nat.cast_add, Nat.cast_sub (by omega : 4 ≤ b)] at hcast
      dsimp only [MR, bR, c1R]; push_cast at hcast ⊢; linarith
    have hP2 : MR - bR + 2 + tR ≤ ((puncture D V z b).card : ℝ) := by
      by_cases hbt : r ≤ (bfs D V z b).card
      · have hnat : b * r - (b - 2) + tN ≤ (puncture D V z b).card := by
          have hmul : (b - 1) * r + r = b * r := by
            rw [← Nat.succ_mul, show (b - 1).succ = b by omega]
          have h1 : (b - 1) * r - (b - 2) + (r + tN) ≤ (puncture D V z b).card := by
            rwa [show r + tN = (bfs D V z b).card by dsimp only [tN]; omega]
          have h2 : b - 2 ≤ (b - 1) * r := by
            have : b - 1 ≤ (b - 1) * r := Nat.le_mul_of_pos_right _ (by omega); omega
          omega
        have hcast : ((b * r - (b - 2) + tN : ℕ) : ℝ) ≤ ((puncture D V z b).card : ℝ) := by
          exact_mod_cast hnat
        have hsub1 : b - 2 ≤ b * r := by
          have : b ≤ b * r := Nat.le_mul_of_pos_right b (by omega); omega
        rw [Nat.cast_add, Nat.cast_sub hsub1, Nat.cast_sub (by omega : 2 ≤ b)] at hcast
        dsimp only [MR, bR, tR]; push_cast at hcast ⊢; linarith
      · have ht0 : tR = 0 := by dsimp only [tR, tN]; rw [Nat.sub_eq_zero_of_le (by omega)]; simp
        linarith
    dsimp only [s]
    rcases max_choice 0 (tR - (2 * bR - 6 - c1R)) with h0 | h1
    · rw [h0]; linarith
    · rw [h1]; linarith
  have hP_ge0 : MR + bR - 4 - c1R ≤ ((puncture D V z b).card : ℝ) := by linarith
  have hF_ge : (2 * bR + 1) * c1R - (bR + 1) ≤ ((puncture D V z b ∩ F_full D V q).card : ℝ) := by
    by_cases hcz : c1 = 0
    · subst hcz; dsimp only [c1R]; simp; linarith [Nat.cast_nonneg (α := ℝ) (puncture D V z b ∩ F_full D V q).card]
    · have hsub : b + 1 ≤ (q + 1) * c1 := by
        have : q + 1 ≤ (q + 1) * c1 := Nat.le_mul_of_pos_right _ (by omega); omega
      have hcast : (((q + 1) * c1 - (b + 1) : ℕ) : ℝ) ≤ ((puncture D V z b ∩ F_full D V q).card : ℝ) := by
        exact_mod_cast hF_lo
      have hq1 : ((q + 1 : ℕ) : ℝ) = 2 * bR + 1 := by dsimp only [bR]; rw [hq_eq]; push_cast; ring
      rw [Nat.cast_sub hsub, Nat.cast_mul, hq1] at hcast
      dsimp only [bR, c1R]; push_cast at hcast ⊢; linarith
  set ΔZ : ℝ := bR + c1R - 5 - x
  have hΔZ0 : 0 ≤ ΔZ := by dsimp only [ΔZ]; linarith
  have hΔZ_ub : ΔZ ≤ (1 + x) * bR := by
    dsimp only [ΔZ, x]
    have : (1 + c1R / bR) * bR = bR + c1R := by field_simp [hbpos.ne']
    linarith
  have hZ_ge : MR + ΔZ ≤ ((puncture D V z b).card : ℝ) + eps * ((puncture D V z b ∩ F_full D V q).card : ℝ) := by
    have hmul : eps * ((2 * bR + 1) * c1R - (bR + 1)) ≤ eps * ((puncture D V z b ∩ F_full D V q).card : ℝ) :=
      mul_le_mul_of_nonneg_left hF_ge (by dsimp only [eps]; positivity)
    have heps_id : eps * ((2 * bR + 1) * c1R - (bR + 1)) = 2 * c1R - 1 - c1R / (bR + 1) := by
      dsimp only [eps]; field_simp [show bR + 1 ≠ 0 by linarith]; ring
    have hc1_div : c1R / (bR + 1) ≤ x := by
      dsimp only [x]; exact div_le_div_of_nonneg_left hc1R_nn hbpos (by linarith)
    dsimp only [ΔZ]; linarith
  have hlog_Z : ΔZ - (1 + x) ^ 2 / 4 ≤
      MR * Real.log ((((puncture D V z b).card : ℝ) + eps * ((puncture D V z b ∩ F_full D V q).card : ℝ)) / MR) := by
    have h1 : Real.log (1 + ΔZ / MR) ≤
        Real.log ((((puncture D V z b).card : ℝ) + eps * ((puncture D V z b ∩ F_full D V q).card : ℝ)) / MR) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show 1 + ΔZ / MR = (MR + ΔZ) / MR by field_simp [hMR_pos.ne']]
      exact div_le_div_of_nonneg_right hZ_ge hMR_pos.le
    have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / MR)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMR_pos.le
    have hid : MR * (ΔZ / MR - (ΔZ / MR) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * MR) := by
      field_simp [hMR_pos.ne']
    have hquad : ΔZ ^ 2 / (2 * MR) ≤ (1 + x) ^ 2 / 4 := by
      have hsq : ΔZ ^ 2 ≤ ((1 + x) * bR) ^ 2 := by nlinarith only [hΔZ0, hΔZ_ub]
      have h4b : 4 * bR ^ 2 ≤ 2 * MR := by rw [hMR_eq, hrR_eq]; nlinarith only [hbR3000]
      calc ΔZ ^ 2 / (2 * MR) ≤ ((1 + x) * bR) ^ 2 / (2 * MR) := div_le_div_of_nonneg_right hsq (by linarith only [hMR_pos])
        _ ≤ ((1 + x) * bR) ^ 2 / (4 * bR ^ 2) := div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (pow_pos hbpos 2)) h4b
        _ = (1 + x) ^ 2 / 4 := by field_simp [hbpos.ne']
    linarith only [h3, hid, hquad]
  -- Upper bound `MR * Real.log (1 + αw * eps) ≤ 2 * bR - 26 + 30 / bR`:
  have hlog_aw : MR * Real.log (1 + αw * eps) ≤ 2 * bR - 26 + 30 / bR := by
    have hy0 : 0 ≤ αw * eps := by
      dsimp only [αw, eps]
      have : 0 ≤ 1 - 13 / bR := by rw [sub_nonneg, div_le_one hbpos]; linarith
      positivity
    have h1 := mul_le_mul_of_nonneg_left (log_one_add_le_quad_even hy0) hMR_pos.le
    have h2 : MR * (αw * eps - (αw * eps) ^ 2 / (2 * (1 + αw * eps))) ≤ 2 * bR - 26 + 30 / bR := by
      rw [hMR_eq, hrR_eq]; dsimp only [αw, eps]
      have hd1 : (0 : ℝ) < bR + 1 := by linarith
      set D2 : ℝ := bR ^ 2 + 2 * bR - 13
      have hd2 : (0 : ℝ) < D2 := by dsimp only [D2]; nlinarith only [hbR3000]
      have hden_eq : 1 + (1 - 13 / bR) * (1 / (bR + 1)) = D2 / (bR * (bR + 1)) := by
        dsimp only [D2]; field_simp [hbpos.ne', hd1.ne']; ring
      rw [hden_eq]
      have hq_ne : D2 / (bR * (bR + 1)) ≠ 0 :=
        div_ne_zero hd2.ne' (mul_ne_zero hbpos.ne' hd1.ne')
      have hdiff : (2 * bR - 26 + 30 / bR) -
          bR * (2 * bR + 3) * ((1 - 13 / bR) * (1 / (bR + 1)) -
            ((1 - 13 / bR) * (1 / (bR + 1))) ^ 2 / (2 * (D2 / (bR * (bR + 1))))) =
          (33 * (bR - 100) ^ 3 + 10418 * (bR - 100) ^ 2 + 1093109 * (bR - 100) + 38130120) /
            (2 * bR * (bR + 1) * D2) := by
        field_simp [hbpos.ne', hd1.ne', hd2.ne', hq_ne]; dsimp only [D2]; ring
      have hv0 : 0 ≤ bR - 100 := by linarith
      have hnn : 0 ≤ (33 * (bR - 100) ^ 3 + 10418 * (bR - 100) ^ 2 + 1093109 * (bR - 100) + 38130120) /
          (2 * bR * (bR + 1) * D2) := by positivity
      linarith
    exact h1.trans h2
  have ht_div : (5 / 2 : ℝ) * (tR / rR) ≤ 5 / 2 - (5 / 4) * x + (5 / (4 * bR)) * s := by
    have h1 : tR / rR ≤ (2 * bR - c1R + s) / (2 * bR) := by
      have hle1 : tR / rR ≤ (2 * bR - c1R + s) / rR := div_le_div_of_nonneg_right ht_le_s hrpos.le
      have hle2 : (2 * bR - c1R + s) / rR ≤ (2 * bR - c1R + s) / (2 * bR) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by rw [hrR_eq]; linarith)
      exact hle1.trans hle2
    have hid : (5 / 2 : ℝ) * ((2 * bR - c1R + s) / (2 * bR)) = 5 / 2 - (5 / 4) * x + (5 / (4 * bR)) * s := by
      dsimp only [x]; field_simp [hbpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5 / 2)]
  have h30b : 30 / bR ≤ 1 / 100 := by rw [div_le_div_iff₀ hbpos (by norm_num)]; linarith
  have h5s : (5 / (4 * bR)) * s ≤ s := by
    have hle : 5 / (4 * bR) ≤ 1 := by rw [div_le_one (by linarith only [hbpos])]; linarith only [hbR3000]
    nlinarith only [hle, hs0]
  have hpoly_x : (0 : ℝ) ≤ 5 / 4 - x / 4 - x ^ 2 / 4 - 30 / bR := by nlinarith only [hx0, hx1, h30b]
  dsimp only [ΔZ] at hlog_Z
  linarith

/-- Every `V₁`-core vertex of ANY `IsWideFan11` (`6000 ≤ q` even) lies in `F_full D V q ∪ F_weak_even D V q`! -/
theorem wideFan11_V1_mem_F_full_or_F_weak_even {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {q z : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hwide : IsWideFan11 D V q N₀ T₀) (hzN : z ∈ N₀) (hzd1 : (outN D N₀ z).card = 1) :
    z ∈ F_full D V q ∪ F_weak_even D V q := by
  classical
  by_cases hf : z ∈ F_full D V q
  · exact mem_union_left _ hf
  · refine mem_union_right _ ?_
    set b := q / 2
    have hzV : z ∈ V := hwide.1 hzN
    have hTsub : T₀ ⊆ outN D V z := wideFan11_V1_complete_T hwide reg hzN hzd1
    set L := setLayer2 D V T₀
    have hL1 : (L 1).card = q + 3 - 1 := by simp only [L, setLayer2]; have := hwide.2.2.2.2.2.1; omega
    have hcl1 : ∀ x ∈ L 1, outN D V x ⊆ L 1 ∪ L 2 := fun x hx y hy => by
      have h := setLayer2_step D V T₀ 1 le_rfl x hx hy
      rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
    have hL12 := seedLayer_hL12_q3 (by omega) free reg (by omega : 1 ≤ 3)
      (by simp only [setLayer2]; exact hwide.2.1)
      (by simp only [setLayer2]; exact sdiff_subset.trans (setBall2_sub hwide.2.1 1))
      (setLayer2_disj D V T₀ 1 2 le_rfl (by decide) (by decide)) hcl1 hL1
    have hfl := rootStratQ3_floor_ge_77 (L := L) (shift := 1) (by omega) free reg (by omega)
      (fun i hi1 _ => by
        have h1 : L i ⊆ (Icc 1 i).biUnion L := subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D V T₀ i hi1] at h1
        exact h1.trans (setBall2_sub hwide.2.1 (i - 1)))
      (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T₀ i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer2_step D V T₀ i hi1) (by omega) hL12 b (by dsimp only [b]; omega) (by omega)
    set c1 := layerFanDeltaCount D V q 3 L b
    have hc1_le : c1 ≤ b - 1 := layerFanDeltaCount_le_pred D V q 3 L b
    have hball_disj : Disjoint (setBall2 D V T₀ (b - 1)) N₀ :=
      wideFan11_ball_disj (by omega) free reg hwide Subset.rfl (by dsimp only [b]; omega) (by omega)
    have hball_punc : setBall2 D V T₀ (b - 1) ⊆ puncture D V z b := fun x hx => by
      obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hwide.2.1 (b - 1) x hx
      have hzt : D z t = true := (mem_outN.mp (hTsub ht)).2
      have hxne : x ≠ z := fun he => disjoint_left.mp hball_disj hx (he ▸ hzN)
      have hxV : x ∈ V := setBall2_sub hwide.2.1 (b - 1) hx
      have hball : x ∈ ball D V z b := mem_ball.mpr ⟨hxV, l + 1, by omega, .step (hwide.2.1 ht) hzt wk⟩
      rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
      exact hball.resolve_left hxne
    have hP_lo : b * (q + 3) + (b - 4) - c1 ≤ (puncture D V z b).card := by
      have hint := wideFan11_internal_puncture_ge (s := b) (by omega) free hwide hzN (by dsimp only [b]; omega) (by omega)
      have hsub1 : puncture D N₀ z b ⊆ puncture D V z b :=
        (minFan2_internal_puncture_sub hwide.1 hzN).trans inter_subset_left
      have hdisj : Disjoint (puncture D N₀ z b) (setBall2 D V T₀ (b - 1)) :=
        hball_disj.symm.mono (fun x hx => puncture_sub hzN hx) Subset.rfl
      have hc := card_le_card (union_subset hsub1 hball_punc)
      rw [card_union_of_disjoint hdisj, ← biUnion_setLayer2 D V T₀ b (by dsimp only [b]; omega)] at hc
      have hmul : b * (q + 3) = (q + 3) * b := Nat.mul_comm _ _
      have hsub_le : 1 + c1 ≤ (q + 3) * b := by
        have : 2 * b ≤ (q + 3) * b := Nat.mul_le_mul_right b (by omega); omega
      dsimp only [L] at hfl; omega
    have hF_lo : (q + 1) * c1 - (b + 1) ≤ (puncture D V z b ∩ F_full D V q).card := by
      let F_idx := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))
      have hFc : F_idx.card = c1 := rfl
      have hdj : Set.PairwiseDisjoint (F_idx : Set ℕ) (fun i => L i ∩ F_full D V q) := fun i hi j hj hne =>
        (setLayer2_disj D V T₀ i j (mem_Icc.mp (mem_filter.mp hi).1).1
          (mem_Icc.mp (mem_filter.mp hj).1).1 hne).mono inter_subset_left inter_subset_left
      have hsub : F_idx.biUnion (fun i => L i ∩ F_full D V q) ⊆ puncture D V z b ∩ F_full D V q := fun x hx => by
        obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
        have hxB : x ∈ setBall2 D V T₀ (b - 1) := by
          rw [← biUnion_setLayer2 D V T₀ b (by dsimp only [b]; omega)]
          exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hiF).1).1,
            by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega⟩, (mem_inter.mp hxi).1⟩
        exact mem_inter.mpr ⟨hball_punc hxB, (mem_inter.mp hxi).2⟩
      have hcard_ge : (q + 1) * c1 ≤ (F_idx.biUnion (fun i => L i ∩ F_full D V q)).card := by
        rw [card_biUnion hdj, ← hFc]
        calc (q + 1) * F_idx.card = ∑ _i ∈ F_idx, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ i ∈ F_idx, (L i ∩ F_full D V q).card := sum_le_sum fun i hi => by
              obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
              exact hN'fan.2.2.2.1.trans (card_le_card fun x hx =>
                mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩)
      exact (Nat.sub_le _ _).trans (hcard_ge.trans (card_le_card hsub))
    exact mem_F_weak_even_of_floor hq6000 heven free reg hzV hf hc1_le hP_lo hF_lo

/-- Every `IsRunStartWeakEven` vertex (`6000 ≤ q` even) lies in `F_full D V q ∪ F_weak_even D V q`! -/
theorem runStartWeakEven_mem_F_full_or_F_weak_even {D : CH.Digraph} {V : Finset ℕ} {q z : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (hzV : z ∈ V) (hrs : IsRunStartWeakEven D V q z) :
    z ∈ F_full D V q ∪ F_weak_even D V q := by
  classical
  by_cases hf : z ∈ F_full D V q
  · exact mem_union_left _ hf
  · refine mem_union_right _ ?_
    obtain ⟨T_seed, Q_b, hTV, hTlo, hThi, hQp, hBp, hQd, hQc, hQf⟩ := hrs
    set b := q / 2
    set sh' := q + 3 - T_seed.card
    have hsh'3 : sh' ≤ 3 := by dsimp only [sh']; omega
    set L' := setLayer2 D V T_seed
    have hL'1 : (L' 1).card = q + 3 - sh' := by simp only [L', setLayer2, sh']; omega
    have hcl1 : ∀ x ∈ L' 1, outN D V x ⊆ L' 1 ∪ L' 2 := fun x hx y hy => by
      have h := setLayer2_step D V T_seed 1 le_rfl x hx hy
      rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
    have hL'12 := seedLayer_hL12_q3 (by omega) free reg hsh'3
      (by simp only [setLayer2]; exact hTV)
      (by simp only [setLayer2]; exact sdiff_subset.trans (setBall2_sub hTV 1))
      (setLayer2_disj D V T_seed 1 2 le_rfl (by decide) (by decide)) hcl1 hL'1
    have hfl := rootStratQ3_floor_ge_77 (L := L') (shift := sh') (by omega) free reg hsh'3
      (fun i hi1 _ => by
        have h1 : L' i ⊆ (Icc 1 i).biUnion L' := subset_biUnion_of_mem L' (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D V T_seed i hi1] at h1
        exact h1.trans (setBall2_sub hTV (i - 1)))
      (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T_seed i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer2_step D V T_seed i hi1) (by omega) hL'12 (b - 1) (by dsimp only [b]; omega) (by omega)
    set c1' := layerFanDeltaCount D V q 3 L' (b - 1)
    set c1 := 1 + c1'
    have hc1'_le : c1' ≤ b - 2 := layerFanDeltaCount_le_pred D V q 3 L' (b - 1)
    have hc1_le : c1 ≤ b - 1 := by dsimp only [c1]; omega
    have hP_lo : b * (q + 3) + (b - 4) - c1 ≤ (puncture D V z b).card := by
      have hc := card_le_card (union_subset hQp hBp)
      have hsub : b - 2 = b - 1 - 1 := by omega
      rw [card_union_of_disjoint hQd, hsub, ← biUnion_setLayer2 D V T_seed (b - 1) (by dsimp only [b]; omega)] at hc
      have hmul : b * (q + 3) = (q + 3) * (b - 1) + (q + 3) := by
        rw [Nat.mul_comm, ← Nat.mul_add_one, show b - 1 + 1 = b by dsimp only [b]; omega]
      have hsub_le : sh' + c1' ≤ (q + 3) * (b - 1) :=
        (by dsimp only [b] at hc1'_le ⊢; omega : sh' + c1' ≤ 2 * (b - 1)).trans (Nat.mul_le_mul_right _ (by omega))
      dsimp only [L', c1, sh', b] at hfl hQc hc hmul hsub_le ⊢; omega
    have hF_lo : (q + 1) * c1 - (b + 1) ≤ (puncture D V z b ∩ F_full D V q).card := by
      let F_idx := (Icc 1 (b - 2)).filter (fun i => HasMinFanDelta D V q 3 (L' i) (L' (i + 1)))
      have hFc : F_idx.card = c1' := rfl
      have hdj : Set.PairwiseDisjoint (F_idx : Set ℕ) (fun i => L' i ∩ F_full D V q) := fun i hi j hj hne =>
        (setLayer2_disj D V T_seed i j (mem_Icc.mp (mem_filter.mp hi).1).1
          (mem_Icc.mp (mem_filter.mp hj).1).1 hne).mono inter_subset_left inter_subset_left
      have hsub1 : Q_b ∩ fanN3 D V q ⊆ puncture D V z b ∩ F_full D V q := fun x hx =>
        mem_inter.mpr ⟨hQp (mem_inter.mp hx).1, fanN3_subset_F_full D V q (mem_inter.mp hx).2⟩
      have hsub2 : F_idx.biUnion (fun i => L' i ∩ F_full D V q) ⊆ setBall2 D V T_seed (b - 2) ∩ F_full D V q :=
        fun x hx => by
          obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
          have hxB : x ∈ setBall2 D V T_seed (b - 2) := by
            have heq : b - 2 = (b - 1) - 1 := by omega
            rw [heq, ← biUnion_setLayer2 D V T_seed (b - 1) (by dsimp only [b]; omega)]
            exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hiF).1).1,
              by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega⟩, (mem_inter.mp hxi).1⟩
          exact mem_inter.mpr ⟨hxB, (mem_inter.mp hxi).2⟩
      have hsub2_p : F_idx.biUnion (fun i => L' i ∩ F_full D V q) ⊆ puncture D V z b ∩ F_full D V q :=
        hsub2.trans (inter_subset_inter hBp Subset.rfl)
      have hdj12 : Disjoint (Q_b ∩ fanN3 D V q) (F_idx.biUnion (fun i => L' i ∩ F_full D V q)) :=
        (hQd.mono inter_subset_left inter_subset_left).mono_right hsub2
      have hc := card_le_card (union_subset hsub1 hsub2_p)
      rw [card_union_of_disjoint hdj12] at hc
      have hcard_ge : (q + 1) * c1' ≤ (F_idx.biUnion (fun i => L' i ∩ F_full D V q)).card := by
        rw [card_biUnion hdj, ← hFc]
        calc (q + 1) * F_idx.card = ∑ _i ∈ F_idx, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ i ∈ F_idx, (L' i ∩ F_full D V q).card := sum_le_sum fun i hi => by
              obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
              exact hN'fan.2.2.2.1.trans (card_le_card fun x hx =>
                mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩)
      have hmul_c : (q + 1) * c1 = (q + 1) + (q + 1) * c1' := by dsimp only [c1]; ring
      dsimp only [b] at hQf hc hcard_ge ⊢; omega
    exact mem_F_weak_even_of_floor hq6000 heven free reg hzV hf hc1_le hP_lo hF_lo

set_option maxHeartbeats 800000 in
/-- **Even-`q` Pillar 3 (Excess-6 Version, `6000 ≤ q`):**
At EVERY run-start drop-base `L j = M_j ⊔ {z1, z2}` (`1 ≤ j ≤ q / 2 - 1`) inside a bounded-excess
even-`q` layer system, at least ONE vertex `z ∈ {z1, z2}` lies in `F_full D V q ∪ F_weak_even D V q`! -/
theorem runStart_exists_mem_F_union_even_excess7 {D : CH.Digraph} {V M_j N1 : Finset ℕ}
    {L : ℕ → Finset ℕ} {q shift j z1 z2 : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (hj1 : 1 ≤ j) (hjb : j ≤ q / 2 - 1)
    (sub : ∀ i, 1 ≤ i → i ≤ j + 2 → L i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ j + 2 → 1 ≤ i₂ → i₂ ≤ j + 2 → i₁ ≠ i₂ → Disjoint (L i₁) (L i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ j + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hL_ge : ∀ i, 2 ≤ i → i ≤ j → q + 2 ≤ (L i).card)
    (hinterval : ∀ a c, 1 ≤ a → a ≤ c → c ≤ j → ((Icc a c).biUnion L).card ≤ (q + 3) * (c + 1 - a) + 6)
    (hLj_eq : L j = M_j ∪ {z1, z2})
    (hfanM : IsMinFanDelta D V q 3 M_j (L (j + 1))) (hMcard : M_j.card = q + 1)
    (hz1_ne : z1 ≠ z2) (hz1M : z1 ∉ M_j) (hz2M : z2 ∉ M_j)
    (hN1sub : N1 ⊆ L (j + 1)) (hfan1 : IsMinFanDelta D V q 3 N1 (L (j + 2)))
    (hL1_cl : ∀ x ∈ L (j + 1), x ∉ N1 → outN D V x ⊆ N1 ∪ L (j + 2))
    (hpar2 : j = 2 → (∃ p1 ∈ L 1, D p1 z1 = true) ∧ (∃ p2 ∈ L 1, D p2 z2 = true)) :
    ∃ z ∈ ({z1, z2} : Finset ℕ), z ∈ F_full D V q ∪ F_weak_even D V q := by
  classical
  set b := q / 2
  have hb_eq : 2 * b = q := by dsimp only [b]; omega
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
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
  have hUcard_le : U_j.card ≤ (b - 2) * (q + 3) + 7 := by
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      have : U_j = ∅ := by dsimp only [U_j]; simp
      rw [this, card_empty]; exact Nat.zero_le _
    · have h1 := hinterval 1 (j - 1) le_rfl (by omega) (by omega)
      rw [show j - 1 + 1 - 1 = j - 1 by omega] at h1
      have h2 : (q + 3) * (j - 1) ≤ (b - 2) * (q + 3) := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by dsimp only [b]; omega)
      dsimp only [U_j]; omega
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
    exact double_backarc_impossible_even_excess7 hq6000 heven free reg hshift hj1 hjb
      (fun i hi1 hij => sub i hi1 (by omega))
      (fun i₁ i₂ hi1 hi2 hj1' hj2' hne => disj i₁ i₂ hi1 (by omega) hj1' (by omega) hne)
      (fun i hi1 hij => stepL i hi1 (by omega))
      hL1_eq hL_ge hinterval hLj_eq hMcard hz1_ne hL1card hN1sub hN1card_ge hpar2
      (hcl_of z1 (by rw [hLj_eq]; exact mem_union_right _ (mem_insert_self _ _)) h1e)
      (hcl_of z2 (by rw [hLj_eq]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))) h2e)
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
  set a := (outN D U_j z).card
  set k := (outN D M_j z).card
  set t := (outN D L1 z).card
  set e := if D z z_other = true then 1 else 0
  have haekt : a + e + k + t = q + 3 := by
    set Eset : Finset ℕ := if D z z_other = true then {z_other} else ∅
    have hEcard : Eset.card = e := by dsimp only [Eset, e]; split_ifs <;> simp
    have hpart : outN D V z = outN D U_j z ∪ Eset ∪ outN D M_j z ∪ outN D L1 z := by
      ext y; simp only [mem_union, mem_outN]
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
  have he1_Uj : D z z_other = true →
      q + 2 ≤ (outN D U_j z_other).card ∧ outN D U_j z_other ⊆ puncture D V z b := by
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
    refine ⟨by omega, fun x hx => ?_⟩
    obtain ⟨hxU, hzox⟩ := mem_outN.mp hx
    have hxne : x ≠ z := fun he => disjoint_left.mp hdisj_ULj (he ▸ hxU) hzLj
    have hball : x ∈ ball D V z b :=
      mem_ball.mpr ⟨hUV hxU, 2, by omega, .step hzoV hzz (.step (hUV hxU) hzox (.refl x))⟩
    rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
    exact hball.resolve_left hxne
  have hPU_props : ∀ (ha1 : 1 ≤ a),
      setBall2 D U_j (outN D U_j z) (b - 1) ⊆ U_j ∧
      setBall2 D U_j (outN D U_j z) (b - 1) ⊆ puncture D V z b ∧
      min (q + 1) (a + b - 1) ≤ (setBall2 D U_j (outN D U_j z) (b - 1)).card ∧
      (∀ w ∈ setBall2 D U_j (outN D U_j z) (b - 1), ∃ l ≤ b, Walk D V z w l) := by
    intro ha1
    have hT0_sub : outN D U_j z ⊆ U_j := outN_subset
    have hwalk : ∀ m w, w ∈ setBall2 D U_j (outN D U_j z) m → ∃ l ≤ m + 1, 1 ≤ l ∧ Walk D V z w l := by
      intro m w hw
      obtain ⟨t0, ht0, l, hl, wk⟩ := setBall2_walk hT0_sub m w hw
      obtain ⟨ht0U, hzt0⟩ := mem_outN.mp ht0
      exact ⟨l + 1, by omega, by omega, .step (hUV ht0U) hzt0 (wk.mono hUV)⟩
    have hdeg1 : ∀ r < b - 1, ∀ x ∈ setBall2 D U_j (outN D U_j z) r, 1 ≤ (outN D U_j x).card := by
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
    have hgrow := setBall2_sinkFree_card_ge (free.mono_set hUV) hT0_sub (card_pos.mp ha1) (b - 1) hdeg1
    refine ⟨setBall2_sub hT0_sub (b - 1), fun w hw => ?_, ?_, fun w hw => ?_⟩
    · obtain ⟨l, hl, _, wk⟩ := hwalk (b - 1) w hw
      have hwU : w ∈ U_j := setBall2_sub hT0_sub (b - 1) hw
      have hwne : w ≠ z := fun he => disjoint_left.mp hdisj_ULj (he ▸ hwU) hzLj
      have hball : w ∈ ball D V z b := mem_ball.mpr ⟨hUV hwU, l, by omega, wk⟩
      rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
      exact hball.resolve_left hwne
    · have : a + 1 * (b - 1) = a + b - 1 := by omega
      rwa [this] at hgrow
    · obtain ⟨l, hl, _, wk⟩ := hwalk (b - 1) w hw
      exact ⟨l, by omega, wk⟩
  have hPM_props : ∀ (hk1 : 1 ≤ k),
      setBall2 D M_j (outN D M_j z) (b - 1) ⊆ M_j ∧
      setBall2 D M_j (outN D M_j z) (b - 1) ⊆ puncture D V z b ∧
      min (q + 1) (k + b - 1) ≤ (setBall2 D M_j (outN D M_j z) (b - 1)).card := by
    intro hk1
    have hT0_sub : outN D M_j z ⊆ M_j := outN_subset
    have hgrow := setBall2_sinkFree_card_ge (free.mono_set hfanM.1) hT0_sub (card_pos.mp hk1) (b - 1)
      (fun r _ x hx => minFan3_sinkFree (by omega) hfanM x (setBall2_sub hT0_sub r hx))
    refine ⟨setBall2_sub hT0_sub (b - 1), fun w hw => ?_, by
      have : k + 1 * (b - 1) = k + b - 1 := by omega
      rwa [this] at hgrow⟩
    obtain ⟨t0, ht0, l, hl, wk⟩ := setBall2_walk hT0_sub (b - 1) w hw
    obtain ⟨ht0M, hzt0⟩ := mem_outN.mp ht0
    have hwM : w ∈ M_j := setBall2_sub hT0_sub (b - 1) hw
    have hwne : w ≠ z := fun he => hzNotM (he ▸ hwM)
    have hball : w ∈ ball D V z b :=
      mem_ball.mpr ⟨hfanM.1 hwM, l + 1, by omega, .step (hfanM.1 ht0M) hzt0 (wk.mono hfanM.1)⟩
    rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
    exact hball.resolve_left hwne
  have hPN1_props : ∀ (hN1ne : (outN D N1 z).Nonempty),
      setBall2 D N1 (outN D N1 z) (b - 1) ⊆ N1 ∧
      setBall2 D N1 (outN D N1 z) (b - 1) ⊆ puncture D V z b ∧
      min (q + 1) ((outN D N1 z).card + b - 1) ≤ (setBall2 D N1 (outN D N1 z) (b - 1)).card := by
    intro hN1ne
    have hT0_sub : outN D N1 z ⊆ N1 := outN_subset
    have hgrow := setBall2_sinkFree_card_ge (free.mono_set hfan1.1) hT0_sub hN1ne (b - 1)
      (fun r _ x hx => minFan3_sinkFree (by omega) hfan1 x (setBall2_sub hT0_sub r hx))
    have hc1 : 1 ≤ (outN D N1 z).card := card_pos.mpr hN1ne
    refine ⟨setBall2_sub hT0_sub (b - 1), fun w hw => ?_, by
      have : (outN D N1 z).card + 1 * (b - 1) = (outN D N1 z).card + b - 1 := by omega
      rwa [this] at hgrow⟩
    obtain ⟨t0, ht0, l, hl, wk⟩ := setBall2_walk hT0_sub (b - 1) w hw
    obtain ⟨ht0N, hzt0⟩ := mem_outN.mp ht0
    have hwN : w ∈ N1 := setBall2_sub hT0_sub (b - 1) hw
    have hwne : w ≠ z := fun he => hzNotL1 (hN1sub (he ▸ hwN))
    have hball : w ∈ ball D V z b :=
      mem_ball.mpr ⟨hfan1.1 hwN, l + 1, by omega, .step (hfan1.1 ht0N) hzt0 (wk.mono hfan1.1)⟩
    rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
    exact hball.resolve_left hwne
  by_cases hk1 : 1 ≤ k
  · by_cases hhitN1 : (outN D N1 z).Nonempty
    · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hzV, M_j, L1, N1, L2, hfanM, hMcard,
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
            exact setBall2_L2_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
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
    · -- Case 4.3 (`1 ≤ k`, `outN D N1 z = ∅`, `T_seed = L1`):
      refine runStartWeakEven_mem_F_full_or_F_weak_even hq6000 heven free reg hzV ?_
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
      have hB1_sub_punc : setBall2 D V L1 (b - 2) ⊆ puncture D V z b := fun x hx => by
        obtain ⟨t1, ht1, l, hl, wk⟩ := setBall2_walk hfanM.2.1 (b - 2) x hx
        have hm0t1 : D m0 t1 = true := (mem_outN.mp (hm0_L1 ht1)).2
        have hxne : x ≠ z := fun he => by
          subst he
          exact free m0 (l + 1 + 1) (by omega) (by omega)
            (.step (hfanM.2.1 ht1) hm0t1 (wk.snoc (hfanM.1 hm0M) hzm0))
        have hxV : x ∈ V := setBall2_sub hfanM.2.1 (b - 2) hx
        have hball : x ∈ ball D V z b :=
          mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfanM.1 hm0M) hzm0 (.step (hfanM.2.1 ht1) hm0t1 wk)⟩
        rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
        exact hball.resolve_left hxne
      have hM_disj_B1 : Disjoint M_j (setBall2 D V L1 (b - 2)) := by
        have h := (minFan3_ball_disj (s := b - 1) (by omega) free reg hfanM Subset.rfl (by omega) (by omega)).symm
        rwa [show b - 1 - 1 = b - 2 by omega] at h
      obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM_props hk1
      set PM := setBall2 D M_j (outN D M_j z) (b - 1)
      have hPM_fan : b ≤ (PM ∩ fanN3 D V q).card := by
        have hsub : PM ⊆ PM ∩ fanN3 D V q := fun x hx =>
          mem_inter.mpr ⟨hx, mem_fanN3 hfanM (hPM_M hx)⟩
        have hc := card_le_card hsub; omega
      have hQ_ex : ∃ Q ⊆ puncture D V z b, Disjoint Q (setBall2 D V L1 (b - 2)) ∧
          (q + 3) + (b - 4) ≤ Q.card ∧ b ≤ (Q ∩ fanN3 D V q).card := by
        by_cases hzz : D z z_other = true
        · obtain ⟨hUzo_c, hUzo_p⟩ := he1_Uj hzz
          set Q := outN D U_j z_other ∪ {z_other} ∪ PM
          have hzo_p : z_other ∈ puncture D V z b := by
            have hball : z_other ∈ ball D V z b :=
              mem_ball.mpr ⟨hzoV, 1, by omega, .step hzoV hzz (.refl z_other)⟩
            rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
            exact hball.resolve_left hz_ne.symm
          have hQ_disj : Disjoint Q (setBall2 D V L1 (b - 2)) := by
            refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, hM_disj_B1.mono_left hPM_M⟩
            · refine disjoint_left.mpr fun w hw hwB => ?_
              obtain ⟨hwU, hzow⟩ := mem_outN.mp hw
              exact setBall2_L1_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
                hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ hwU) (disjoint_left.mp hdisj_UL1 hwU)
                ⟨2, by omega, .step hzoV hzz (.step (hUV hwU) hzow (.refl w))⟩
                (setBall2_mono D V L1 (by omega) hwB)
            · refine disjoint_singleton_left.mpr fun hwB => ?_
              exact setBall2_L1_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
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
          exact ⟨Q, union_subset (union_subset hUzo_p (singleton_subset_iff.mpr hzo_p)) hPM_p,
            hQ_disj, by omega, hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))⟩
        · have he0 : e = 0 := by dsimp only [e]; rw [ite_eq_right hzz]
          have hk_le : k ≤ q + 1 := (card_le_card outN_subset).trans hMcard.le
          have ha1 : 1 ≤ a := by omega
          obtain ⟨hPU_U, hPU_p, hPU_c, hPU_wk⟩ := hPU_props ha1
          set PU := setBall2 D U_j (outN D U_j z) (b - 1)
          have hPU_disj_M : Disjoint PU M_j :=
            (hdisj_ULj.mono_right (by rw [hLj_eq]; exact subset_union_left)).mono_left hPU_U
          have hPU_disj_B1 : Disjoint PU (setBall2 D V L1 (b - 2)) :=
            disjoint_left.mpr fun w hw hwB =>
              setBall2_L1_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
                hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ (hPU_U hw))
                (disjoint_left.mp hdisj_UL1 (hPU_U hw))
                (hPU_wk w hw) (setBall2_mono D V L1 (by omega) hwB)
          by_cases hcol : a = 1 ∧ k = q + 1
          · obtain ⟨ha_eq1, hk_eq⟩ := hcol
            by_cases hex_zo : ∃ x ∈ setBall2 D U_j (outN D U_j z) (b - 2), D x z_other = true
            · obtain ⟨x, hxB, hxzo⟩ := hex_zo
              have hwk_x : ∃ l ≤ b - 1, Walk D V z x l := by
                obtain ⟨t0, ht0, l0, hl0, wk0⟩ := setBall2_walk outN_subset (b - 2) x hxB
                obtain ⟨ht0U, hzt0⟩ := mem_outN.mp ht0
                exact ⟨l0 + 1, by omega, .step (hUV ht0U) hzt0 (wk0.mono hUV)⟩
              obtain ⟨l, hl, wk⟩ := hwk_x
              have hzo_p : z_other ∈ puncture D V z b := by
                have hball : z_other ∈ ball D V z b :=
                  mem_ball.mpr ⟨hzoV, l + 1, by omega, wk.snoc hzoV hxzo⟩
                rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
                exact hball.resolve_left hz_ne.symm
              set Q := PU ∪ {z_other} ∪ PM
              have hQ_disj : Disjoint Q (setBall2 D V L1 (b - 2)) :=
                disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hPU_disj_B1,
                  disjoint_singleton_left.mpr fun hwB =>
                    setBall2_L1_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
                      hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_right _ (mem_singleton_self _)) hzoNotL1
                      ⟨l + 1, by omega, wk.snoc hzoV hxzo⟩ (setBall2_mono D V L1 (by omega) hwB)⟩,
                  hM_disj_B1.mono_left hPM_M⟩
              have hd1 : Disjoint PU {z_other} :=
                disjoint_singleton_right.mpr fun h => disjoint_left.mp hdisj_ULj (hPU_U h) hzoLj
              have hd2 : Disjoint (PU ∪ {z_other}) PM :=
                disjoint_union_left.mpr ⟨hPU_disj_M.mono_right hPM_M,
                  disjoint_singleton_left.mpr fun h => hzoNotM (hPM_M h)⟩
              have hQ_card : Q.card = PU.card + 1 + PM.card := by
                dsimp only [Q]; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]
              exact ⟨Q, union_subset (union_subset hPU_p (singleton_subset_iff.mpr hzo_p)) hPM_p,
                hQ_disj, by omega, hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))⟩
            · have hdeg2 : ∀ r < b - 1, ∀ x ∈ setBall2 D U_j (outN D U_j z) r, 2 ≤ (outN D U_j x).card := by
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
                    · rw [hy_eq] at hxy; exact (hx_no_zo hxy).elim
                have hc := (reg x (hUV hxU)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
                omega
              have hPU2 := setBall2_sinkFree_card_ge (free.mono_set hUV) outN_subset (card_pos.mp ha1) (b - 1) hdeg2
              rw [show (outN D U_j z).card = a from rfl] at hPU2
              set Q := PU ∪ PM
              have hQ_card : Q.card = PU.card + PM.card := card_union_of_disjoint (hPU_disj_M.mono_right hPM_M)
              exact ⟨Q, union_subset hPU_p hPM_p,
                disjoint_union_left.mpr ⟨hPU_disj_B1, hM_disj_B1.mono_left hPM_M⟩,
                by omega, hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))⟩
          · set Q := PU ∪ PM
            have hQ_card : Q.card = PU.card + PM.card := card_union_of_disjoint (hPU_disj_M.mono_right hPM_M)
            exact ⟨Q, union_subset hPU_p hPM_p,
              disjoint_union_left.mpr ⟨hPU_disj_B1, hM_disj_B1.mono_left hPM_M⟩,
              by omega, hPM_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))⟩
      obtain ⟨Q_b, hQb_p, hQb_d, hQb_c, hQb_f⟩ := hQ_ex
      exact ⟨L1, Q_b, hfanM.2.1, by omega, by omega, hQb_p, hB1_sub_punc, hQb_d,
        by rw [hL1card]; dsimp only [b] at hQb_c ⊢; omega, hQb_f⟩
  · -- Case 4.4 (`k = 0`, `(outN D N1 z).Nonempty`):
    refine runStartWeakEven_mem_F_full_or_F_weak_even hq6000 heven free reg hzV ?_
    have hk0 : k = 0 := by omega
    have hhitN1 : (outN D N1 z).Nonempty := by
      obtain ⟨y, hy⟩ := hzhit
      obtain ⟨hyMN, hzy⟩ := mem_outN.mp hy
      rcases mem_union.mp hyMN with hyM | hyN1
      · have : 0 < k := card_pos.mpr ⟨y, mem_outN.mpr ⟨hyM, hzy⟩⟩; omega
      · exact ⟨y, mem_outN.mpr ⟨hyN1, hzy⟩⟩
    have hpick_x0 : ∃ x₀ ∈ outN D N1 z,
        ((outN D N1 x₀).card = 1 ∧ outN D L2 x₀ = L2) ∨ (t ≤ 3 ∧ q ≤ (outN D L2 x₀).card) := by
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
    have hB_sub_punc : setBall2 D V T_seed (b - 2) ⊆ puncture D V z b := fun x hx => by
      obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hTseed_V (b - 2) x hx
      obtain ⟨ht2L2, hx0t2⟩ := mem_outN.mp ht2
      have hxne : x ≠ z := fun he => by
        subst he
        exact free x₀ (l + 1 + 1) (by omega) (by omega)
          (.step (hfan1.2.1 ht2L2) hx0t2 (wk.snoc (hfan1.1 hx0N1) hzx0))
      have hxV : x ∈ V := setBall2_sub hTseed_V (b - 2) hx
      have hball : x ∈ ball D V z b :=
        mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfan1.1 hx0N1) hzx0 (.step (hfan1.2.1 ht2L2) hx0t2 wk)⟩
      rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
      exact hball.resolve_left hxne
    have hN1_disj_B : Disjoint N1 (setBall2 D V T_seed (b - 2)) := by
      have h := (minFan3_ball_disj (s := b - 1) (by omega) free reg hfan1 hTseed_sub (by omega) (by omega)).symm
      rwa [show b - 1 - 1 = b - 2 by omega] at h
    obtain ⟨hPN_N, hPN_p, hPN_c⟩ := hPN1_props hhitN1
    set PN := setBall2 D N1 (outN D N1 z) (b - 1)
    have hPN_fan : b ≤ (PN ∩ fanN3 D V q).card := by
      have hsub : PN ⊆ PN ∩ fanN3 D V q := fun x hx => mem_inter.mpr ⟨hx, mem_fanN3 hfan1 (hPN_N hx)⟩
      have hc := card_le_card hsub
      have hN1_pos : 1 ≤ (outN D N1 z).card := card_pos.mpr hhitN1
      omega
    have hQ_ex : ∃ Q ⊆ puncture D V z b, Disjoint Q (setBall2 D V T_seed (b - 2)) ∧
        (q + 3) + (b - 4) + (q + 3 - T_seed.card) ≤ Q.card + 1 ∧ b ≤ (Q ∩ fanN3 D V q).card := by
      by_cases hzz : D z z_other = true
      · obtain ⟨hUzo_c, hUzo_p⟩ := he1_Uj hzz
        set Q := outN D U_j z_other ∪ {z_other} ∪ PN
        have hzo_p : z_other ∈ puncture D V z b := by
          have hball : z_other ∈ ball D V z b :=
            mem_ball.mpr ⟨hzoV, 1, by omega, .step hzoV hzz (.refl z_other)⟩
          rw [ball_eq_insert_puncture hzV b, mem_insert] at hball
          exact hball.resolve_left hz_ne.symm
        have hQ_disj : Disjoint Q (setBall2 D V T_seed (b - 2)) := by
          refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_, ?_⟩, hN1_disj_B.mono_left hPN_N⟩
          · refine disjoint_left.mpr fun w hw hwB => ?_
            obtain ⟨hwU, hzow⟩ := mem_outN.mp hw
            exact setBall2_L2_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
              hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ hwU)
              ⟨2, by omega, .step hzoV hzz (.step (hUV hwU) hzow (.refl w))⟩
              (setBall2_mono D V L2 (by omega) (hB_sub_L2 (b - 2) hwB))
          · refine disjoint_singleton_left.mpr fun hwB => ?_
            exact setBall2_L2_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
              hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_right _ (mem_singleton_self _))
              ⟨1, by omega, .step hzoV hzz (.refl z_other)⟩
              (setBall2_mono D V L2 (by omega) (hB_sub_L2 (b - 2) hwB))
        have hd1 : Disjoint (outN D U_j z_other) {z_other} :=
          disjoint_singleton_right.mpr fun h => disjoint_left.mp hdisj_ULj (mem_outN.mp h).1 hzoLj
        have hd2 : Disjoint (outN D U_j z_other ∪ {z_other}) PN :=
          disjoint_union_left.mpr ⟨(hdisj_UL1.mono_right hN1sub).mono outN_subset hPN_N,
            disjoint_singleton_left.mpr fun h => hzoNotL1 (hN1sub (hPN_N h))⟩
        have hQ_card : Q.card = (outN D U_j z_other).card + 1 + PN.card := by
          dsimp only [Q]; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton]
        have hN1_pos : 1 ≤ (outN D N1 z).card := card_pos.mpr hhitN1
        exact ⟨Q, union_subset (union_subset hUzo_p (singleton_subset_iff.mpr hzo_p)) hPN_p,
          hQ_disj, by omega, hPN_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))⟩
      · have he0 : e = 0 := by dsimp only [e]; rw [ite_eq_right hzz]
        have ht_le : t ≤ q + 2 := (card_le_card outN_subset).trans hL1card.le
        have ha1 : 1 ≤ a := by omega
        obtain ⟨hPU_U, hPU_p, hPU_c, hPU_wk⟩ := hPU_props ha1
        set PU := setBall2 D U_j (outN D U_j z) (b - 1)
        have hPU_disj_N1 : Disjoint PU N1 := (hdisj_UL1.mono_right hN1sub).mono_left hPU_U
        have hPU_disj_B : Disjoint PU (setBall2 D V T_seed (b - 2)) :=
          disjoint_left.mpr fun w hw hwB =>
            setBall2_L2_disj_PU_even_excess7 (by omega) heven free reg hUV hUcard_le hfanM hMcard hN1sub hfan1
              hL1_cl hU_out' hzo_out' hzV hzoV (mem_union_left _ (hPU_U hw))
              (hPU_wk w hw) (setBall2_mono D V L2 (by omega) (hB_sub_L2 (b - 2) hwB))
        set Q := PU ∪ PN
        have hQ_card : Q.card = PU.card + PN.card := card_union_of_disjoint (hPU_disj_N1.mono_right hPN_N)
        have hN1_ge_t1 : t - 1 ≤ (outN D N1 z).card := by
          have hsub : outN D L1 z ⊆ outN D N1 z ∪ (L1 \ N1) := fun y hy => by
            by_cases hyN : y ∈ N1
            · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_outN.mp hy).1, hyN⟩)
          have := (card_le_card hsub).trans (card_union_le _ _); omega
        have hN1_pos : 1 ≤ (outN D N1 z).card := card_pos.mpr hhitN1
        have hQ_ge : (q + 3) + (b - 4) + (q + 3 - T_seed.card) ≤ Q.card + 1 := by
          rcases hx0_spec with ⟨_, heq⟩ | ⟨ht3, _⟩
          · rw [show T_seed = L2 from heq, hL2card]; omega
          · omega
        exact ⟨Q, union_subset hPU_p hPN_p,
          disjoint_union_left.mpr ⟨hPU_disj_B, hN1_disj_B.mono_left hPN_N⟩,
          hQ_ge, hPN_fan.trans (card_le_card (inter_subset_inter subset_union_right Subset.rfl))⟩
    obtain ⟨Q_b, hQb_p, hQb_d, hQb_c, hQb_f⟩ := hQ_ex
    exact ⟨T_seed, Q_b, hTseed_V, hTseed_bounds.1, hTseed_bounds.2, hQb_p, hB_sub_punc, hQb_d, hQb_c, hQb_f⟩


/-! ### 3. Master Even-`q` Layer-System Fan Profile & Universal `F_full` Floor -/

set_option maxHeartbeats 800000 in
private theorem rootStratQ3_floor_even_b {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift : ℕ} (hq77 : 77 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 3)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 → 1 ≤ j → j ≤ q / 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 - 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : (L 1).card = q + 3 - shift)
    (hL12 : 2 * (q + 3) - shift - layerFanDeltaCount D V q 3 L 2 ≤ ((Icc 1 2).biUnion L).card) :
    ∀ s, 1 ≤ s → s ≤ q / 2 →
      (q + 3) * s - shift - layerFanDeltaCount D V q 3 L s ≤ ((Icc 1 s).biUnion L).card := by
  classical
  set b := q / 2
  let L_ext : ℕ → Finset ℕ := fun i => if i ≤ b then L i else V \ (Icc 1 b).biUnion L
  have hL_ext_eq : ∀ i, i ≤ b → L_ext i = L i := fun i hi => by dsimp only [L_ext]; rw [ite_eq_left hi]
  have hU_ext_eq : ∀ s, s ≤ b → (Icc 1 s).biUnion L_ext = (Icc 1 s).biUnion L := fun s hs =>
    biUnion_congr rfl fun i hi => hL_ext_eq i ((mem_Icc.mp hi).2.trans hs)
  have hfc_ext_eq : ∀ s, s ≤ b → layerFanDeltaCount D V q 3 L_ext s = layerFanDeltaCount D V q 3 L s := fun s hs => by
    unfold layerFanDeltaCount
    congr 1; apply filter_congr; intro i hi
    have hi2 := (mem_Icc.mp hi).2
    rw [hL_ext_eq i (by omega), hL_ext_eq (i + 1) (by omega)]
  have hsub_ext : ∀ i, 1 ≤ i → i ≤ b + 1 → L_ext i ⊆ V := fun i hi1 hib => by
    dsimp only [L_ext]; split_ifs with h
    · exact sub i hi1 h
    · exact sdiff_subset
  have hdisj_ext : ∀ i j, 1 ≤ i → i ≤ b + 1 → 1 ≤ j → j ≤ b + 1 → i ≠ j → Disjoint (L_ext i) (L_ext j) := by
    intro i j hi1 hib hj1 hjb hne
    dsimp only [L_ext]; split_ifs with hi hj1' hj2'
    · exact disj i j hi1 hi hj1 hj1' hne
    · exact disjoint_sdiff_self_right.mono_left (subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, hi⟩))
    · exact disjoint_sdiff_self_left.mono_right (subset_biUnion_of_mem L (mem_Icc.mpr ⟨hj1, hj2'⟩))
    · omega
  have hstep_ext : ∀ i, 1 ≤ i → i ≤ b → ∀ v ∈ L_ext i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L_ext := by
    intro i hi1 hib v hv
    rw [hL_ext_eq i hib] at hv
    by_cases hlt : i ≤ b - 1
    · rw [hU_ext_eq (i + 1) (by omega)]
      exact stepL i hi1 hlt v hv
    · have hieq : i = b := by omega
      subst hieq
      intro y hy
      have hyV : y ∈ V := (mem_outN.mp hy).1
      by_cases hyU : y ∈ (Icc 1 b).biUnion L
      · obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hyU
        exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩,
          by rwa [hL_ext_eq j (mem_Icc.mp hj).2]⟩
      · exact mem_biUnion.mpr ⟨b + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩,
          by dsimp only [L_ext]; rw [ite_eq_right (by omega : ¬ (b + 1 ≤ b))]; exact mem_sdiff.mpr ⟨hyV, hyU⟩⟩
  have hL1_ext : (L_ext 1).card = q + 3 - shift := by rw [hL_ext_eq 1 (by omega)]; exact hL1
  have hL12_ext : 2 * (q + 3) - shift - layerFanDeltaCount D V q 3 L_ext 2 ≤ ((Icc 1 2).biUnion L_ext).card := by
    rw [hU_ext_eq 2 (by omega), hfc_ext_eq 2 (by omega)]; exact hL12
  have hfl := rootStratQ3_floor_ge_77 (L := L_ext) (shift := shift) hq77 free reg hshift
    hsub_ext hdisj_ext hstep_ext (by omega) hL12_ext
  intro s hs1 hsb
  have hs := hfl s hs1 (by omega)
  rwa [hU_ext_eq s hsb, hfc_ext_eq s hsb] at hs

set_option maxHeartbeats 800000 in
open Classical in
/-- **Master Even-`q` Layer-System Fan-Count Profile (`layer_system_fan_profile_even_6000`):**
For ANY even-`q` (`6000 ≤ q`, `b = q / 2`) `Δ = 3` layer system `L 1 .. L b` with `shift ≤ 1`,
top excess `E_top ≤ 3`, and `Wide.card ≤ 1` (`Wide := {i ∈ Icc 1 (b - 1) | HasWideFan11 (L i) (L (i + 1))}`),
proves exact run-stratified lower bounds on `S_lim := (Icc 1 (b - 1)).biUnion L` against `F_full`
and `F_full ∪ F_weak_even`, with at most `2 * (E_top + 2 * Wide.card) ≤ 10` affected indices
(`0` affected indices when `E_top = 0 ∧ Wide.card = 0`!) plus `+(q - 10)` from `V₁(N')` when `Wide.Nonempty`! -/
theorem layer_system_fan_profile_even_6000 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 → 1 ≤ j → j ≤ q / 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 - 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_eq : (L 1).card = q + 3 - shift)
    (hpar2 : ∀ z ∈ L 2, ∃ p ∈ L 1, D p z = true)
    (hE_le : ((Icc 1 (q / 2)).biUnion L).card -
      ((q + 3) * (q / 2) - shift - layerFanDeltaCount D V q 3 L (q / 2)) ≤ 3)
    (hW_le : ((Icc 1 (q / 2 - 1)).filter (fun i => HasWideFan11 D V q (L i) (L (i + 1)))).card ≤ 1) :
    let b := q / 2
    let S_lim := (Icc 1 (b - 1)).biUnion L
    let c1 := layerFanDeltaCount D V q 3 L b
    let F := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))
    let Wide := (Icc 1 (b - 1)).filter (fun i => HasWideFan11 D V q (L i) (L (i + 1)))
    let Starts := F.filter (fun i => i = 1 ∨ i - 1 ∉ F)
    let m := Starts.card
    let errB := 2 * ((((Icc 1 b).biUnion L).card - ((q + 3) * b - shift - c1)) + 2 * Wide.card)
    let N_nd := (((Icc 1 (b - 1)) \ F).biUnion L ∩ F_full D V q).card
    F.card = c1 ∧
    (c1 = 0 → m = 0) ∧
    (1 ≤ c1 → 1 ≤ m ∧ m ≤ c1 ∧ m + c1 ≤ b) ∧
    (q + 2) * c1 - m - min m (c1 - m) - errB + N_nd ≤ (S_lim ∩ F_full D V q).card ∧
    (q + 2) * c1 - m - errB + (if Wide.Nonempty then q - 10 else N_nd) ≤
      (S_lim ∩ (F_full D V q ∪ F_weak_even D V q)).card := by
  classical
  intro b S_lim c1 F Wide Starts m errB N_nd
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
  have hcl1 : ∀ z ∈ L 1, outN D V z ⊆ L 1 ∪ L 2 := fun z hz y hy => by
    have h := stepL 1 le_rfl (by omega) z hz hy
    rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
  have hL12 := seedLayer_hL12_q3 (by omega) free reg (by omega : shift ≤ 3)
    (sub 1 le_rfl (by omega)) (sub 2 (by omega) (by omega))
    (disj 1 2 le_rfl (by omega) (by omega) (by omega) (by decide)) hcl1 hL1_eq
  have hfloor := rootStratQ3_floor_even_b (L := L) (shift := shift) (by omega) free reg (by omega)
    sub disj stepL hL1_eq hL12
  obtain ⟨_, hL_ge, hinterval, hbad_card⟩ :=
    bounded_excess_layer_structure_even (L := L) (q := q) (shift := shift) (b_lim := b)
      hq6000 heven free reg (by omega) (by omega) le_rfl sub disj stepL hL1_eq
      hfloor hE_le (by dsimp only [b]; exact hW_le.trans (by omega))
  have hF_sub_Icc : F ⊆ Icc 1 (b - 1) := filter_subset _ _
  have hF_card : F.card = c1 := rfl
  obtain ⟨hE_eq_S, h0_m, hpos_m, hLS_le⟩ := run_counting_Icc (n := b - 1) hF_sub_Icc
  let Ends := F.filter (fun i => i = b - 1 ∨ i + 1 ∉ F)
  let LongStarts := Starts.filter (fun i => i < b - 1 ∧ i + 1 ∈ F)
  have hpos_m' : 1 ≤ c1 → 1 ≤ m ∧ m ≤ c1 ∧ m + c1 ≤ b := by
    intro hc1; obtain ⟨h1, h2, h3⟩ := hpos_m (by rwa [hF_card])
    rw [hF_card] at h2 h3; dsimp only [m, Starts] at *; exact ⟨h1, h2, by omega⟩
  have h0_m' : c1 = 0 → m = 0 := fun hc0 => h0_m (by rw [hF_card]; exact hc0)
  let BadIdx := (Icc 2 b).filter (fun i =>
    (L i).card ≠ if HasMinFanDelta D V q 3 (L (i - 1)) (L i) then q + 2 else q + 3)
  let Bad2 := BadIdx ∪ BadIdx.image (fun j => j + 1)
  have hBad2_card : Bad2.card ≤ errB := by
    have h1 := card_union_le BadIdx (BadIdx.image (fun j => j + 1))
    have h2 : (BadIdx.image (fun j => j + 1)).card ≤ BadIdx.card := card_image_le
    dsimp only [errB, Bad2, BadIdx, Wide, c1] at h1 h2 hbad_card ⊢; omega
  have hL_exact_of_not_bad : ∀ i, 2 ≤ i → i ≤ b → i ∉ BadIdx →
      (L i).card = if HasMinFanDelta D V q 3 (L (i - 1)) (L i) then q + 2 else q + 3 := by
    intro i hi2 hib hnot
    by_contra hne
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi2, hib⟩, hne⟩)
  -- Closure of every drop-base `i + 1` (`i ∈ F`, `i ≤ b - 2`, `i ∉ BadIdx`):
  have hdrop_cl : ∀ j, 2 ≤ j → j ≤ b - 1 → j - 1 ∈ F → j - 1 ∉ BadIdx →
      ∀ N1 ⊆ L j, IsMinFanDelta D V q 3 N1 (L (j + 1)) →
      ∀ x ∈ L j, x ∉ N1 → outN D V x ⊆ N1 ∪ L (j + 1) := by
    intro j hj2 hjb hprevF hprevNotBad N1 hN1sub hN1fan x hxLj hxNotN1
    have hLj_card : (L j).card = q + 2 := by
      obtain ⟨Np, _, hNpfan⟩ := (mem_filter.mp hprevF).2
      have := hNpfan.2.2.2.2.2.1; rw [show j - 1 + 1 = j by omega] at this; omega
    have hN1_eq1 : N1.card = q + 1 := by
      have h1 : N1.card < (L j).card := by
        have := card_sdiff_add_card_eq_card hN1sub
        have : 0 < (L j \ N1).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxLj, hxNotN1⟩⟩
        omega
      have := hN1fan.2.2.2.1; omega
    have hprev_le : (L (j - 1)).card ≤ q + 3 := by
      by_cases hj_eq2 : j = 2
      · rw [hj_eq2]; simp only [Nat.reduceSub]; omega
      · have h := hL_exact_of_not_bad (j - 1) (by omega) (by omega) hprevNotBad
        split_ifs at h <;> omega
    have hUprev_le : ((Icc 1 (j - 2)).biUnion L).card ≤ (b - 2) * (q + 3) + 7 := by
      by_cases hj_eq2 : j = 2
      · rw [hj_eq2]; simp
      · have h1 := hinterval 1 (j - 2) le_rfl (by omega) (by omega)
        rw [show j - 2 + 1 - 1 = j - 2 by omega] at h1
        have h2 : (q + 3) * (j - 2) ≤ (b - 2) * (q + 3) := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        omega
    have hdisj_back := even_interior_no_backarc_excess7 (L := L) (M_j := N1) (q := q) (j := j) (z0 := x)
      (by omega) heven free reg hj2 (by omega)
      (fun a ha1 haj => sub a ha1 (by omega))
      (fun a ha1 haj => stepL a ha1 (by omega))
      hUprev_le hprev_le
      (by have := (mem_filter.mp hprevF).2; rwa [show j - 1 + 1 = j by omega] at this)
      hLj_card hN1sub hN1_eq1 (mem_sdiff.mpr ⟨hxLj, hxNotN1⟩)
    have hLj_eq : L j = insert x N1 := by
      have hsub : insert x N1 ⊆ L j := insert_subset hxLj hN1sub
      have hc : (insert x N1).card = q + 2 := by rw [card_insert_of_notMem hxNotN1, hN1_eq1]
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    intro y hy
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL j (by omega) (by omega) x hxLj hy)
    obtain ⟨ha1, haj1⟩ := mem_Icc.mp ha
    by_cases ha_lt : a ≤ j - 1
    · exact (disjoint_left.mp hdisj_back hy (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_lt⟩, hya⟩)).elim
    · by_cases ha_j : a = j
      · have hyLj : y ∈ L j := ha_j ▸ hya
        rw [hLj_eq, mem_insert] at hyLj
        rcases hyLj with rfl | hyN1
        · exact (loopfree free (by omega) (sub j (by omega) (by omega) hxLj) (mem_outN.mp hy).2).elim
        · exact mem_union_left _ hyN1
      · exact mem_union_right _ (show y ∈ L (j + 1) from (show a = j + 1 by omega) ▸ hya)
  -- Per-layer lower bounds:
  have hlayer_base : ∀ i ∈ F, q + 1 ≤ (L i ∩ F_full D V q).card := fun i hi => by
    obtain ⟨N_i, hNiL, hNifan⟩ := (mem_filter.mp hi).2
    exact hNifan.2.2.2.1.trans (card_le_card fun x hx =>
      mem_inter.mpr ⟨hNiL hx, fanN3_subset_F_full D V q (mem_fanN3 hNifan hx)⟩)
  have hlayer_interior : ∀ i ∈ F, i ∉ Starts → i ∉ Ends → i ∉ Bad2 →
      q + 2 ≤ (L i ∩ F_full D V q).card := by
    intro i hiF hiNotS hiNotE hiNotB2
    have hiI := mem_Icc.mp (mem_filter.mp hiF).1
    have hiNotB : i ∉ BadIdx := fun h => hiNotB2 (mem_union_left _ h)
    have hprevNotB : i - 1 ∉ BadIdx := fun h => hiNotB2 (mem_union_right _ (mem_image.mpr ⟨i - 1, h, by
      have hine1 : i ≠ 1 := fun h1 => hiNotS (mem_filter.mpr ⟨hiF, Or.inl h1⟩); omega⟩))
    have hine1 : i ≠ 1 := fun h1 => hiNotS (mem_filter.mpr ⟨hiF, Or.inl h1⟩)
    have hprevF : i - 1 ∈ F := by by_contra h; exact hiNotS (mem_filter.mpr ⟨hiF, Or.inr h⟩)
    have hinextF : i + 1 ∈ F := by by_contra h; exact hiNotE (mem_filter.mpr ⟨hiF, Or.inr h⟩)
    have hilt : i < b - 1 := by by_contra h; exact hiNotE (mem_filter.mpr ⟨hiF, Or.inl (by omega)⟩)
    obtain ⟨N_i, hNiL, hNifan⟩ := (mem_filter.mp hiF).2
    by_cases hNi_ge2 : q + 2 ≤ N_i.card
    · exact hNi_ge2.trans (card_le_card fun x hx =>
        mem_inter.mpr ⟨hNiL hx, fanN3_subset_F_full D V q (mem_fanN3 hNifan hx)⟩)
    · have hNi_eq1 : N_i.card = q + 1 := by have := hNifan.2.2.2.1; omega
      have hLi_card : (L i).card = q + 2 := by
        obtain ⟨Np, _, hNpfan⟩ := (mem_filter.mp hprevF).2
        have := hNpfan.2.2.2.2.2.1; rw [show i - 1 + 1 = i by omega] at this; omega
      have hsdiff_pos : 0 < (L i \ N_i).card := by have := card_sdiff_add_card_eq_card hNiL; omega
      obtain ⟨z0, hz0⟩ := card_pos.mp hsdiff_pos
      obtain ⟨hz0L, hz0NotN⟩ := mem_sdiff.mp hz0
      obtain ⟨N1, hN1L, hN1fan⟩ := (mem_filter.mp hinextF).2
      have hz0_out : outN D V z0 ⊆ N_i ∪ L (i + 1) :=
        hdrop_cl i (by omega) (by omega) hprevF hprevNotB N_i hNiL hNifan z0 hz0L hz0NotN
      have hL1_cl : ∀ x ∈ L (i + 1), x ∉ N1 → outN D V x ⊆ N1 ∪ L (i + 2) :=
        hdrop_cl (i + 1) (by omega) (by omega) (by simpa using hiF) (by simpa using hiNotB) N1 hN1L hN1fan
      have hz0_Ff : z0 ∈ F_full D V q := cor22_mem_F_full (by omega) free reg hNifan hNi_eq1
        hN1L hN1fan
        ((disj i (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega)).mono_left hNiL)
        (disj (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega))
        hL1_cl (sub i (by omega) (by omega) hz0L) hz0NotN
        (disjoint_left.mp (disj i (i + 1) (by omega) (by omega) (by omega) (by omega) (by omega)) hz0L)
        (disjoint_left.mp (disj i (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega)) hz0L)
        hz0_out
      have hsub : insert z0 N_i ⊆ L i ∩ F_full D V q := insert_subset
        (mem_inter.mpr ⟨hz0L, hz0_Ff⟩)
        (fun x hx => mem_inter.mpr ⟨hNiL hx, fanN3_subset_F_full D V q (mem_fanN3 hNifan hx)⟩)
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hz0NotN, hNi_eq1] at hc; exact hc
  have hlayer_longStart : ∀ i ∈ LongStarts, i ∉ Bad2 →
      q + 2 ≤ (L i ∩ (F_full D V q ∪ F_weak_even D V q)).card := by
    intro i hiLS hiNotB2
    obtain ⟨hiS, hilt, hinextF⟩ := mem_filter.mp hiLS
    obtain ⟨hiF, hScond⟩ := mem_filter.mp hiS
    obtain ⟨hiI, N_i, hNiL, hNifan⟩ := mem_filter.mp hiF
    obtain ⟨hi1, hib⟩ := mem_Icc.mp hiI
    have hiNotB : i ∉ BadIdx := fun h => hiNotB2 (mem_union_left _ h)
    by_cases hNi_ge2 : q + 2 ≤ N_i.card
    · exact hNi_ge2.trans (card_le_card fun x hx =>
        mem_inter.mpr ⟨hNiL hx, mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 hNifan hx))⟩)
    · have hNi_eq1 : N_i.card = q + 1 := by have := hNifan.2.2.2.1; omega
      obtain ⟨N1, hN1L, hN1fan⟩ := (mem_filter.mp hinextF).2
      have hL1_cl : ∀ x ∈ L (i + 1), x ∉ N1 → outN D V x ⊆ N1 ∪ L (i + 2) :=
        hdrop_cl (i + 1) (by omega) (by omega) (by simpa using hiF) (by simpa using hiNotB) N1 hN1L hN1fan
      by_cases h1sh1 : i = 1 ∧ shift = 1
      · obtain ⟨rfl, hsh1⟩ := h1sh1
        have hL1_card : (L 1).card = q + 2 := by omega
        have hsdiff_pos : 0 < (L 1 \ N_i).card := by have := card_sdiff_add_card_eq_card hNiL; omega
        obtain ⟨z0, hz0⟩ := card_pos.mp hsdiff_pos
        obtain ⟨hz0L1, hz0NotN⟩ := mem_sdiff.mp hz0
        have hL1_eq' : L 1 = insert z0 N_i := by
          have hsub : insert z0 N_i ⊆ L 1 := insert_subset hz0L1 hNiL
          have hc : (insert z0 N_i).card = q + 2 := by rw [card_insert_of_notMem hz0NotN, hNi_eq1]
          exact (eq_of_subset_of_card_le hsub (by omega)).symm
        have hz0_out : outN D V z0 ⊆ N_i ∪ L 2 := fun y hy => by
          rcases mem_union.mp (hcl1 z0 hz0L1 hy) with hy1 | hy2
          · rw [hL1_eq', mem_insert] at hy1
            rcases hy1 with rfl | hyN
            · exact (loopfree free (by omega) (sub 1 le_rfl (by omega) hz0L1) (mem_outN.mp hy).2).elim
            · exact mem_union_left _ hyN
          · exact mem_union_right _ hy2
        have hz0_Ff : z0 ∈ F_full D V q := cor22_mem_F_full (by omega) free reg hNifan hNi_eq1
          hN1L hN1fan
          ((disj 1 3 le_rfl (by omega) (by omega) (by omega) (by decide)).mono_left hNiL)
          (disj 2 3 (by omega) (by omega) (by omega) (by omega) (by decide))
          hL1_cl (sub 1 le_rfl (by omega) hz0L1) hz0NotN
          (disjoint_left.mp (disj 1 2 le_rfl (by omega) (by omega) (by omega) (by decide)) hz0L1)
          (disjoint_left.mp (disj 1 3 le_rfl (by omega) (by omega) (by omega) (by decide)) hz0L1)
          hz0_out
        have hsub : insert z0 N_i ⊆ L 1 ∩ (F_full D V q ∪ F_weak_even D V q) := insert_subset
          (mem_inter.mpr ⟨hz0L1, mem_union_left _ hz0_Ff⟩)
          (fun x hx => mem_inter.mpr ⟨hNiL hx, mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 hNifan hx))⟩)
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hz0NotN, hNi_eq1] at hc; exact hc
      · have hLi_eq3 : (L i).card = q + 3 := by
          by_cases hi_eq1 : i = 1
          · subst hi_eq1; omega
          · have hnotprev : i - 1 ∉ F := hScond.resolve_left hi_eq1
            have hnotfan : ¬ HasMinFanDelta D V q 3 (L (i - 1)) (L i) := fun hf =>
              hnotprev (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rwa [show i - 1 + 1 = i by omega]⟩)
            have h := hL_exact_of_not_bad i (by omega) (by omega) hiNotB
            rw [ite_eq_right hnotfan] at h; exact h
        have hsdiff2 : (L i \ N_i).card = 2 := by have := card_sdiff_add_card_eq_card hNiL; omega
        obtain ⟨z1, z2, hz12_ne, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff2
        have hz1_in : z1 ∈ L i \ N_i := by rw [hsdiff_eq]; exact mem_insert_self _ _
        have hz2_in : z2 ∈ L i \ N_i := by rw [hsdiff_eq]; exact mem_insert_of_mem (mem_singleton_self _)
        have hLi_eq_u : L i = N_i ∪ {z1, z2} := by rw [← hsdiff_eq, union_sdiff_of_subset hNiL]
        obtain ⟨z, hz_pair, hz_FW⟩ := runStart_exists_mem_F_union_even_excess7 (L := L) (q := q) (shift := shift) (j := i)
          hq6000 heven free reg (by omega) hi1 (by omega)
          (fun a ha1 hai => sub a ha1 (by omega))
          (fun a₁ a₂ ha1 ha2 hb1 hb2 hne => disj a₁ a₂ ha1 (by omega) hb1 (by omega) hne)
          (fun a ha1 hai => stepL a ha1 (by omega))
          hL1_eq (fun a ha2 hai => hL_ge a ha2 (by omega))
          (fun a c ha1 hac hci => hinterval a c ha1 hac (by omega))
          hLi_eq_u hNifan hNi_eq1 hz12_ne (mem_sdiff.mp hz1_in).2 (mem_sdiff.mp hz2_in).2
          hN1L hN1fan hL1_cl
          (fun hi2 => ⟨hpar2 z1 (hi2 ▸ (mem_sdiff.mp hz1_in).1), hpar2 z2 (hi2 ▸ (mem_sdiff.mp hz2_in).1)⟩)
        have hz_sdiff : z ∈ L i \ N_i := by rw [hsdiff_eq]; exact hz_pair
        have hsub : insert z N_i ⊆ L i ∩ (F_full D V q ∪ F_weak_even D V q) := insert_subset
          (mem_inter.mpr ⟨(mem_sdiff.mp hz_sdiff).1, hz_FW⟩)
          (fun x hx => mem_inter.mpr ⟨hNiL hx, mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 hNifan hx))⟩)
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (mem_sdiff.mp hz_sdiff).2, hNi_eq1] at hc; exact hc
  -- Sum per-layer counts across `F` (and add `V₁(N')` when `Wide.Nonempty`)!
  have hdisj_F : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ F_full D V q) := fun i hi j hj hne =>
    (disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
      (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
      inter_subset_left inter_subset_left
  have hdisj_FW : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ (F_full D V q ∪ F_weak_even D V q)) :=
    fun i hi j hj hne =>
      (disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
        (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
        inter_subset_left inter_subset_left
  have hFf_bound : (q + 2) * c1 - m - min m (c1 - m) - errB + N_nd ≤ (S_lim ∩ F_full D V q).card := by
    have hsub_tot : F.biUnion (fun i => L i ∩ F_full D V q) ⊆ S_lim ∩ F_full D V q := fun x hx => by
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, (mem_inter.mp hxi).1⟩, (mem_inter.mp hxi).2⟩
    have hsub_nd : ((Icc 1 (b - 1)) \ F).biUnion L ∩ F_full D V q ⊆ S_lim ∩ F_full D V q :=
      inter_subset_inter (biUnion_subset_biUnion_of_subset_left L sdiff_subset) Subset.rfl
    have hdj_nd : Disjoint (F.biUnion (fun i => L i ∩ F_full D V q)) (((Icc 1 (b - 1)) \ F).biUnion L ∩ F_full D V q) :=
      disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx1
        obtain ⟨j, hjS, hxj⟩ := mem_biUnion.mp (mem_inter.mp hx2).1
        have hne : i ≠ j := fun he => (mem_sdiff.mp hjS).2 (he ▸ hiF)
        exact disjoint_left.mp (disj i j (mem_Icc.mp (mem_filter.mp hiF).1).1
          (by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega)
          (mem_Icc.mp (mem_sdiff.mp hjS).1).1 (by have := (mem_Icc.mp (mem_sdiff.mp hjS).1).2; omega) hne)
          (mem_inter.mp hxi).1 hxj
    have hsum_ge : ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) -
        (if i ∈ LongStarts then 1 else 0) - (if i ∈ Bad2 then 1 else 0)) ≤
        ∑ i ∈ F, (L i ∩ F_full D V q).card := by
      refine sum_le_sum fun i hi => ?_
      have hbase := hlayer_base i hi
      by_cases hiE : i ∈ Ends
      · split_ifs <;> omega
      · by_cases hiS : i ∈ Starts
        · have hiLS : i ∈ LongStarts := by
            refine mem_filter.mpr ⟨hiS, ?_, ?_⟩
            · have hiI := mem_Icc.mp (mem_filter.mp hi).1
              by_contra hge; exact hiE (mem_filter.mpr ⟨hi, Or.inl (by omega)⟩)
            · by_contra hnot; exact hiE (mem_filter.mpr ⟨hi, Or.inr hnot⟩)
          split_ifs <;> omega
        · by_cases hiB : i ∈ Bad2
          · split_ifs <;> omega
          · have h2 := hlayer_interior i hi hiS hiE hiB
            have hiNotLS : i ∉ LongStarts := fun h => hiS (filter_subset _ _ h)
            rw [ite_eq_right hiE, ite_eq_right hiNotLS, ite_eq_right hiB]; omega
    have hsum_id : (q + 2) * F.card - Ends.card - LongStarts.card - Bad2.card ≤
        ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) -
          (if i ∈ LongStarts then 1 else 0) - (if i ∈ Bad2 then 1 else 0)) := by
      have hpt : ∀ i ∈ F, ((q + 2 : ℕ) : ℤ) - (if i ∈ Ends then 1 else 0) -
          (if i ∈ LongStarts then 1 else 0) - (if i ∈ Bad2 then 1 else 0) ≤
          (((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ LongStarts then 1 else 0) -
            (if i ∈ Bad2 then 1 else 0) : ℕ) : ℤ) := fun _ _ => by split_ifs <;> omega
      have hs := sum_le_sum hpt
      rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
      have hE_sum : ∑ i ∈ F, (if i ∈ Ends then (1 : ℤ) else 0) = (Ends.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2; ext i; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨filter_subset _ F h, h⟩⟩
      have hLS_sum : ∑ i ∈ F, (if i ∈ LongStarts then (1 : ℤ) else 0) = (LongStarts.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2; ext i; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨(filter_subset _ Starts).trans (filter_subset _ F) h, h⟩⟩
      have hB_sum : ∑ i ∈ F, (if i ∈ Bad2 then (1 : ℤ) else 0) ≤ (Bad2.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card (fun i hi => (mem_filter.mp hi).2)
      rw [hE_sum, hLS_sum] at hs
      have hZ : (((q + 2) * F.card : ℕ) : ℤ) - (Ends.card : ℤ) - (LongStarts.card : ℤ) - (Bad2.card : ℤ) ≤
          ((∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ LongStarts then 1 else 0) -
            (if i ∈ Bad2 then 1 else 0)) : ℕ) : ℤ) := by
        have hmulZ : (F.card : ℤ) * ((q + 2 : ℕ) : ℤ) = (((q + 2) * F.card : ℕ) : ℤ) := by push_cast; ring
        rw [hmulZ] at hs; rw [Nat.cast_sum]; linarith
      omega
    have hc_tot := card_le_card (union_subset hsub_tot hsub_nd)
    rw [card_union_of_disjoint hdj_nd, card_biUnion hdisj_F] at hc_tot
    rw [hF_card] at hsum_id hLS_le
    have hE_eq_m : Ends.card = m := hE_eq_S
    dsimp only [N_nd, m, Starts, LongStarts, errB, Wide, c1] at *; omega
  have hFW_F_bound : (q + 2) * c1 - m - errB ≤ (F.biUnion (fun i => L i ∩ (F_full D V q ∪ F_weak_even D V q))).card := by
    rw [card_biUnion hdisj_FW]
    have hsum_ge : ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ Bad2 then 1 else 0)) ≤
        ∑ i ∈ F, (L i ∩ (F_full D V q ∪ F_weak_even D V q)).card := by
      refine sum_le_sum fun i hi => ?_
      have hbase : q + 1 ≤ (L i ∩ (F_full D V q ∪ F_weak_even D V q)).card :=
        (hlayer_base i hi).trans (card_le_card (inter_subset_inter Subset.rfl subset_union_left))
      by_cases hiE : i ∈ Ends
      · split_ifs <;> omega
      · by_cases hiB : i ∈ Bad2
        · rw [ite_eq_right hiE, ite_eq_left hiB]; omega
        · by_cases hiS : i ∈ Starts
          · have hiLS : i ∈ LongStarts := by
              refine mem_filter.mpr ⟨hiS, ?_, ?_⟩
              · have hiI := mem_Icc.mp (mem_filter.mp hi).1
                by_contra hge; exact hiE (mem_filter.mpr ⟨hi, Or.inl (by omega)⟩)
              · by_contra hnot; exact hiE (mem_filter.mpr ⟨hi, Or.inr hnot⟩)
            have h2 := hlayer_longStart i hiLS hiB
            rw [ite_eq_right hiE, ite_eq_right hiB]; omega
          · have h2 : q + 2 ≤ (L i ∩ (F_full D V q ∪ F_weak_even D V q)).card :=
              (hlayer_interior i hi hiS hiE hiB).trans
                (card_le_card (inter_subset_inter Subset.rfl subset_union_left))
            rw [ite_eq_right hiE, ite_eq_right hiB]; omega
    have hsum_id : (q + 2) * F.card - Ends.card - Bad2.card ≤
        ∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ Bad2 then 1 else 0)) := by
      have hpt : ∀ i ∈ F, ((q + 2 : ℕ) : ℤ) - (if i ∈ Ends then 1 else 0) - (if i ∈ Bad2 then 1 else 0) ≤
          (((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ Bad2 then 1 else 0) : ℕ) : ℤ) :=
        fun _ _ => by split_ifs <;> omega
      have hs := sum_le_sum hpt
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
      have hE_sum : ∑ i ∈ F, (if i ∈ Ends then (1 : ℤ) else 0) = (Ends.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2; ext i; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨filter_subset _ F h, h⟩⟩
      have hB_sum : ∑ i ∈ F, (if i ∈ Bad2 then (1 : ℤ) else 0) ≤ (Bad2.card : ℤ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card (fun i hi => (mem_filter.mp hi).2)
      rw [hE_sum] at hs
      have hZ : (((q + 2) * F.card : ℕ) : ℤ) - (Ends.card : ℤ) - (Bad2.card : ℤ) ≤
          ((∑ i ∈ F, ((q + 2) - (if i ∈ Ends then 1 else 0) - (if i ∈ Bad2 then 1 else 0)) : ℕ) : ℤ) := by
        have hmulZ : (F.card : ℤ) * ((q + 2 : ℕ) : ℤ) = (((q + 2) * F.card : ℕ) : ℤ) := by push_cast; ring
        rw [hmulZ] at hs; rw [Nat.cast_sum]; linarith
      omega
    have hE_eq_m : Ends.card = m := hE_eq_S
    rw [hF_card] at hsum_id; omega
  have hFW_bound : (q + 2) * c1 - m - errB + (if Wide.Nonempty then q - 10 else N_nd) ≤
      (S_lim ∩ (F_full D V q ∪ F_weak_even D V q)).card := by
    have hsub_F : F.biUnion (fun i => L i ∩ (F_full D V q ∪ F_weak_even D V q)) ⊆
        S_lim ∩ (F_full D V q ∪ F_weak_even D V q) := fun x hx => by
      obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, (mem_inter.mp hxi).1⟩, (mem_inter.mp hxi).2⟩
    by_cases hWne : Wide.Nonempty
    · rw [ite_eq_left hWne]
      obtain ⟨i0, hi0W⟩ := hWne
      obtain ⟨hi0I, N0, hN0L, hN0wide⟩ := mem_filter.mp hi0W
      let V1_0 := N0.filter (fun w => (outN D N0 w).card = 1)
      obtain ⟨hV1_ge, _⟩ : q - 10 ≤ V1_0.card ∧ (N0 \ V1_0).card ≤ 21 :=
        wideFan11_V1_card_ge (by omega) free hN0wide
      have hi0NotF : i0 ∉ F := fun hF => by
        obtain ⟨_, N3, hN3L, hN3fan⟩ := mem_filter.mp hF
        have hdj := wideFan11_disjoint_minFan3 hN0wide hN3fan
        have hcu := card_le_card (union_subset hN0L hN3L)
        rw [card_union_of_disjoint hdj] at hcu
        have hLi0 := hinterval i0 i0 (mem_Icc.mp hi0I).1 le_rfl (by have := (mem_Icc.mp hi0I).2; omega)
        rw [Icc_self, singleton_biUnion, show i0 + 1 - i0 = 1 by omega, Nat.mul_one] at hLi0
        have := hN0wide.2.2.2.1; have := hN3fan.2.2.2.1; omega
      have hV1_sub : V1_0 ⊆ S_lim ∩ (F_full D V q ∪ F_weak_even D V q) := fun w hw => by
        obtain ⟨hwN0, hwd1⟩ := mem_filter.mp hw
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i0, hi0I, hN0L hwN0⟩,
          wideFan11_V1_mem_F_full_or_F_weak_even hq6000 heven free reg hN0wide hwN0 hwd1⟩
      have hdj_VW : Disjoint (F.biUnion (fun i => L i ∩ (F_full D V q ∪ F_weak_even D V q))) V1_0 :=
        disjoint_left.mpr fun w hwF hwV => by
          obtain ⟨i, hiF, hwi⟩ := mem_biUnion.mp hwF
          have hne : i ≠ i0 := fun he => hi0NotF (he ▸ hiF)
          exact disjoint_left.mp (disj i i0 (mem_Icc.mp (mem_filter.mp hiF).1).1
            (by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega)
            (mem_Icc.mp hi0I).1 (by have := (mem_Icc.mp hi0I).2; omega) hne)
            (mem_inter.mp hwi).1 (hN0L (mem_filter.mp hwV).1)
      have hc := card_le_card (union_subset hsub_F hV1_sub)
      rw [card_union_of_disjoint hdj_VW] at hc; omega
    · rw [ite_eq_right hWne]
      have hsub_nd : ((Icc 1 (b - 1)) \ F).biUnion L ∩ F_full D V q ⊆
          S_lim ∩ (F_full D V q ∪ F_weak_even D V q) :=
        inter_subset_inter (biUnion_subset_biUnion_of_subset_left L sdiff_subset) subset_union_left
      have hdj_nd : Disjoint (F.biUnion (fun i => L i ∩ (F_full D V q ∪ F_weak_even D V q)))
          (((Icc 1 (b - 1)) \ F).biUnion L ∩ F_full D V q) :=
        disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx1
          obtain ⟨j, hjS, hxj⟩ := mem_biUnion.mp (mem_inter.mp hx2).1
          have hne : i ≠ j := fun he => (mem_sdiff.mp hjS).2 (he ▸ hiF)
          exact disjoint_left.mp (disj i j (mem_Icc.mp (mem_filter.mp hiF).1).1
            (by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega)
            (mem_Icc.mp (mem_sdiff.mp hjS).1).1 (by have := (mem_Icc.mp (mem_sdiff.mp hjS).1).2; omega) hne)
            (mem_inter.mp hxi).1 hxj
      have hc := card_le_card (union_subset hsub_F hsub_nd)
      rw [card_union_of_disjoint hdj_nd] at hc
      dsimp only [N_nd, m, Starts, LongStarts, errB, Wide, c1] at *; omega
  exact ⟨hF_card, h0_m', hpos_m', hFf_bound, hFW_bound⟩

/-- **Exact Layer-by-Layer Decomposition for `V1Clean` Vertices (`V1Clean_bfs_eq_int_union_ext`):**
For ANY `v ∈ V1Clean D V q` with witness `(N₀, T₀)` and `1 ≤ s ≤ q / 2`:
`bfs D V v s = bfs D N₀ v s ∪ setLayer2 D V T₀ s` (disjoint!)! -/
theorem V1Clean_bfs_eq_int_union_ext {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {q v s : ℕ}
    (hq13 : 13 ≤ q) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + 3)
    (hfan : IsMinFanDelta D V q 3 N₀ T₀) (hvN : v ∈ N₀) (hvd1 : (outN D N₀ v).card = 1)
    (hs1 : 1 ≤ s) (hsb : s ≤ q / 2) :
    Disjoint (bfs D N₀ v s) (setLayer2 D V T₀ s) ∧
    bfs D V v s = bfs D N₀ v s ∪ setLayer2 D V T₀ s := by
  classical
  have hvV : v ∈ V := hfan.1 hvN
  have hdisj_NT : Disjoint (setBall2 D V T₀ (s - 1)) N₀ :=
    minFan3_ball_disj hq13 free reg hfan Subset.rfl hs1 (by omega)
  have hL_sub_ball : setLayer2 D V T₀ s ⊆ setBall2 D V T₀ (s - 1) := by
    have h1 : setLayer2 D V T₀ s ⊆ (Icc 1 s).biUnion (setLayer2 D V T₀) :=
      subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hs1, le_rfl⟩)
    rwa [biUnion_setLayer2 D V T₀ s hs1] at h1
  have hdisj : Disjoint (bfs D N₀ v s) (setLayer2 D V T₀ s) :=
    hdisj_NT.symm.mono (bfs_sub hvN s) hL_sub_ball
  refine ⟨hdisj, ?_⟩
  rcases Nat.eq_or_lt_of_le hs1 with rfl | hs2
  · simp only [setLayer2, bfs_one_eq_outN free (by omega) hvV, bfs_one_eq_outN (free.mono_set hfan.1) (by omega) hvN]
    have hTsub : T₀ ⊆ outN D V v := minFan3_V1_complete_T hfan reg hvN hvd1
    ext x; simp only [mem_union, mem_outN]
    constructor
    · intro ⟨hxV, hvx⟩
      rcases mem_union.mp (hfan.2.2.2.2.2.2.2 v hvN (mem_outN.mpr ⟨hxV, hvx⟩)) with hxN | hxT
      · exact Or.inl ⟨hxN, hvx⟩
      · exact Or.inr hxT
    · rintro (⟨hxN, hvx⟩ | hxT)
      · exact ⟨hfan.1 hxN, hvx⟩
      · exact mem_outN.mp (hTsub hxT)
  · obtain ⟨hdp_s, hp_s⟩ := puncture_eq_int_union_ext_V1 hq13 free reg hs1 (by omega) hfan hvN hvd1
    obtain ⟨_, hp_prev⟩ := puncture_eq_int_union_ext_V1 hq13 free reg (by omega : 1 ≤ s - 1) (by omega) hfan hvN hvd1
    have hbfs_sdiff : ∀ (W : Finset ℕ), v ∈ W →
        bfs D W v s = puncture D W v s \ puncture D W v (s - 1) := fun W _ => by
      ext x; simp only [mem_sdiff, puncture, mem_biUnion, mem_Icc]
      constructor
      · intro hx
        refine ⟨⟨s, ⟨hs1, le_rfl⟩, hx⟩, ?_⟩
        rintro ⟨j, ⟨_, hj⟩, hxj⟩
        exact disjoint_left.mp (bfs_disj s j (by omega)) hx hxj
      · rintro ⟨⟨j, ⟨hj1, hjs⟩, hxj⟩, hnot⟩
        by_cases hjeq : j = s
        · exact hjeq ▸ hxj
        · exact (hnot ⟨j, ⟨hj1, by omega⟩, hxj⟩).elim
    rw [hbfs_sdiff V hvV, hbfs_sdiff N₀ hvN, hp_s, hp_prev]
    have hL_eq : setLayer2 D V T₀ s = setBall2 D V T₀ (s - 1) \ setBall2 D V T₀ (s - 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
      rfl
    have hprev_sub : s - 1 - 1 = s - 2 := by omega
    rw [hprev_sub, hL_eq]
    have hd_N_prev : Disjoint (puncture D N₀ v s) (setBall2 D V T₀ (s - 2)) :=
      hdp_s.mono_right (setBall2_mono D V T₀ (by omega))
    have hd_B_prev : Disjoint (setBall2 D V T₀ (s - 1)) (puncture D N₀ v (s - 1)) :=
      hdisj_NT.mono_right (fun x hx => puncture_sub hvN hx)
    ext x; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hN | hB, hnot⟩
      · exact Or.inl ⟨hN, fun h => hnot (Or.inl h)⟩
      · exact Or.inr ⟨hB, fun h => hnot (Or.inr h)⟩
    · rintro (⟨hN, hnotN⟩ | ⟨hB, hnotB⟩)
      · exact ⟨Or.inl hN, fun h => h.elim hnotN (fun hB' => disjoint_left.mp hd_N_prev hN hB')⟩
      · exact ⟨Or.inr hB, fun h => h.elim (fun hN' => disjoint_left.mp hd_B_prev hB hN') hnotB⟩

set_option maxHeartbeats 800000 in
/-- **Universal Parity-Free `F_full` Floor (`F_full_floor_even`):**
For EVERY `w ∈ F_full D V q` (covering `fanN3` AND BOTH branches of `F_full_extra`, `6000 ≤ q` even,
`b = q / 2`, `r = q + 3`), there exists `c1 ≤ b - 1` satisfying ALL 4 universal floors:
1. `b * r + (b - 1) - c1 ≤ (puncture D V w b).card`,
2. `(b - 1) * r + (b - 2) - c1 ≤ (puncture D V w (b - 1)).card`,
3. `(b - 1) + (q + 1) * c1 + (bfs D V w b ∩ F_full D V q).card ≤ (puncture D V w b ∩ F_full D V q).card`,
4. `(q - 2) * c1 ≤ (puncture D V w b ∩ V1Clean D V q).card`! -/
theorem F_full_floor_even {D : CH.Digraph} {V : Finset ℕ} {q w : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ u ∈ V, (outN D V u).card = q + 3) (hw : w ∈ F_full D V q) :
    let b := q / 2
    let r := q + 3
    ∃ c1 ≤ b - 1,
      b * r + (b - 1) - c1 ≤ (puncture D V w b).card ∧
      (b - 1) * r + (b - 2) - c1 ≤ (puncture D V w (b - 1)).card ∧
      (b - 1) + (q + 1) * c1 + (bfs D V w b ∩ F_full D V q).card ≤ (puncture D V w b ∩ F_full D V q).card ∧
      (q - 2) * c1 ≤ (puncture D V w b ∩ V1Clean D V q).card := by
  classical
  intro b r
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
  -- Helper: on any layer system `L`, `F := (Icc 1 k).filter HasMinFanDelta` gives `(q+1)*F.card` in `F_full` & `(q-2)*F.card` in `V1Clean`!
  have hfan_counts : ∀ (L : ℕ → Finset ℕ) (k : ℕ),
      (∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j)) →
      let F := (Icc 1 k).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))
      (q + 1) * F.card ≤ (((Icc 1 k).biUnion L) ∩ F_full D V q).card ∧
      (q - 2) * F.card ≤ (((Icc 1 k).biUnion L) ∩ V1Clean D V q).card := by
    intro L k hdj F
    have hdj_Ff : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ F_full D V q) := fun i hi j hj hne =>
      (hdj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp (mem_filter.mp hi).1).2
        (mem_Icc.mp (mem_filter.mp hj).1).1 (mem_Icc.mp (mem_filter.mp hj).1).2 hne).mono
        inter_subset_left inter_subset_left
    have hdj_V1 : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ V1Clean D V q) := fun i hi j hj hne =>
      (hdj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (mem_Icc.mp (mem_filter.mp hi).1).2
        (mem_Icc.mp (mem_filter.mp hj).1).1 (mem_Icc.mp (mem_filter.mp hj).1).2 hne).mono
        inter_subset_left inter_subset_left
    have hsub_Ff : F.biUnion (fun i => L i ∩ F_full D V q) ⊆ ((Icc 1 k).biUnion L) ∩ F_full D V q := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, (mem_inter.mp hxi).1⟩, (mem_inter.mp hxi).2⟩
    have hsub_V1 : F.biUnion (fun i => L i ∩ V1Clean D V q) ⊆ ((Icc 1 k).biUnion L) ∩ V1Clean D V q := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, (mem_inter.mp hxi).1⟩, (mem_inter.mp hxi).2⟩
    constructor
    · refine (?_ : (q + 1) * F.card ≤ (F.biUnion (fun i => L i ∩ F_full D V q)).card).trans (card_le_card hsub_Ff)
      rw [card_biUnion hdj_Ff]
      calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ F, (L i ∩ F_full D V q).card := sum_le_sum fun i hi => by
            obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
            exact hN'fan.2.2.2.1.trans (card_le_card fun x hx =>
              mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩)
    · refine (?_ : (q - 2) * F.card ≤ (F.biUnion (fun i => L i ∩ V1Clean D V q)).card).trans (card_le_card hsub_V1)
      rw [card_biUnion hdj_V1]
      calc (q - 2) * F.card = ∑ _i ∈ F, (q - 2) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ F, (L i ∩ V1Clean D V q).card := sum_le_sum fun i hi => by
            obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
            let V1 := N'.filter (fun x => (outN D N' x).card = 1)
            obtain ⟨hV1ge, _⟩ : q - 2 ≤ V1.card ∧ (N' \ V1).card ≤ 5 := minFan3_V1_card_ge (by omega) free hN'fan
            exact hV1ge.trans (card_le_card fun x hx => by
              obtain ⟨hxN, hxd1⟩ := mem_filter.mp hx
              exact mem_inter.mpr ⟨hN'L hxN, mem_filter.mpr ⟨hN'fan.1 hxN, N', _, hN'fan, hxN, hxd1⟩⟩)
  -- Helper: `Disjoint (puncture D V w (b - 1)) (bfs D V w b)`:
  have hdj_punc_bfs : Disjoint (puncture D V w (b - 1)) (bfs D V w b) :=
    disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx1
      exact disjoint_left.mp (bfs_disj j b (by have := (mem_Icc.mp hj).2; omega)) hxj hx2
  have hpunc_prev_sub : puncture D V w (b - 1) ⊆ puncture D V w b := puncture_mono (by omega)
  have hbfs_sub_punc : bfs D V w b ⊆ puncture D V w b := fun x hx =>
    mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩
  unfold F_full at hw
  rcases mem_union.mp hw with hw_fan | hw_ex
  · -- Part A: `w ∈ fanN3 D V q`!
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
        exact ⟨fun ⟨hyV, hwy⟩ => (mem_union.mp (hfan.2.2.2.2.2.2.2 w hwN (mem_outN.mpr ⟨hyV, hwy⟩))).elim
            (fun h => Or.inl ⟨h, hwy⟩) (fun h => Or.inr ⟨h, hwy⟩),
          fun h => h.elim (fun ⟨h1, h2⟩ => ⟨hfan.1 h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨hfan.2.1 h1, h2⟩)⟩
      have hc := reg w hwV
      rw [hout_eq, card_union_of_disjoint (hfan.2.2.1.mono outN_subset outN_subset)] at hc
      dsimp only [kw, Tw] at hc ⊢; omega
    set L := setLayer2 D V Tw
    have hL1 : (L 1).card = q + 3 - kw := by simp only [L, setLayer2]; exact hTw_card
    have hcl1 : ∀ z ∈ L 1, outN D V z ⊆ L 1 ∪ L 2 := fun z hz y hy => by
      have h := setLayer2_step D V Tw 1 le_rfl z hz hy
      rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
    have hL12 := seedLayer_hL12_q3 (by omega) free reg hkw3
      (by simp only [setLayer2]; exact hTw_sub_V)
      (by simp only [setLayer2]; exact sdiff_subset.trans (setBall2_sub hTw_sub_V 1))
      (setLayer2_disj D V Tw 1 2 le_rfl (by decide) (by decide)) hcl1 hL1
    have hfloor := rootStratQ3_floor_ge_77 (L := L) (shift := kw) (by omega) free reg hkw3
      (fun i hi1 _ => by
        have h1 : L i ⊆ (Icc 1 i).biUnion L := subset_biUnion_of_mem L (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D V Tw i hi1] at h1; exact h1.trans (setBall2_sub hTw_sub_V (i - 1)))
      (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V Tw i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer2_step D V Tw i hi1) (by omega) hL12
    set c1 := layerFanDeltaCount D V q 3 L b
    have hc1_le : c1 ≤ b - 1 := layerFanDeltaCount_le_pred D V q 3 L b
    have hc1_prev : layerFanDeltaCount D V q 3 L (b - 1) ≤ c1 := layerFanDeltaCount_mono D V q 3 L (by omega)
    have hball_disj : ∀ s, 1 ≤ s → s ≤ b → Disjoint (setBall2 D V Tw (s - 1)) N₀ :=
      fun s hs1 hsb => minFan3_ball_disj (by omega) free reg hfan hTw_sub_T hs1 (by dsimp only [b] at hsb; omega)
    have hball_punc : ∀ s, 1 ≤ s → s ≤ b → setBall2 D V Tw (s - 1) ⊆ puncture D V w s := fun s hs1 hsb x hx => by
      obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hTw_sub_V (s - 1) x hx
      have hwt : D w t = true := (mem_outN.mp ht).2
      have hxne : x ≠ w := fun he => disjoint_left.mp (hball_disj s hs1 hsb) hx (he ▸ hwN)
      have hxV : x ∈ V := setBall2_sub hTw_sub_V (s - 1) hx
      have hball : x ∈ ball D V w s := mem_ball.mpr ⟨hxV, l + 1, by omega, .step (hTw_sub_V ht) hwt wk⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball; exact hball.resolve_left hxne
    have hcomb : ∀ s, 1 ≤ s → s ≤ b →
        (puncture D N₀ w s).card + ((Icc 1 s).biUnion L).card ≤ (puncture D V w s).card := fun s hs1 hsb => by
      rw [biUnion_setLayer2 D V Tw s hs1]
      have hsub1 : puncture D N₀ w s ⊆ puncture D V w s :=
        (minFan2_internal_puncture_sub hfan.1 hwN).trans inter_subset_left
      have hd : Disjoint (puncture D N₀ w s) (setBall2 D V Tw (s - 1)) :=
        (hball_disj s hs1 hsb).symm.mono (fun x hx => puncture_sub hwN hx) Subset.rfl
      have hc := card_le_card (union_subset hsub1 (hball_punc s hs1 hsb))
      rwa [card_union_of_disjoint hd] at hc
    have hint_b := minFan3_internal_puncture_ge (by omega) free hfan hwN b (by omega) (by dsimp only [b]; omega)
    have hint_b1 := minFan3_internal_puncture_ge (by omega) free hfan hwN (b - 1) (by omega) (by dsimp only [b]; omega)
    have hP_b : b * r + (b - 1) - c1 ≤ (puncture D V w b).card := by
      have h1 := hfloor b (by omega) (by omega); have h2 := hcomb b (by omega) le_rfl
      have hmul : b * r = (q + 3) * b := by dsimp only [r]; ring
      have hsub_le : kw + c1 ≤ (q + 3) * b := by
        have : 2 * b ≤ (q + 3) * b := Nat.mul_le_mul_right b (by omega); omega
      omega
    have hP_b1 : (b - 1) * r + (b - 2) - c1 ≤ (puncture D V w (b - 1)).card := by
      have h1 := hfloor (b - 1) (by omega) (by omega); have h2 := hcomb (b - 1) (by omega) (by omega)
      have hmul : (b - 1) * r = (q + 3) * (b - 1) := by dsimp only [r]; ring
      have hsub_le : kw + layerFanDeltaCount D V q 3 L (b - 1) ≤ (q + 3) * (b - 1) := by
        have : 2 * (b - 1) ≤ (q + 3) * (b - 1) := Nat.mul_le_mul_right _ (by omega); omega
      omega
    obtain ⟨hfc_Ff, hfc_V1⟩ := hfan_counts L (b - 1) (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V Tw i j hi1 hj1 hne)
    have hFf_tot : (b - 1) + (q + 1) * c1 + (bfs D V w b ∩ F_full D V q).card ≤ (puncture D V w b ∩ F_full D V q).card := by
      set A1 := puncture D N₀ w (b - 1)
      set A2 := ((Icc 1 (b - 1)).biUnion L) ∩ F_full D V q
      set A3 := bfs D V w b ∩ F_full D V q
      have hA1_p : A1 ⊆ puncture D V w (b - 1) := (minFan2_internal_puncture_sub hfan.1 hwN).trans inter_subset_left
      have hA2_p : A2 ⊆ puncture D V w (b - 1) := by
        refine inter_subset_left.trans ?_
        rw [biUnion_setLayer2 D V Tw (b - 1) (by omega), show b - 1 - 1 = b - 2 by omega]
        exact hball_punc (b - 1) (by omega) (by omega)
      have hA1_Ff : A1 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
        mem_inter.mpr ⟨hpunc_prev_sub (hA1_p hx), fanN3_subset_F_full D V q (mem_fanN3 hfan (puncture_sub hwN hx))⟩
      have hA2_Ff : A2 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
        mem_inter.mpr ⟨hpunc_prev_sub (hA2_p hx), (mem_inter.mp hx).2⟩
      have hA3_Ff : A3 ⊆ puncture D V w b ∩ F_full D V q := inter_subset_inter hbfs_sub_punc Subset.rfl
      have hd12 : Disjoint A1 A2 := by
        refine ((hball_disj (b - 1) (by omega) (by omega)).symm.mono (fun x hx => puncture_sub hwN hx) ?_)
        rw [← biUnion_setLayer2 D V Tw (b - 1) (by omega)]; exact inter_subset_left
      have hd12_3 : Disjoint (A1 ∪ A2) A3 :=
        (hdj_punc_bfs.mono (union_subset hA1_p hA2_p) inter_subset_left)
      have hc := card_le_card (union_subset (union_subset hA1_Ff hA2_Ff) hA3_Ff)
      rw [card_union_of_disjoint hd12_3, card_union_of_disjoint hd12] at hc
      have hFc : ((Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))).card = c1 := rfl
      rw [hFc] at hfc_Ff; omega
    have hV1_tot : (q - 2) * c1 ≤ (puncture D V w b ∩ V1Clean D V q).card := by
      have hsub : ((Icc 1 (b - 1)).biUnion L) ∩ V1Clean D V q ⊆ puncture D V w b ∩ V1Clean D V q := by
        refine inter_subset_inter ?_ Subset.rfl
        rw [biUnion_setLayer2 D V Tw (b - 1) (by omega)]
        exact (hball_punc (b - 1) (by omega) (by omega)).trans hpunc_prev_sub
      have hFc : ((Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))).card = c1 := rfl
      rw [hFc] at hfc_V1; exact hfc_V1.trans (card_le_card hsub)
    exact ⟨c1, hc1_le, hP_b, hP_b1, hFf_tot, hV1_tot⟩
  · -- Part B: `w ∈ F_full_extra`!
    obtain ⟨hwV, M, T₁, N₁, T₂, hfanM, hMcard, hN1T1, hfan1, hMT2, hT1T2, _, hwM, hwT1, hwT2,
      hMne, hN1ne, hT1_cl, hbranch⟩ := mem_filter.mp hw_ex
    have hT1card : T₁.card = q + 2 := by have := hfanM.2.2.2.2.2.1; omega
    have hT2card : T₂.card = q + 2 := by have := hfan1.2.2.2.2.2.1; omega
    have hM_deg1 : ∀ y ∈ M, (outN D M y).card = 1 :=
      qfree_card_succ_outdeg_one (by omega) (free.mono_set hfanM.1) hMcard (minFan3_sinkFree (by omega) hfanM)
    have hPM : ∀ s, 1 ≤ s →
        setBall2 D M (outN D M w) (s - 1) ⊆ M ∧
        setBall2 D M (outN D M w) (s - 1) ⊆ puncture D V w s ∧
        min (q + 1) ((outN D M w).card + s - 1) ≤ (setBall2 D M (outN D M w) (s - 1)).card := fun s hs1 => by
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
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball; exact hball.resolve_left hxne
    have hT1_punc : ∀ s, 2 ≤ s → T₁ ⊆ puncture D V w s := fun s hs2 t1 ht1 => by
      obtain ⟨m0, hm0⟩ := hMne; obtain ⟨hm0M, hwm0⟩ := mem_outN.mp hm0
      have hm0t1 : D m0 t1 = true := (mem_outN.mp (minFan3_V1_complete_T hfanM reg hm0M (hM_deg1 m0 hm0M) ht1)).2
      have ht1ne : t1 ≠ w := fun he => hwT1 (he ▸ ht1)
      have hball : t1 ∈ ball D V w s :=
        mem_ball.mpr ⟨hfanM.2.1 ht1, 2, hs2, .step (hfanM.1 hm0M) hwm0 (.step (hfanM.2.1 ht1) hm0t1 (.refl t1))⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hball; exact hball.resolve_left ht1ne
    have hB2_disj_M_T1 : ∀ T_sub ⊆ T₂,
        Disjoint (setBall2 D V T_sub (b - 2)) M ∧ Disjoint (setBall2 D V T_sub (b - 2)) T₁ := by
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
      · obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hTV (b - 2) y hyB
        have hyv1 : D y v1_0 = true :=
          (mem_outN.mp (minFan3_V1_complete_T hfanM reg hyM (hM_deg1 y hyM) (hN1T1 hv1_0N))).2
        have hv1t2 : D v1_0 t2 = true :=
          (mem_outN.mp (minFan3_V1_complete_T hfan1 reg hv1_0N hv1_0d1 (hTsub ht2))).2
        exact free y (l + 1 + 1) (by omega) (by omega)
          (.step (hfan1.1 hv1_0N) hyv1 (.step (hfan1.2.1 (hTsub ht2)) hv1t2 wk))
      · obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hTV (b - 2) x hxB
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
          obtain ⟨y, hy⟩ := hexN1; obtain ⟨hyN1, hxy⟩ := mem_outN.mp hy
          exact minFan3_no_short_walk_T_to_N' (by omega) free reg hfan1 (hTsub ht2) hyN1
            (by dsimp only [b] at hl; omega) (wk.snoc (hfan1.1 hyN1) hxy)
    -- Common `V1(N₁)` count for BOTH Branch 1 and Branch 2:
    let V1_N1 := N₁.filter (fun x => (outN D N₁ x).card = 1)
    obtain ⟨hV1_N1_ge, _⟩ : q - 2 ≤ V1_N1.card ∧ (N₁ \ V1_N1).card ≤ 5 := minFan3_V1_card_ge (by omega) free hfan1
    have hV1_N1_sub : V1_N1 ⊆ T₁ ∩ V1Clean D V q := fun x hx => by
      obtain ⟨hxN, hxd1⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨hN1T1 hxN, mem_filter.mpr ⟨hfan1.1 hxN, N₁, T₂, hfan1, hxN, hxd1⟩⟩
    have hN1_Ff_sub : N₁ ⊆ T₁ ∩ F_full D V q := fun x hx =>
      mem_inter.mpr ⟨hN1T1 hx, fanN3_subset_F_full D V q (mem_fanN3 hfan1 hx)⟩
    rcases hbranch with ⟨v₁, hv₁, hv₁d1⟩ | ⟨x₀, hx₀, W, hW_out, hW_M, hW_T1, hW_B, hWk_ge⟩
    · -- Branch B1 (`v₁ ∈ outN D N₁ w`, `d^+_{N₁}(v₁) = 1`, `L' = setLayer2 D V T₂`):
      obtain ⟨hv₁N1, hwv₁⟩ := mem_outN.mp hv₁
      have hv₁_T2 : T₂ ⊆ outN D V v₁ := minFan3_V1_complete_T hfan1 reg hv₁N1 hv₁d1
      set L' := setLayer2 D V T₂
      have hL'1 : (L' 1).card = q + 3 - 1 := by simp only [L', setLayer2]; omega
      have hcl'1 : ∀ z ∈ L' 1, outN D V z ⊆ L' 1 ∪ L' 2 := fun z hz y hy => by
        have h := setLayer2_step D V T₂ 1 le_rfl z hz hy
        rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
      have hL'12 := seedLayer_hL12_q3 (by omega) free reg (by omega : 1 ≤ 3)
        (by simp only [setLayer2]; exact hfan1.2.1)
        (by simp only [setLayer2]; exact sdiff_subset.trans (setBall2_sub hfan1.2.1 1))
        (setLayer2_disj D V T₂ 1 2 le_rfl (by decide) (by decide)) hcl'1 hL'1
      have hfloor' := rootStratQ3_floor_ge_77 (L := L') (shift := 1) (by omega) free reg (by omega)
        (fun i hi1 _ => by
          have h1 : L' i ⊆ (Icc 1 i).biUnion L' := subset_biUnion_of_mem L' (mem_Icc.mpr ⟨hi1, le_rfl⟩)
          rw [biUnion_setLayer2 D V T₂ i hi1] at h1; exact h1.trans (setBall2_sub hfan1.2.1 (i - 1)))
        (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T₂ i j hi1 hj1 hne)
        (fun i hi1 _ => setLayer2_step D V T₂ i hi1) (by omega) hL'12
      set c1' := layerFanDeltaCount D V q 3 L' (b - 1)
      set c1 := 1 + c1'
      have hc1'_le : c1' ≤ b - 2 := layerFanDeltaCount_le_pred D V q 3 L' (b - 1)
      have hc1'_prev : layerFanDeltaCount D V q 3 L' (b - 2) ≤ c1' := layerFanDeltaCount_mono D V q 3 L' (by omega)
      have hB2_punc : ∀ s, 2 ≤ s → s ≤ b → setBall2 D V T₂ (s - 2) ⊆ puncture D V w s := fun s hs2 hsb x hx => by
        obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hfan1.2.1 (s - 2) x hx
        have hv1t2 : D v₁ t2 = true := (mem_outN.mp (hv₁_T2 ht2)).2
        have hxne : x ≠ w := fun he => by
          subst he; exact free v₁ (l + 1 + 1) (by omega) (by omega)
            (.step (hfan1.2.1 ht2) hv1t2 (wk.snoc (hfan1.1 hv₁N1) hwv₁))
        have hxV : x ∈ V := setBall2_sub hfan1.2.1 (s - 2) hx
        have hball : x ∈ ball D V w s :=
          mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfan1.1 hv₁N1) hwv₁ (.step (hfan1.2.1 ht2) hv1t2 wk)⟩
        rw [ball_eq_insert_puncture hwV s, mem_insert] at hball; exact hball.resolve_left hxne
      obtain ⟨hB2_M, hB2_T1⟩ := hB2_disj_M_T1 T₂ Subset.rfl
      have hcomb_card : ∀ s, 2 ≤ s → s ≤ b →
          s + (q + 2) + ((Icc 1 (s - 1)).biUnion L').card ≤ (puncture D V w s).card := fun s hs2 hsb => by
        obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM s (by omega)
        set PM := setBall2 D M (outN D M w) (s - 1)
        rw [biUnion_setLayer2 D V T₂ (s - 1) (by omega), show s - 1 - 1 = s - 2 by omega]
        have hd1 : Disjoint PM T₁ := hfanM.2.2.1.mono_left hPM_M
        have hd2 : Disjoint (PM ∪ T₁) (setBall2 D V T₂ (s - 2)) :=
          disjoint_union_left.mpr ⟨hB2_M.symm.mono hPM_M (setBall2_mono D V T₂ (by omega)),
            hB2_T1.symm.mono Subset.rfl (setBall2_mono D V T₂ (by omega))⟩
        have hc := card_le_card (union_subset (union_subset hPM_p (hT1_punc s hs2)) (hB2_punc s hs2 hsb))
        rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hT1card] at hc
        have hk1 : 1 ≤ (outN D M w).card := card_pos.mpr hMne
        omega
      have hP_b : b * r + (b - 1) - c1 ≤ (puncture D V w b).card := by
        have h1 := hfloor' (b - 1) (by omega) (by omega); have h2 := hcomb_card b (by omega) le_rfl
        have hmul : b * r = (q + 3) * (b - 1) + (q + 3) := by
          dsimp only [r]; rw [Nat.mul_comm, ← Nat.mul_add_one, show b - 1 + 1 = b by omega]
        have hsub_le : 1 + c1' ≤ (q + 3) * (b - 1) := by
          have : 2 * (b - 1) ≤ (q + 3) * (b - 1) := Nat.mul_le_mul_right _ (by omega); omega
        dsimp only [c1, c1'] at h1 ⊢; omega
      have hP_b1 : (b - 1) * r + (b - 2) - c1 ≤ (puncture D V w (b - 1)).card := by
        have h1 := hfloor' (b - 2) (by omega) (by omega); have h2 := hcomb_card (b - 1) (by omega) (by omega)
        rw [show b - 1 - 1 = b - 2 by omega] at h2
        have hmul : (b - 1) * r = (q + 3) * (b - 2) + (q + 3) := by
          dsimp only [r]; rw [Nat.mul_comm, ← Nat.mul_add_one, show b - 2 + 1 = b - 1 by omega]
        have hsub_le : 1 + layerFanDeltaCount D V q 3 L' (b - 2) ≤ (q + 3) * (b - 2) := by
          have : 2 * (b - 2) ≤ (q + 3) * (b - 2) := Nat.mul_le_mul_right _ (by omega); omega
        dsimp only [c1] at *; omega
      obtain ⟨hfc_Ff, hfc_V1⟩ := hfan_counts L' (b - 2) (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T₂ i j hi1 hj1 hne)
      have hFc : ((Icc 1 (b - 2)).filter (fun i => HasMinFanDelta D V q 3 (L' i) (L' (i + 1)))).card = c1' := by
        dsimp only [c1']; unfold layerFanDeltaCount; rw [show b - 1 - 1 = b - 2 by omega]
      rw [hFc] at hfc_Ff hfc_V1
      obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM (b - 1) (by omega)
      set PM := setBall2 D M (outN D M w) (b - 2)
      have hB2_prev : (Icc 1 (b - 2)).biUnion L' ⊆ setBall2 D V T₂ (b - 3) := by
        rw [biUnion_setLayer2 D V T₂ (b - 2) (by omega), show b - 2 - 1 = b - 3 by omega]
      have hFf_tot : (b - 1) + (q + 1) * c1 + (bfs D V w b ∩ F_full D V q).card ≤ (puncture D V w b ∩ F_full D V q).card := by
        set A1 := PM
        set A2 := N₁
        set A3 := ((Icc 1 (b - 2)).biUnion L') ∩ F_full D V q
        set A4 := bfs D V w b ∩ F_full D V q
        have hA1_p : A1 ⊆ puncture D V w (b - 1) := hPM_p
        have hA2_p : A2 ⊆ puncture D V w (b - 1) := hN1T1.trans (hT1_punc (b - 1) (by omega))
        have hA3_p : A3 ⊆ puncture D V w (b - 1) :=
          inter_subset_left.trans (hB2_prev.trans (by
            have h := hB2_punc (b - 1) (by omega) (by omega)
            rwa [show b - 1 - 2 = b - 3 by omega] at h))
        have hA1_Ff : A1 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hpunc_prev_sub (hA1_p hx), fanN3_subset_F_full D V q (mem_fanN3 hfanM (hPM_M hx))⟩
        have hA2_Ff : A2 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hpunc_prev_sub (hA2_p hx), (mem_inter.mp (hN1_Ff_sub hx)).2⟩
        have hA3_Ff : A3 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hpunc_prev_sub (hA3_p hx), (mem_inter.mp hx).2⟩
        have hA4_Ff : A4 ⊆ puncture D V w b ∩ F_full D V q := inter_subset_inter hbfs_sub_punc Subset.rfl
        have hd12 : Disjoint A1 A2 := hfanM.2.2.1.mono hPM_M hN1T1
        have hd12_3 : Disjoint (A1 ∪ A2) A3 := disjoint_union_left.mpr
          ⟨hB2_M.symm.mono hPM_M (inter_subset_left.trans (hB2_prev.trans (setBall2_mono D V T₂ (by omega)))),
           hB2_T1.symm.mono hN1T1 (inter_subset_left.trans (hB2_prev.trans (setBall2_mono D V T₂ (by omega))))⟩
        have hd123_4 : Disjoint (A1 ∪ A2 ∪ A3) A4 :=
          hdj_punc_bfs.mono (union_subset (union_subset hA1_p hA2_p) hA3_p) inter_subset_left
        have hc := card_le_card (union_subset (union_subset (union_subset hA1_Ff hA2_Ff) hA3_Ff) hA4_Ff)
        rw [card_union_of_disjoint hd123_4, card_union_of_disjoint hd12_3, card_union_of_disjoint hd12] at hc
        have hk1 : 1 ≤ (outN D M w).card := card_pos.mpr hMne
        have hN1ge := hfan1.2.2.2.1
        have hmul_c : (q + 1) * c1 = (q + 1) + (q + 1) * c1' := by dsimp only [c1]; ring
        rw [show b - 1 - 1 = b - 2 by omega] at hPM_c
        dsimp only [A1, A2, A3, A4, PM] at *
        rw [hmul_c]; omega
      have hV1_tot : (q - 2) * c1 ≤ (puncture D V w b ∩ V1Clean D V q).card := by
        set B1 := V1_N1
        set B2 := ((Icc 1 (b - 2)).biUnion L') ∩ V1Clean D V q
        have hB1_p : B1 ⊆ puncture D V w b ∩ V1Clean D V q := fun x hx =>
          mem_inter.mpr ⟨hT1_punc b (by omega) (mem_inter.mp (hV1_N1_sub hx)).1, (mem_inter.mp (hV1_N1_sub hx)).2⟩
        have hB2_p : B2 ⊆ puncture D V w b ∩ V1Clean D V q :=
          inter_subset_inter (hB2_prev.trans ((setBall2_mono D V T₂ (by omega)).trans (hB2_punc b (by omega) le_rfl))) Subset.rfl
        have hd : Disjoint B1 B2 :=
          hB2_T1.symm.mono ((filter_subset _ N₁).trans hN1T1) (inter_subset_left.trans (hB2_prev.trans (setBall2_mono D V T₂ (by omega))))
        have hc := card_le_card (union_subset hB1_p hB2_p)
        rw [card_union_of_disjoint hd] at hc
        have hmul_c : (q - 2) * c1 = (q - 2) + (q - 2) * c1' := by dsimp only [c1]; ring
        rw [hmul_c]; omega
      exact ⟨c1, by dsimp only [c1]; omega, hP_b, hP_b1, hFf_tot, hV1_tot⟩
    · -- Branch B2 (`x₀ ∈ outN D N₁ w`, `W`, `T₂' = outN D T₂ x₀`):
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
      have hfloor' := rootStratQ3_floor_ge_77 (L := L') (shift := sh') (by omega) free reg hsh'3
        (fun i hi1 _ => by
          have h1 : L' i ⊆ (Icc 1 i).biUnion L' := subset_biUnion_of_mem L' (mem_Icc.mpr ⟨hi1, le_rfl⟩)
          rw [biUnion_setLayer2 D V T₂' i hi1] at h1; exact h1.trans (setBall2_sub hT2'_V (i - 1)))
        (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T₂' i j hi1 hj1 hne)
        (fun i hi1 _ => setLayer2_step D V T₂' i hi1) (by omega) hL'12
      set c1' := layerFanDeltaCount D V q 3 L' (b - 1)
      set c1 := 1 + c1'
      have hc1'_le : c1' ≤ b - 2 := layerFanDeltaCount_le_pred D V q 3 L' (b - 1)
      have hc1'_prev : layerFanDeltaCount D V q 3 L' (b - 2) ≤ c1' := layerFanDeltaCount_mono D V q 3 L' (by omega)
      have hB2'_punc : ∀ s, 2 ≤ s → s ≤ b → setBall2 D V T₂' (s - 2) ⊆ puncture D V w s := fun s hs2 hsb x hx => by
        obtain ⟨t2, ht2, l, hl, wk⟩ := setBall2_walk hT2'_V (s - 2) x hx
        obtain ⟨ht2T2, hx0t2⟩ := mem_outN.mp ht2
        have hxne : x ≠ w := fun he => by
          subst he; exact free x₀ (l + 1 + 1) (by omega) (by omega)
            (.step (hfan1.2.1 ht2T2) hx0t2 (wk.snoc (hfan1.1 hx₀N1) hwx₀))
        have hxV : x ∈ V := setBall2_sub hT2'_V (s - 2) hx
        have hball : x ∈ ball D V w s :=
          mem_ball.mpr ⟨hxV, l + 2, by omega, .step (hfan1.1 hx₀N1) hwx₀ (.step (hfan1.2.1 ht2T2) hx0t2 wk)⟩
        rw [ball_eq_insert_puncture hwV s, mem_insert] at hball; exact hball.resolve_left hxne
      have hW_punc : ∀ s, 1 ≤ s → W ⊆ puncture D V w s := fun s hs1 x hx => by
        obtain ⟨hxV, hwx⟩ := mem_outN.mp (hW_out hx)
        have hxne : x ≠ w := fun he => loopfree free (by omega) hwV (he ▸ hwx)
        have hball : x ∈ ball D V w s := mem_ball.mpr ⟨hxV, 1, hs1, .step hxV hwx (.refl x)⟩
        rw [ball_eq_insert_puncture hwV s, mem_insert] at hball; exact hball.resolve_left hxne
      obtain ⟨hB2'_M, hB2'_T1⟩ := hB2_disj_M_T1 T₂' hT2'_sub
      have hcomb_sz : ∀ s, b - 1 ≤ s → s ≤ b →
          s * r + (s - 1) - (1 + layerFanDeltaCount D V q 3 L' (s - 1)) ≤ (puncture D V w s).card := fun s hsb hsb1 => by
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
        have hmul : s * r = (q + 3) * (s - 1) + (q + 3) := by
          dsimp only [r]; rw [Nat.mul_comm, ← Nat.mul_add_one, show s - 1 + 1 = s by omega]
        have hfc_le := layerFanDeltaCount_le_pred D V q 3 L' (s - 1)
        have hsub_le : sh' + layerFanDeltaCount D V q 3 L' (s - 1) ≤ (q + 3) * (s - 1) := by
          have : 2 * (s - 1) ≤ (q + 3) * (s - 1) := Nat.mul_le_mul_right _ (by omega); omega
        have hWPM_ge : s + 4 ≤ W.card + PM.card := by dsimp only [b] at hsb hsb1; omega
        omega
      have hP_b : b * r + (b - 1) - c1 ≤ (puncture D V w b).card := hcomb_sz b (by omega) le_rfl
      have hP_b1 : (b - 1) * r + (b - 2) - c1 ≤ (puncture D V w (b - 1)).card := by
        have h := hcomb_sz (b - 1) le_rfl (by omega)
        rw [show b - 1 - 1 = b - 2 by omega] at h
        dsimp only [c1]; omega
      obtain ⟨hfc_Ff, hfc_V1⟩ := hfan_counts L' (b - 2) (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T₂' i j hi1 hj1 hne)
      have hFc : ((Icc 1 (b - 2)).filter (fun i => HasMinFanDelta D V q 3 (L' i) (L' (i + 1)))).card = c1' := by
        dsimp only [c1']; unfold layerFanDeltaCount; rw [show b - 1 - 1 = b - 2 by omega]
      rw [hFc] at hfc_Ff hfc_V1
      obtain ⟨hPM_M, hPM_p, hPM_c⟩ := hPM (b - 1) (by omega)
      set PM := setBall2 D M (outN D M w) (b - 2)
      have hB2'_prev : (Icc 1 (b - 2)).biUnion L' ⊆ setBall2 D V T₂' (b - 3) := by
        rw [biUnion_setLayer2 D V T₂' (b - 2) (by omega), show b - 2 - 1 = b - 3 by omega]
      have hFf_tot : (b - 1) + (q + 1) * c1 + (bfs D V w b ∩ F_full D V q).card ≤ (puncture D V w b ∩ F_full D V q).card := by
        set A1 := PM
        set A2 := N₁
        set A3 := ((Icc 1 (b - 2)).biUnion L') ∩ F_full D V q
        set A4 := bfs D V w b ∩ F_full D V q
        have hA1_p : A1 ⊆ puncture D V w (b - 1) := hPM_p
        have hA2_p : A2 ⊆ puncture D V w (b - 1) := hN1T1.trans (hT1_punc (b - 1) (by omega))
        have hA3_p : A3 ⊆ puncture D V w (b - 1) :=
          inter_subset_left.trans (hB2'_prev.trans (by
            have h := hB2'_punc (b - 1) (by omega) (by omega)
            rwa [show b - 1 - 2 = b - 3 by omega] at h))
        have hA1_Ff : A1 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hpunc_prev_sub (hA1_p hx), fanN3_subset_F_full D V q (mem_fanN3 hfanM (hPM_M hx))⟩
        have hA2_Ff : A2 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hpunc_prev_sub (hA2_p hx), (mem_inter.mp (hN1_Ff_sub hx)).2⟩
        have hA3_Ff : A3 ⊆ puncture D V w b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨hpunc_prev_sub (hA3_p hx), (mem_inter.mp hx).2⟩
        have hA4_Ff : A4 ⊆ puncture D V w b ∩ F_full D V q := inter_subset_inter hbfs_sub_punc Subset.rfl
        have hd12 : Disjoint A1 A2 := hfanM.2.2.1.mono hPM_M hN1T1
        have hd12_3 : Disjoint (A1 ∪ A2) A3 := disjoint_union_left.mpr
          ⟨hB2'_M.symm.mono hPM_M (inter_subset_left.trans (hB2'_prev.trans (setBall2_mono D V T₂' (by omega)))),
           hB2'_T1.symm.mono hN1T1 (inter_subset_left.trans (hB2'_prev.trans (setBall2_mono D V T₂' (by omega))))⟩
        have hd123_4 : Disjoint (A1 ∪ A2 ∪ A3) A4 :=
          hdj_punc_bfs.mono (union_subset (union_subset hA1_p hA2_p) hA3_p) inter_subset_left
        have hc := card_le_card (union_subset (union_subset (union_subset hA1_Ff hA2_Ff) hA3_Ff) hA4_Ff)
        rw [card_union_of_disjoint hd123_4, card_union_of_disjoint hd12_3, card_union_of_disjoint hd12] at hc
        have hk1 : 1 ≤ (outN D M w).card := card_pos.mpr hMne
        have hN1ge := hfan1.2.2.2.1
        have hmul_c : (q + 1) * c1 = (q + 1) + (q + 1) * c1' := by dsimp only [c1]; ring
        rw [show b - 1 - 1 = b - 2 by omega] at hPM_c
        dsimp only [A1, A2, A3, A4, PM] at *
        rw [hmul_c]; omega
      have hV1_tot : (q - 2) * c1 ≤ (puncture D V w b ∩ V1Clean D V q).card := by
        set B1 := V1_N1
        set B2 := ((Icc 1 (b - 2)).biUnion L') ∩ V1Clean D V q
        have hB1_p : B1 ⊆ puncture D V w b ∩ V1Clean D V q := fun x hx =>
          mem_inter.mpr ⟨hT1_punc b (by omega) (mem_inter.mp (hV1_N1_sub hx)).1, (mem_inter.mp (hV1_N1_sub hx)).2⟩
        have hB2_p : B2 ⊆ puncture D V w b ∩ V1Clean D V q :=
          inter_subset_inter (hB2'_prev.trans ((setBall2_mono D V T₂' (by omega)).trans (hB2'_punc b (by omega) le_rfl))) Subset.rfl
        have hd : Disjoint B1 B2 :=
          hB2'_T1.symm.mono ((filter_subset _ N₁).trans hN1T1) (inter_subset_left.trans (hB2'_prev.trans (setBall2_mono D V T₂' (by omega))))
        have hc := card_le_card (union_subset hB1_p hB2_p)
        rw [card_union_of_disjoint hd] at hc
        have hmul_c : (q - 2) * c1 = (q - 2) + (q - 2) * c1' := by dsimp only [c1]; ring
        rw [hmul_c]; omega
      exact ⟨c1, by dsimp only [c1]; omega, hP_b, hP_b1, hFf_tot, hV1_tot⟩


/-! ### 4. Pointwise `L_ψ` Bounds, Mid-Bucket Layer-Locking, & Unconditional Bundle Construction -/

/-- Pure-`ℝ` pointwise `L_ψ` lower bound on `F_full` (`ψ = 1 + eps`) with general `(E_c, E_z)` bonus. -/
private theorem L_psi_Ffull_general_lb {b c1 : ℕ} {P_card Z_val δf E_c E_z : ℝ}
    (hb3000 : 3000 ≤ b) (hc1 : c1 ≤ b - 1)
    (hEc0 : 0 ≤ E_c) (hEc10 : E_c ≤ 10)
    (hEz0 : -1 ≤ E_z) (hEz16 : E_z ≤ 16)
    (hδ0 : 0 ≤ δf) (hδ3 : δf ≤ 3)
    (hP : ((b * (2 * b + 3) : ℕ) : ℝ) + ((b : ℝ) - 1) - (c1 : ℝ) + E_c ≤ P_card)
    (hZ : ((b * (2 * b + 3) : ℕ) : ℝ) + (b : ℝ) + (c1 : ℝ) + 2 * δf + E_c + E_z - 10 / (b : ℝ) ≤ Z_val) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    2 * δf + 2 * E_c + E_z - 2 - 44 / (b : ℝ) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log (1 + eps)) := by
  intro M eps
  change M + ((b : ℝ) - 1) - (c1 : ℝ) + E_c ≤ P_card at hP
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc1R : (c1 : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((c1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  have hlog_eps : Real.log (1 + eps) ≤ eps - eps ^ 2 / (2 * (1 + eps)) :=
    log_one_add_le_quad_even (by dsimp only [eps]; positivity)
  have hMeps : -M * Real.log (1 + eps) ≥ -(2 * (b : ℝ)) - 2 / (b : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_eps hMpos.le
    have hcalc : M * (eps - eps ^ 2 / (2 * (1 + eps))) ≤ 2 * (b : ℝ) + 2 / (b : ℝ) := by
      rw [hMeq]; dsimp only [eps]
      have hd1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
      have hd2 : (0 : ℝ) < (b : ℝ) + 2 := by linarith
      have hid : (b : ℝ) * (2 * (b : ℝ) + 3) * (1 / ((b : ℝ) + 1) - (1 / ((b : ℝ) + 1)) ^ 2 / (2 * (1 + 1 / ((b : ℝ) + 1)))) =
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) / (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [hid, div_le_iff₀ (by positivity)]
      have hdiff : (2 * (b : ℝ) + 2 / (b : ℝ)) * (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) -
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) = 3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by
        field_simp [hbpos.ne']; ring
      have hnn : 0 ≤ 3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by positivity
      linarith
    linarith
  set ΔZ : ℝ := (b : ℝ) + (c1 : ℝ) + 2 * δf + E_c + E_z - 10 / (b : ℝ)
  have hΔZ0 : 0 ≤ ΔZ := by
    dsimp only [ΔZ]
    have : 10 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
    have : (0 : ℝ) ≤ (c1 : ℝ) := Nat.cast_nonneg c1
    linarith
  have hΔZ_ub : ΔZ ≤ 2 * (b : ℝ) + 32 := by
    dsimp only [ΔZ]
    have : 0 ≤ 10 / (b : ℝ) := by positivity
    linarith
  have hZ_ge : M + ΔZ ≤ Z_val := by dsimp only [M, ΔZ]; linarith
  have hlog_Z : ΔZ - (1 + 32 / (b : ℝ)) ≤ M * Real.log (Z_val / M) := by
    have h1 : Real.log (1 + ΔZ / M) ≤ Real.log (Z_val / M) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show 1 + ΔZ / M = (M + ΔZ) / M by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right hZ_ge hMpos.le
    have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / M)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMpos.le
    have hid : M * (ΔZ / M - (ΔZ / M) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * M) := by
      field_simp [hMpos.ne']
    have hquad : ΔZ ^ 2 / (2 * M) ≤ 1 + 32 / (b : ℝ) := by
      rw [div_le_iff₀ (by positivity), hMeq]
      have hsq : ΔZ ^ 2 ≤ (2 * (b : ℝ) + 32) ^ 2 := by nlinarith
      have hdiff : (1 + 32 / (b : ℝ)) * (2 * ((b : ℝ) * (2 * (b : ℝ) + 3))) - (2 * (b : ℝ) + 32) ^ 2 =
          6 * (b : ℝ) - 832 := by field_simp [hbpos.ne']; ring
      linarith
    linarith
  dsimp only [ΔZ] at hlog_Z
  rw [mul_sub]
  rw [neg_mul] at hMeps
  have h44 : 10 / (b : ℝ) + 32 / (b : ℝ) + 2 / (b : ℝ) = 44 / (b : ℝ) := by ring
  linarith

/-- Pure-`ℝ` pointwise `L_ψ` lower bound on `V \ (F_full ∪ F_weak_even)` (`ψ = 1`) with general `(E_c, E_z)` bonus. -/
private theorem L_psi_nonfan_general_lb {b c1 : ℕ} {P_card Z_val δf E_c E_z : ℝ}
    (hb3000 : 3000 ≤ b) (hc1 : c1 ≤ b - 1)
    (hEc0 : 0 ≤ E_c) (hEc10 : E_c ≤ 10)
    (hEz0 : -1 ≤ E_z) (hEz16 : E_z ≤ 16)
    (hδ0 : 0 ≤ δf) (hδ3 : δf ≤ 3)
    (hP : ((b * (2 * b + 3) : ℕ) : ℝ) - (c1 : ℝ) + E_c ≤ P_card)
    (hZ : ((b * (2 * b + 3) : ℕ) : ℝ) + (c1 : ℝ) + 2 * δf + E_c + E_z - 10 / (b : ℝ) ≤ Z_val) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    2 * δf + 2 * E_c + E_z - 1 - 44 / (b : ℝ) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log 1) := by
  intro M
  rw [Real.log_one, sub_zero]
  change M - (c1 : ℝ) + E_c ≤ P_card at hP
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc1R : (c1 : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((c1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  set ΔZ : ℝ := (c1 : ℝ) + 2 * δf + E_c + E_z - 10 / (b : ℝ)
  have hZ_ge : M + ΔZ ≤ Z_val := by dsimp only [M, ΔZ]; linarith
  by_cases hΔ : 0 ≤ ΔZ
  · have hΔZ_ub : ΔZ ≤ (b : ℝ) + 32 := by
      dsimp only [ΔZ]
      have : 0 ≤ 10 / (b : ℝ) := by positivity
      linarith
    have hlog_Z : ΔZ - (1 + 32 / (b : ℝ)) ≤ M * Real.log (Z_val / M) := by
      have h1 : Real.log (1 + ΔZ / M) ≤ Real.log (Z_val / M) := by
        refine Real.log_le_log (by positivity) ?_
        rw [show 1 + ΔZ / M = (M + ΔZ) / M by field_simp [hMpos.ne']]
        exact div_le_div_of_nonneg_right hZ_ge hMpos.le
      have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / M)
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMpos.le
      have hid : M * (ΔZ / M - (ΔZ / M) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * M) := by
        field_simp [hMpos.ne']
      have hquad : ΔZ ^ 2 / (2 * M) ≤ 1 + 32 / (b : ℝ) := by
        rw [div_le_iff₀ (by positivity), hMeq]
        have hsq : ΔZ ^ 2 ≤ ((b : ℝ) + 32) ^ 2 := by nlinarith
        have hdiff : (1 + 32 / (b : ℝ)) * (2 * ((b : ℝ) * (2 * (b : ℝ) + 3))) - ((b : ℝ) + 32) ^ 2 =
            3 * (b : ℝ) ^ 2 + 70 * (b : ℝ) - 832 := by field_simp [hbpos.ne']; ring
        nlinarith
      linarith
    dsimp only [ΔZ] at hlog_Z
    have h44 : 10 / (b : ℝ) + 32 / (b : ℝ) ≤ 44 / (b : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hbpos.le
    linarith
  · push Not at hΔ
    have hΔ_lo : -2 ≤ ΔZ := by
      dsimp only [ΔZ]
      have : 10 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
      have : (0 : ℝ) ≤ (c1 : ℝ) := Nat.cast_nonneg c1
      linarith
    set v : ℝ := (-ΔZ) / M
    have hv0 : 0 ≤ v := by dsimp only [v]; exact div_nonneg (by linarith) hMpos.le
    have hv1 : v < 1 := by dsimp only [v]; rw [div_lt_one hMpos, hMeq]; nlinarith
    have hlog_v := log_one_sub_ge_quad hv0 hv1
    have hsub : 1 - v = (M + ΔZ) / M := by dsimp only [v]; rw [add_div, div_self hMpos.ne', neg_div, sub_neg_eq_add]
    have h1 : Real.log (1 - v) ≤ Real.log (Z_val / M) := by
      rw [hsub]
      refine Real.log_le_log (div_pos (by rw [hMeq]; nlinarith) hMpos)
        (div_le_div_of_nonneg_right hZ_ge hMpos.le)
    have h2 := mul_le_mul_of_nonneg_left (hlog_v.trans h1) hMpos.le
    have hsmall : M * (v ^ 2 / (2 * (1 - v))) ≤ 1 / (b : ℝ) := by
      rw [hsub]; dsimp only [v]
      have hMp : 0 < M + ΔZ := by rw [hMeq]; nlinarith
      rw [show M * (((-ΔZ) / M) ^ 2 / (2 * ((M + ΔZ) / M))) = ΔZ ^ 2 / (2 * (M + ΔZ)) by
        have hsq : ((-ΔZ) / M) ^ 2 = ΔZ ^ 2 / M ^ 2 := by ring
        rw [hsq]; field_simp [hMpos.ne', hMp.ne']]
      rw [div_le_div_iff₀ (by positivity) hbpos, hMeq]
      have : ΔZ ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have hid : M * (-v - v ^ 2 / (2 * (1 - v))) = ΔZ - M * (v ^ 2 / (2 * (1 - v))) := by
      rw [mul_sub]; congr 1
      dsimp only [v]; rw [mul_neg, neg_div, mul_neg, neg_neg, mul_div_cancel₀ _ hMpos.ne']
    rw [hid] at h2
    dsimp only [ΔZ] at h2
    have h44 : 10 / (b : ℝ) + 1 / (b : ℝ) ≤ 44 / (b : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hbpos.le
    linarith

/-- Pure-`ℝ` pointwise `L_ψ` lower bound on `Vmid_fan` (`k_wide ≤ 1`) with `+2 - 48 / b` total bonus! -/
private theorem L_psi_Vmid_fan_bonus_lb {b c1 : ℕ} {P_card Z_val δf u E_c B_z : ℝ}
    (hb3000 : 3000 ≤ b) (hc1 : c1 ≤ b - 1)
    (hδ0 : 0 ≤ δf) (hδ2 : δf ≤ 2)
    (hu0 : 0 ≤ u) (hu_sc : u ≤ min (((b : ℝ) - (c1 : ℝ)) / (b : ℝ)) ((c1 : ℝ) / (b : ℝ)))
    (_hEc0 : 0 ≤ E_c) (_hEc3 : E_c ≤ 3)
    (hBz0 : 0 ≤ B_z) (hBz4 : B_z ≤ 4)
    (hbonus : 2 - 50 / (b : ℝ) ≤ E_c + B_z)
    (hP : ((b * (2 * b + 3) : ℕ) : ℝ) + ((b : ℝ) - 1) - (c1 : ℝ) + E_c ≤ P_card)
    (hZ : ((b * (2 * b + 3) : ℕ) : ℝ) + (b : ℝ) + (c1 : ℝ) + 2 * δf -
      (1 + 13 / (b : ℝ)) * u + B_z - 2 / (b : ℝ) ≤ Z_val) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    2 * δf - 1 / 16 - 75 / (b : ℝ) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log (1 + eps)) := by
  intro M eps
  change M + ((b : ℝ) - 1) - (c1 : ℝ) + E_c ≤ P_card at hP
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc1R : (c1 : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((c1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  set s_c : ℝ := ((b : ℝ) - (c1 : ℝ)) / (b : ℝ)
  have hsc0 : 0 ≤ s_c := by dsimp only [s_c]; exact div_nonneg (by linarith) hbpos.le
  have hsc1 : s_c ≤ 1 := by
    dsimp only [s_c]; rw [div_le_one hbpos]; linarith [Nat.cast_nonneg (α := ℝ) c1]
  have hu_le_sc : u ≤ s_c := hu_sc.trans (min_le_left _ _)
  have hu_le_1sc : u ≤ 1 - s_c := by
    have h1 := hu_sc.trans (min_le_right _ _)
    have hid : 1 - s_c = (c1 : ℝ) / (b : ℝ) := by dsimp only [s_c]; field_simp [hbpos.ne']; ring
    linarith
  have hu_half : u ≤ 1 / 2 := by linarith
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  have hlog_eps : Real.log (1 + eps) ≤ eps - eps ^ 2 / (2 * (1 + eps)) :=
    log_one_add_le_quad_even (by dsimp only [eps]; positivity)
  have hMeps : -M * Real.log (1 + eps) ≥ -(2 * (b : ℝ)) - 2 / (b : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_eps hMpos.le
    have hcalc : M * (eps - eps ^ 2 / (2 * (1 + eps))) ≤ 2 * (b : ℝ) + 2 / (b : ℝ) := by
      rw [hMeq]; dsimp only [eps]
      have hd1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
      have hd2 : (0 : ℝ) < (b : ℝ) + 2 := by linarith
      have hid : (b : ℝ) * (2 * (b : ℝ) + 3) * (1 / ((b : ℝ) + 1) - (1 / ((b : ℝ) + 1)) ^ 2 / (2 * (1 + 1 / ((b : ℝ) + 1)))) =
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) / (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [hid, div_le_iff₀ (by positivity)]
      have hdiff : (2 * (b : ℝ) + 2 / (b : ℝ)) * (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) -
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) = 3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by
        field_simp [hbpos.ne']; ring
      have hnn : 0 ≤ 3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by positivity
      linarith
    linarith
  set ΔZ : ℝ := (b : ℝ) + (c1 : ℝ) + 2 * δf - (1 + 13 / (b : ℝ)) * u + B_z - 2 / (b : ℝ)
  have hΔZ0 : 0 ≤ ΔZ := by
    dsimp only [ΔZ]
    have : (1 + 13 / (b : ℝ)) * u ≤ 1 := by
      have : 13 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
      nlinarith
    have : 2 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
    have : (0 : ℝ) ≤ (c1 : ℝ) := Nat.cast_nonneg c1
    linarith
  have hZ_ge : M + ΔZ ≤ Z_val := by dsimp only [M, ΔZ]; linarith
  have hlog_Z : ΔZ - ((2 - s_c) ^ 2 / 4 + 9 / (b : ℝ)) ≤ M * Real.log (Z_val / M) := by
    have h1 : Real.log (1 + ΔZ / M) ≤ Real.log (Z_val / M) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show 1 + ΔZ / M = (M + ΔZ) / M by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right hZ_ge hMpos.le
    have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / M)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMpos.le
    have hid : M * (ΔZ / M - (ΔZ / M) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * M) := by
      field_simp [hMpos.ne']
    have hΔZ_ub : ΔZ ≤ (2 - s_c) * (b : ℝ) + 8 := by
      dsimp only [ΔZ, s_c]
      have hsc_id : (2 - ((b : ℝ) - (c1 : ℝ)) / (b : ℝ)) * (b : ℝ) = (b : ℝ) + (c1 : ℝ) := by
        field_simp [hbpos.ne']; ring
      rw [hsc_id]
      have : 0 ≤ (1 + 13 / (b : ℝ)) * u := by positivity
      have : 0 ≤ 2 / (b : ℝ) := by positivity
      linarith
    have hquad : ΔZ ^ 2 / (2 * M) ≤ (2 - s_c) ^ 2 / 4 + 9 / (b : ℝ) := by
      rw [div_le_iff₀ (by positivity), hMeq]
      have hsq : ΔZ ^ 2 ≤ ((2 - s_c) * (b : ℝ) + 8) ^ 2 := by nlinarith only [hΔZ0, hΔZ_ub]
      have hdiff : ((2 - s_c) ^ 2 / 4 + 9 / (b : ℝ)) * (2 * ((b : ℝ) * (2 * (b : ℝ) + 3))) -
          ((2 - s_c) * (b : ℝ) + 8) ^ 2 =
          ((3 / 2) * (2 - s_c) ^ 2 - 16 * (2 - s_c) + 36) * (b : ℝ) - 10 := by
        field_simp [hbpos.ne']; ring
      have hq_ge : (10 : ℝ) ≤ (3 / 2) * (2 - s_c) ^ 2 - 16 * (2 - s_c) + 36 := by
        have ht0 : 0 ≤ 2 - s_c := by linarith only [hsc1]
        have ht2 : 2 - s_c ≤ 2 := by linarith only [hsc0]
        nlinarith only [ht0, ht2, sq_nonneg (2 - s_c - 2)]
      nlinarith only [hsq, hdiff, hq_ge, hbR]
    linarith
  -- Key 2-line floor: `-1 / 16 ≤ s_c - s_c ^ 2 / 4 - u` for ALL `s_c ∈ [0, 1]`, `u ≤ min s_c (1 - s_c)`!
  have hsc_min : -(1 / 16 : ℝ) ≤ s_c - s_c ^ 2 / 4 - u := by
    by_cases hs : s_c ≤ 1 / 2
    · nlinarith only [hsc0, hs, hu_le_sc]
    · have hs' : 1 / 2 < s_c := lt_of_not_ge hs
      nlinarith only [hs', hsc1, hu_le_1sc]
  have h13u : (13 / (b : ℝ)) * u ≤ 7 / (b : ℝ) := by
    have : 0 ≤ 1 / (b : ℝ) := by positivity
    have hid1 : (13 / (b : ℝ)) * u = 13 * u * (1 / (b : ℝ)) := by ring
    have hid2 : 7 / (b : ℝ) = 7 * (1 / (b : ℝ)) := by ring
    rw [hid1, hid2]; nlinarith only [hu_half, this]
  have hsc_id : (2 - s_c) ^ 2 / 4 = 1 - s_c + s_c ^ 2 / 4 := by ring
  dsimp only [ΔZ] at hlog_Z
  have hu_exp : (1 + 13 / (b : ℝ)) * u = u + (13 / (b : ℝ)) * u := by ring
  rw [hu_exp] at hlog_Z
  rw [mul_sub]
  rw [neg_mul] at hMeps
  have hdiv75 : 50 / (b : ℝ) + 2 / (b : ℝ) + 9 / (b : ℝ) + 2 / (b : ℝ) + 7 / (b : ℝ) ≤ 75 / (b : ℝ) := by
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hbpos.le
  linarith

/-- Pure-`ℝ` pointwise `L_ψ` lower bound on `Vmid_nonfan` (`k_wide ≤ 1`, `ψ = 1`) with `+2 - 50 / b` total bonus! -/
private theorem L_psi_Vmid_nonfan_bonus_lb {b c1 : ℕ} {P_card Z_val δf u E_c B_z : ℝ}
    (hb3000 : 3000 ≤ b) (hc1 : c1 ≤ b - 1)
    (hδ0 : 0 ≤ δf) (hδ2 : δf ≤ 2)
    (hu0 : 0 ≤ u) (hu_xc : u ≤ min ((c1 : ℝ) / (b : ℝ)) (1 - (c1 : ℝ) / (b : ℝ)))
    (_hEc0 : 0 ≤ E_c) (_hEc3 : E_c ≤ 3)
    (hBz0 : 0 ≤ B_z) (hBz4 : B_z ≤ 4)
    (hbonus : 2 - 50 / (b : ℝ) ≤ E_c + B_z)
    (hP : ((b * (2 * b + 3) : ℕ) : ℝ) - (c1 : ℝ) + E_c ≤ P_card)
    (hZ : ((b * (2 * b + 3) : ℕ) : ℝ) + (c1 : ℝ) + 2 * δf -
      (1 + 13 / (b : ℝ)) * u + B_z - 2 / (b : ℝ) ≤ Z_val) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    2 * δf + 7 / 4 - (5 / 8 + 13 / (b : ℝ)) * u - 75 / (b : ℝ) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log 1) := by
  intro M
  rw [Real.log_one, sub_zero]
  change M - (c1 : ℝ) + E_c ≤ P_card at hP
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc1R : (c1 : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((c1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  set x_c : ℝ := (c1 : ℝ) / (b : ℝ)
  have hxc0 : 0 ≤ x_c := by dsimp only [x_c]; positivity
  have hxc1 : x_c ≤ 1 := by dsimp only [x_c]; rw [div_le_one hbpos]; linarith
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  set ΔZ : ℝ := (c1 : ℝ) + 2 * δf - (1 + 13 / (b : ℝ)) * u + B_z - 2 / (b : ℝ)
  have hZ_ge : M + ΔZ ≤ Z_val := by dsimp only [M, ΔZ]; linarith
  have hconv := (convex_penalty_nonfan hxc0 hxc1 hu0 hu_xc (ρ := 13 / (b : ℝ))).1
  have hlog_lb : ΔZ - (x_c ^ 2 / 4 + 9 / (b : ℝ)) ≤ M * Real.log (Z_val / M) := by
    by_cases hΔ : 0 ≤ ΔZ
    · have h1 : Real.log (1 + ΔZ / M) ≤ Real.log (Z_val / M) := by
        refine Real.log_le_log (by positivity) ?_
        rw [show 1 + ΔZ / M = (M + ΔZ) / M by field_simp [hMpos.ne']]
        exact div_le_div_of_nonneg_right hZ_ge hMpos.le
      have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / M)
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMpos.le
      have hid : M * (ΔZ / M - (ΔZ / M) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * M) := by
        field_simp [hMpos.ne']
      have hΔ_ub : ΔZ ≤ x_c * (b : ℝ) + 8 := by
        dsimp only [ΔZ, x_c]
        have : (c1 : ℝ) / (b : ℝ) * (b : ℝ) = (c1 : ℝ) := div_mul_cancel₀ _ hbpos.ne'
        have : 0 ≤ (1 + 13 / (b : ℝ)) * u := by positivity
        have : 0 ≤ 2 / (b : ℝ) := by positivity
        linarith
      have hquad : ΔZ ^ 2 / (2 * M) ≤ x_c ^ 2 / 4 + 9 / (b : ℝ) := by
        rw [div_le_iff₀ (by positivity), hMeq]
        have hsq : ΔZ ^ 2 ≤ (x_c * (b : ℝ) + 8) ^ 2 := by nlinarith only [hΔ, hΔ_ub]
        have hdiff : (x_c ^ 2 / 4 + 9 / (b : ℝ)) * (2 * ((b : ℝ) * (2 * (b : ℝ) + 3))) -
            (x_c * (b : ℝ) + 8) ^ 2 =
            ((3 / 2) * x_c ^ 2 - 16 * x_c + 36) * (b : ℝ) - 10 := by
          field_simp [hbpos.ne']; ring
        have hq_ge : (20 : ℝ) ≤ (3 / 2) * x_c ^ 2 - 16 * x_c + 36 := by nlinarith only [hxc0, hxc1]
        nlinarith only [hsq, hdiff, hq_ge, hbR]
      linarith
    · push Not at hΔ
      have hu_le1 : u ≤ 1 := (hu_xc.trans (min_le_left _ _)).trans hxc1
      have hΔ_lo : -3 ≤ ΔZ := by
        dsimp only [ΔZ]
        have h13u : (1 + 13 / (b : ℝ)) * u ≤ 2 := by
          have h13le : 13 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith only [hbR]
          nlinarith only [hu0, hu_le1, h13le]
        have h2b : 2 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith only [hbR]
        have hc0 : (0 : ℝ) ≤ (c1 : ℝ) := Nat.cast_nonneg c1
        linarith only [h13u, h2b, hc0, hδ0, hBz0]
      set v : ℝ := (-ΔZ) / M
      have hv0 : 0 ≤ v := by dsimp only [v]; exact div_nonneg (by linarith only [hΔ]) hMpos.le
      have hv1 : v < 1 := by dsimp only [v]; rw [div_lt_one hMpos, hMeq]; nlinarith only [hbR, hΔ_lo]
      have hlog_v := log_one_sub_ge_quad hv0 hv1
      have hsub : 1 - v = (M + ΔZ) / M := by dsimp only [v]; rw [add_div, div_self hMpos.ne', neg_div, sub_neg_eq_add]
      have h1 : Real.log (1 - v) ≤ Real.log (Z_val / M) := by
        rw [hsub]
        refine Real.log_le_log (div_pos (by rw [hMeq]; nlinarith only [hbR, hΔ_lo]) hMpos)
          (div_le_div_of_nonneg_right hZ_ge hMpos.le)
      have h2 := mul_le_mul_of_nonneg_left (hlog_v.trans h1) hMpos.le
      have hsmall : M * (v ^ 2 / (2 * (1 - v))) ≤ 1 / (b : ℝ) := by
        rw [hsub]; dsimp only [v]
        have hMp : 0 < M + ΔZ := by rw [hMeq]; nlinarith only [hbR, hΔ_lo]
        rw [show M * (((-ΔZ) / M) ^ 2 / (2 * ((M + ΔZ) / M))) = ΔZ ^ 2 / (2 * (M + ΔZ)) by
          have hsq : ((-ΔZ) / M) ^ 2 = ΔZ ^ 2 / M ^ 2 := by ring
          rw [hsq]; field_simp [hMpos.ne', hMp.ne']]
        rw [div_le_div_iff₀ (by positivity) hbpos, hMeq]
        have hsq9 : ΔZ ^ 2 ≤ 9 := by nlinarith only [hΔ, hΔ_lo]
        nlinarith only [hsq9, hbR, hΔ_lo]
      have hid : M * (-v - v ^ 2 / (2 * (1 - v))) = ΔZ - M * (v ^ 2 / (2 * (1 - v))) := by
        rw [mul_sub]; congr 1
        dsimp only [v]; rw [mul_neg, neg_div, mul_neg, neg_neg, mul_div_cancel₀ _ hMpos.ne']
      rw [hid] at h2
      have hxc_nn : 0 ≤ x_c ^ 2 / 4 := by positivity
      have h19 : 1 / (b : ℝ) ≤ 9 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
      linarith
  dsimp only [ΔZ] at hlog_lb
  have hdiv75 : 50 / (b : ℝ) + 2 / (b : ℝ) + 9 / (b : ℝ) ≤ 75 / (b : ℝ) := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hbpos.le
  linarith

/-- Pure-`ℝ` pointwise `L_ψ` lower bound on `Vbig` when `4 * b < E_card` (ANY `v ∈ V` with `ψ v ≤ 1 + eps`!). -/
private theorem L_psi_huge_Ecard_lb {b c1 E_c : ℕ} {P_card Z_val ψ_v δf δe : ℝ}
    (hb3000 : 3000 ≤ b) (hc1 : c1 ≤ b - 1) (hEc_big : 4 * b < E_c)
    (hψ_pos : 0 < ψ_v) (hψ_le : ψ_v ≤ 1 + 1 / ((b : ℝ) + 1))
    (hP : ((b * (2 * b + 3) : ℕ) : ℝ) - (c1 : ℝ) + (E_c : ℝ) ≤ P_card)
    (hZ_ge_P : P_card ≤ Z_val)
    (hδf_ub : δf ≤ 1 + ((E_c : ℝ) + 1) / (2 * (b : ℝ) + 3))
    (hδe_ub : δe ≤ ((E_c : ℝ) + 1) / (2 * (b : ℝ) + 3)) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    2 * δf + (1 / 2) * δe + (11 - 130 / (b : ℝ)) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log ψ_v) := by
  intro M
  change M - (c1 : ℝ) + (E_c : ℝ) ≤ P_card at hP
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc1R : (c1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : c1 ≤ b)
  have hEcR : 4 * (b : ℝ) ≤ (E_c : ℝ) := by exact_mod_cast (by omega : 4 * b ≤ E_c)
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  have hP_ge_M : M ≤ P_card := by linarith
  have hlog_Z_nn : 0 ≤ M * Real.log (Z_val / M) := by
    refine mul_nonneg hMpos.le (Real.log_nonneg ?_)
    rw [one_le_div hMpos]; linarith
  have hlog_ψ : M * Real.log ψ_v ≤ 2 * (b : ℝ) + 1 := by
    have h1 : Real.log ψ_v ≤ Real.log (1 + 1 / ((b : ℝ) + 1)) := Real.log_le_log hψ_pos hψ_le
    have h2 : Real.log (1 + 1 / ((b : ℝ) + 1)) ≤ 1 / ((b : ℝ) + 1) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((b : ℝ) + 1))
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hMpos.le
    have h4 : M * (1 / ((b : ℝ) + 1)) ≤ 2 * (b : ℝ) + 1 := by
      rw [hMeq, mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < (b : ℝ) + 1)]
      nlinarith
    linarith
  have hfrac_ub : (5 / 2 : ℝ) * (((E_c : ℝ) + 1) / (2 * (b : ℝ) + 3)) ≤ (E_c : ℝ) / 100 := by
    have hrpos : (0 : ℝ) < 2 * (b : ℝ) + 3 := by linarith
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hbR, hEcR]
  have h130nn : 0 ≤ 130 / (b : ℝ) := by positivity
  rw [mul_sub]
  linarith

open Classical in
/-- **Multi-WideFan11 Extra `F_full ∪ F_weak_even` Vertices (`wideFan11_multi_FW_extra`):**
For ANY layer system `L 1 .. L b` (`6000 ≤ q` even), if `F := (Icc 1 (b - 1)).filter HasMinFanDelta`
and `Wide := (Icc 1 (b - 1)).filter HasWideFan11`, then `F` and `Wide` are DISJOINT, and
`(q + 1) * F.card + (q - 10) * Wide.card ≤ (((Icc 1 (b - 1)).biUnion L) ∩ (F_full ∪ F_weak_even)).card`! -/
theorem wideFan11_multi_FW_extra {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 → 1 ≤ j → j ≤ q / 2 → i ≠ j → Disjoint (L i) (L j))
    (hsize : ∀ i, 1 ≤ i → i ≤ q / 2 - 1 → (L i).card < 2 * q + 5) :
    let b := q / 2
    let F := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))
    let Wide := (Icc 1 (b - 1)).filter (fun i => HasWideFan11 D V q (L i) (L (i + 1)))
    Disjoint F Wide ∧
    (q + 1) * F.card + (q - 10) * Wide.card ≤
      (((Icc 1 (b - 1)).biUnion L) ∩ (F_full D V q ∪ F_weak_even D V q)).card := by
  classical
  intro b F Wide
  have hFW_disj : Disjoint F Wide := disjoint_left.mpr fun i hiF hiW => by
    obtain ⟨hiI, N3, hN3L, hN3fan⟩ := mem_filter.mp hiF
    obtain ⟨_, N11, hN11L, hN11wide⟩ := mem_filter.mp hiW
    have hdj := wideFan11_disjoint_minFan3 hN11wide hN3fan
    have hcu := card_le_card (union_subset hN11L hN3L)
    rw [card_union_of_disjoint hdj] at hcu
    have hsz := hsize i (mem_Icc.mp hiI).1 (mem_Icc.mp hiI).2
    have := hN11wide.2.2.2.1; have := hN3fan.2.2.2.1; omega
  refine ⟨hFW_disj, ?_⟩
  let A := F_full D V q ∪ F_weak_even D V q
  have hdj : Set.PairwiseDisjoint ((F ∪ Wide : Finset ℕ) : Set ℕ) (fun i => L i ∩ A) := fun i hi j hj hne => by
    have hiI : i ∈ Icc 1 (b - 1) := by
      rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).1
    have hjI : j ∈ Icc 1 (b - 1) := by
      rcases mem_union.mp hj with h | h <;> exact (mem_filter.mp h).1
    exact (disj i j (mem_Icc.mp hiI).1 (by have := (mem_Icc.mp hiI).2; omega)
      (mem_Icc.mp hjI).1 (by have := (mem_Icc.mp hjI).2; omega) hne).mono inter_subset_left inter_subset_left
  have hsub : (F ∪ Wide).biUnion (fun i => L i ∩ A) ⊆ ((Icc 1 (b - 1)).biUnion L) ∩ A := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    have hiI : i ∈ Icc 1 (b - 1) := by
      rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).1
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hiI, (mem_inter.mp hxi).1⟩, (mem_inter.mp hxi).2⟩
  have hc := card_le_card hsub
  rw [card_biUnion hdj, sum_union hFW_disj] at hc
  have hF_sum : (q + 1) * F.card ≤ ∑ i ∈ F, (L i ∩ A).card := by
    calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ F, (L i ∩ A).card := sum_le_sum fun i hi => by
          obtain ⟨N3, hN3L, hN3fan⟩ := (mem_filter.mp hi).2
          exact hN3fan.2.2.2.1.trans (card_le_card fun x hx =>
            mem_inter.mpr ⟨hN3L hx, mem_union_left _ (fanN3_subset_F_full D V q (mem_fanN3 hN3fan hx))⟩)
  have hW_sum : (q - 10) * Wide.card ≤ ∑ i ∈ Wide, (L i ∩ A).card := by
    calc (q - 10) * Wide.card = ∑ _i ∈ Wide, (q - 10) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ Wide, (L i ∩ A).card := sum_le_sum fun i hi => by
          obtain ⟨N11, hN11L, hN11wide⟩ := (mem_filter.mp hi).2
          let V1 := N11.filter (fun w => (outN D N11 w).card = 1)
          obtain ⟨hV1ge, _⟩ : q - 10 ≤ V1.card ∧ (N11 \ V1).card ≤ 21 := wideFan11_V1_card_ge (by omega) free hN11wide
          exact hV1ge.trans (card_le_card fun x hx => by
            obtain ⟨hxN, hxd1⟩ := mem_filter.mp hx
            exact mem_inter.mpr ⟨hN11L hxN, wideFan11_V1_mem_F_full_or_F_weak_even hq6000 heven free reg hN11wide hxN hxd1⟩)
  dsimp only [A] at hc hF_sum hW_sum; omega

open Classical in
/-- **Mid-Bucket Layer-Locking (`layer_locking_mid_even`, 25-Line Generalization of `layer_locking_dichotomy`):**
Even when `B 1 .. B b` is a mildly-excess layer system (`E_top ≤ 3 ∧ Wide.card ≤ 3`, NOT necessarily
`V0`!), the existence of ANY `u ∈ V₁(N_t)` (`N_t ⊆ B t`, `IsMinFanDelta N_t (B (t + 1))`) whose own
external layer system `Bu := setLayer2 D V (B (t + 1))` is `V0`-clean (`|Bu s| ∈ {q + 2, q + 3}` and
`hext_nondrop`) LOCKS EVERY SUBSEQUENT LAYER `Bu s = B (t + s)` for ALL `1 ≤ s ≤ b - t`!! -/
theorem layer_locking_mid_even {D : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {q shift t : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3) (hshift : shift ≤ 1)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 → B i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 → 1 ≤ j → j ≤ q / 2 → i ≠ j → Disjoint (B i) (B j))
    (stepL : ∀ i, 1 ≤ i → i ≤ q / 2 - 1 → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B)
    (hpar : ∀ i, 1 ≤ i → i ≤ q / 2 - 1 → ∀ y ∈ B (i + 1), ∃ x ∈ B i, D x y = true)
    (hL1_eq : (B 1).card = q + 3 - shift)
    (hE_le : ((Icc 1 (q / 2)).biUnion B).card -
      ((q + 3) * (q / 2) - shift - layerFanDeltaCount D V q 3 B (q / 2)) ≤ 3)
    (hW_le : ((Icc 1 (q / 2 - 1)).filter (fun i => HasWideFan11 D V q (B i) (B (i + 1)))).card ≤ 3)
    (ht1 : 1 ≤ t) (_htb : t ≤ q / 2 - 1)
    (hBu_sz : ∀ s, 1 ≤ s → s ≤ q / 2 →
      (setLayer2 D V (B (t + 1)) s).card = q + 2 ∨ (setLayer2 D V (B (t + 1)) s).card = q + 3)
    (hBu_nondrop : ∀ s, 1 ≤ s → s ≤ q / 2 - 1 →
      (setLayer2 D V (B (t + 1)) (s + 1)).card = q + 3 →
      (setLayer2 D V (B (t + 1)) s ∩ fanN3 D V q).card ≤ q) :
    ∀ s, 1 ≤ s → s ≤ q / 2 - t → setLayer2 D V (B (t + 1)) s = B (t + s) := by
  classical
  set b := q / 2
  set T₁ := B (t + 1)
  set Bu := setLayer2 D V T₁
  have hcl1 : ∀ z ∈ B 1, outN D V z ⊆ B 1 ∪ B 2 := fun z hz y hy => by
    have h := stepL 1 le_rfl (by dsimp only [b]; omega) z hz hy
    rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
  have hL12 := seedLayer_hL12_q3 (by omega) free reg (by omega : shift ≤ 3)
    (sub 1 le_rfl (by dsimp only [b]; omega)) (sub 2 (by omega) (by dsimp only [b]; omega))
    (disj 1 2 le_rfl (by dsimp only [b]; omega) (by omega) (by dsimp only [b]; omega) (by decide)) hcl1 hL1_eq
  have hfloor := rootStratQ3_floor_even_b (L := B) (shift := shift) (by omega) free reg (by omega)
    sub disj stepL hL1_eq hL12
  obtain ⟨he_le, hB_ge, _, _⟩ :=
    bounded_excess_layer_structure_even (L := B) (q := q) (shift := shift) (b_lim := b)
      hq6000 heven free reg (by omega) (by dsimp only [b]; omega) le_rfl sub disj stepL hL1_eq
      hfloor hE_le hW_le
  have hlock' : ∀ s, s ≤ b - t → ∀ k, 1 ≤ k → k ≤ s → Bu k = B (t + k) := by
    intro s
    induction s with
    | zero => intro _ k hk1 hk0; omega
    | succ s' ih =>
      intro hsle k hk1 hks
      by_cases hlt : k ≤ s'
      · exact ih (by omega) k hk1 hlt
      · have hkeq : k = s' + 1 := by omega
        subst hkeq
        rcases Nat.eq_zero_or_pos s' with rfl | hs'p
        · simp [Bu, setLayer2, T₁]
        · have hprev : Bu s' = B (t + s') := ih (by omega) s' hs'p le_rfl
          have hUsub : setBall2 D V T₁ (s' - 1) ⊆ (Icc 1 (t + s')).biUnion B := by
            rw [← biUnion_setLayer2 D V T₁ s' hs'p]
            intro x hx
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
            have haeq := ih (by omega) a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
            dsimp only [Bu] at haeq; rw [haeq] at hxa
            exact mem_biUnion.mpr ⟨t + a, mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
          -- `B (t + s' + 1) ⊆ Bu (s' + 1)` via parent in `B (t + s') = Bu s'` + disjointness from earlier `B` layers!
          have hsub_layer : B (t + (s' + 1)) ⊆ Bu (s' + 1) := by
            intro y hy
            have hyV : y ∈ V := sub (t + (s' + 1)) (by omega) (by omega) hy
            obtain ⟨x, hxB, hxy⟩ := hpar (t + s') (by omega) (by omega) y (by rwa [show t + s' + 1 = t + (s' + 1) by omega])
            have hxBu : x ∈ Bu s' := hprev.symm ▸ hxB
            have hxBall : x ∈ setBall2 D V T₁ (s' - 1) := by
              rw [← biUnion_setLayer2 D V T₁ s' hs'p]
              exact mem_biUnion.mpr ⟨s', mem_Icc.mpr ⟨hs'p, le_rfl⟩, hxBu⟩
            have hyNotU : y ∉ (Icc 1 (t + s')).biUnion B := fun h => by
              obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp h
              exact disjoint_left.mp (disj (t + (s' + 1)) j (by omega) (by omega) (mem_Icc.mp hj).1
                (by have := (mem_Icc.mp hj).2; omega) (by have := (mem_Icc.mp hj).2; omega)) hy hyj
            have hyNotBall : y ∉ setBall2 D V T₁ (s' - 1) := fun h => hyNotU (hUsub h)
            have hyBallS : y ∈ setBall2 D V T₁ s' := by
              rw [show s' = (s' - 1) + 1 by omega]; unfold setBall2
              exact mem_union_right _ (mem_filter.mpr ⟨hyV, x, hxBall, hxy⟩)
            have hBu_eq : Bu (s' + 1) = setBall2 D V T₁ s' \ setBall2 D V T₁ (s' - 1) := by
              obtain ⟨m, rfl⟩ : ∃ m, s' = m + 1 := ⟨s' - 1, by omega⟩
              rfl
            rw [hBu_eq]
            exact mem_sdiff.mpr ⟨hyBallS, hyNotBall⟩
          have hB_lo : q + 2 ≤ (B (t + (s' + 1))).card := hB_ge (t + (s' + 1)) (by omega) (by omega)
          have hle_card := card_le_card hsub_layer
          rcases hBu_sz (s' + 1) (by omega) (by omega) with hBu2 | hBu3
          · exact (eq_of_subset_of_card_le hsub_layer (by omega)).symm
          · by_cases hB3 : (B (t + (s' + 1))).card = q + 3
            · exact (eq_of_subset_of_card_le hsub_layer (by omega)).symm
            · -- `(B (t + (s' + 1))).card = q + 2`, while `(Bu (s' + 1)).card = q + 3`!
              exfalso
              have hB2 : (B (t + (s' + 1))).card = q + 2 := by omega
              set m := t + s'
              have hms : m + 1 = t + (s' + 1) := by dsimp only [m]; omega
              -- Can `HasMinFanDelta (B m) (B (m + 1))` hold? NO, contradicts `hBu_nondrop`!
              have hnoFan : ¬ HasMinFanDelta D V q 3 (B m) (B (m + 1)) := by
                rintro ⟨N', hN'B, hN'fan⟩
                have hfan_ge : q + 1 ≤ (Bu s' ∩ fanN3 D V q).card := by
                  have hsubN : N' ⊆ Bu s' ∩ fanN3 D V q := fun z hz =>
                    mem_inter.mpr ⟨hprev.symm ▸ hN'B hz, mem_fanN3 hN'fan hz⟩
                  exact hN'fan.2.2.2.1.trans (card_le_card hsubN)
                have hle := hBu_nondrop s' hs'p (by omega) hBu3
                omega
              -- Can `HasWideFan11 (B m) (B (m + 1))` hold? NO, `|B m| = |Bu s'| ≤ q + 3 < q + 4`!
              have hnoWide : ¬ HasWideFan11 D V q (B m) (B (m + 1)) := by
                rintro ⟨N', hN'B, hN'wide⟩
                have hBm_le : (B m).card ≤ q + 3 := by
                  rw [← hprev]; rcases hBu_sz s' hs'p (by omega) with h2 | h3 <;> omega
                have := card_le_card hN'B; have := hN'wide.2.2.2.1; omega
              -- Hence `e (m + 1) < e m` with `¬ HasMinFanDelta` and `¬ HasWideFan11`, contradicting `excess_drop_step_contra_even_6000`!
              set k' := m - 1
              have hk'm : k' + 1 = m := by dsimp only [k', m]; omega
              have hk'm2 : k' + 2 = m + 1 := by omega
              have hdrop : ((Icc 1 (m + 1)).biUnion B).card -
                    ((q + 3) * (m + 1) - shift - layerFanDeltaCount D V q 3 B (m + 1)) <
                  ((Icc 1 m).biUnion B).card -
                    ((q + 3) * m - shift - layerFanDeltaCount D V q 3 B m) := by
                have hfc_eq : layerFanDeltaCount D V q 3 B (m + 1) = layerFanDeltaCount D V q 3 B m :=
                  layerFanDeltaCount_succ_of_not_fan D V q 3 B (by omega) hnoFan
                have hdisj_m : Disjoint ((Icc 1 m).biUnion B) (B (m + 1)) :=
                  disjoint_left.mpr fun z hz1 hz2 => by
                    obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hz1
                    exact disjoint_left.mp (disj j (m + 1) (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
                      (by omega) (by omega) (by have := (mem_Icc.mp hj).2; omega)) hzj hz2
                have hIcc_m : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
                  ext j; simp only [mem_Icc, mem_insert]; omega
                have hcard_m : ((Icc 1 (m + 1)).biUnion B).card = ((Icc 1 m).biUnion B).card + (B (m + 1)).card := by
                  rw [hIcc_m, biUnion_insert, card_union_of_disjoint hdisj_m.symm, Nat.add_comm]
                have hfl_m := hfloor m (by omega) (by omega)
                have hfl_m1 := hfloor (m + 1) (by omega) (by omega)
                have hfc_le : layerFanDeltaCount D V q 3 B m ≤ m - 1 := layerFanDeltaCount_le_pred D V q 3 B m
                have hsub_m : shift + layerFanDeltaCount D V q 3 B m ≤ (q + 3) * m := by
                  have : 2 * m ≤ (q + 3) * m := Nat.mul_le_mul_right m (by omega); omega
                have hmul : (q + 3) * (m + 1) = (q + 3) * m + (q + 3) := by ring
                rw [← hms] at hB2; omega
              have he_m1 : ((Icc 1 (m + 1)).biUnion B).card -
                  ((q + 3) * (m + 1) - shift - layerFanDeltaCount D V q 3 B (m + 1)) ≤ 7 := by
                have h1 : ((Icc 1 (m + 1)).biUnion B).card -
                    ((q + 3) * (m + 1) - shift - layerFanDeltaCount D V q 3 B (m + 1)) ≤
                    (((Icc 1 (q / 2)).biUnion B).card -
                      ((q + 3) * (q / 2) - shift - layerFanDeltaCount D V q 3 B (q / 2))) +
                    (((Icc 1 (q / 2 - 1)).filter (fun i => HasWideFan11 D V q (B i) (B (i + 1)))).filter
                      (fun i => m + 1 ≤ i)).card := he_le (m + 1) (by omega) (by omega)
                have h2 : (((Icc 1 (q / 2 - 1)).filter (fun i => HasWideFan11 D V q (B i) (B (i + 1)))).filter
                      (fun i => m + 1 ≤ i)).card ≤
                    ((Icc 1 (q / 2 - 1)).filter (fun i => HasWideFan11 D V q (B i) (B (i + 1)))).card :=
                  card_le_card (filter_subset _ _)
                have hE_le' : ((Icc 1 (q / 2)).biUnion B).card -
                    ((q + 3) * (q / 2) - shift - layerFanDeltaCount D V q 3 B (q / 2)) ≤ 3 := hE_le
                have hW_le' : ((Icc 1 (q / 2 - 1)).filter (fun i => HasWideFan11 D V q (B i) (B (i + 1)))).card ≤ 3 := hW_le
                omega
              exact excess_drop_step_contra_even_6000 (L := B) (q := q) (shift := shift) (k := k')
                hq6000 heven free reg (by omega) (by dsimp only [k', m]; omega) (by dsimp only [k', m, b] at hsle ⊢; omega)
                (fun i hi1 hik => sub i hi1 (by omega))
                (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
                (fun i hi1 hik => stepL i hi1 (by omega))
                (fun j hj1 hjk => hfloor j hj1 (by omega))
                (by rw [hk'm, hk'm2]; exact hnoFan)
                (by rw [hk'm, hk'm2]; exact hnoWide)
                (by rw [hk'm2]; exact he_m1)
                (by rw [hk'm, hk'm2]; exact hdrop)
  exact fun s hs1 hsle => hlock' (b - t) le_rfl s hs1 hsle

/-- Tight pure-`ℝ` pointwise `L_ψ` lower bound on `VnV1lo` (`v ∈ (F_full \ V1Clean) \ Vbig`):
`δf ≤ 2`, `P ≥ M + (b - 1) - c1`, `Z ≥ M + b + c1 + 2 * δf - 1 - 2 / b` ->
`2 * δf - 3 - 8 / b ≤ L_ψ(v)`! -/
private theorem L_psi_VnV1lo_lb {b c1 : ℕ} {P_card Z_val δf : ℝ}
    (hb3000 : 3000 ≤ b) (hc1 : c1 ≤ b - 1)
    (hδ0 : 0 ≤ δf) (hδ2 : δf ≤ 3 / 2)
    (hP : ((b * (2 * b + 3) : ℕ) : ℝ) + ((b : ℝ) - 1) - (c1 : ℝ) ≤ P_card)
    (hZ : ((b * (2 * b + 3) : ℕ) : ℝ) + (b : ℝ) + (c1 : ℝ) + 2 * δf - 1 - 2 / (b : ℝ) ≤ Z_val) :
    let M : ℝ := ((b * (2 * b + 3) : ℕ) : ℝ)
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    2 * δf - 3 - 8 / (b : ℝ) ≤
      (P_card - M) + M * (Real.log (Z_val / M) - Real.log (1 + eps)) := by
  intro M eps
  change M + ((b : ℝ) - 1) - (c1 : ℝ) ≤ P_card at hP
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hc1R : (c1 : ℝ) ≤ (b : ℝ) - 1 := by
    have : ((c1 : ℕ) : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hc1
    rw [Nat.cast_sub (by omega : 1 ≤ b)] at this; push_cast at this; exact this
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  have hlog_eps : Real.log (1 + eps) ≤ eps - eps ^ 2 / (2 * (1 + eps)) :=
    log_one_add_le_quad_even (by dsimp only [eps]; positivity)
  have hMeps : -M * Real.log (1 + eps) ≥ -(2 * (b : ℝ)) - 2 / (b : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_eps hMpos.le
    have hcalc : M * (eps - eps ^ 2 / (2 * (1 + eps))) ≤ 2 * (b : ℝ) + 2 / (b : ℝ) := by
      rw [hMeq]; dsimp only [eps]
      have hd1 : (0 : ℝ) < (b : ℝ) + 1 := by linarith
      have hd2 : (0 : ℝ) < (b : ℝ) + 2 := by linarith
      have hid : (b : ℝ) * (2 * (b : ℝ) + 3) * (1 / ((b : ℝ) + 1) - (1 / ((b : ℝ) + 1)) ^ 2 / (2 * (1 + 1 / ((b : ℝ) + 1)))) =
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) / (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [hid, div_le_iff₀ (by positivity)]
      have hdiff : (2 * (b : ℝ) + 2 / (b : ℝ)) * (2 * ((b : ℝ) + 1) * ((b : ℝ) + 2)) -
          (b : ℝ) * (2 * (b : ℝ) + 3) * (2 * (b : ℝ) + 3) = 3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by
        field_simp [hbpos.ne']; ring
      have hnn : 0 ≤ 3 * (b : ℝ) + 12 + 8 / (b : ℝ) := by positivity
      linarith
    linarith
  set ΔZ : ℝ := (b : ℝ) + (c1 : ℝ) + 2 * δf - 1 - 2 / (b : ℝ)
  have hΔZ0 : 0 ≤ ΔZ := by
    dsimp only [ΔZ]
    have : 2 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
    have : (0 : ℝ) ≤ (c1 : ℝ) := Nat.cast_nonneg c1
    linarith
  have hΔZ_ub : ΔZ ≤ 2 * (b : ℝ) + 2 := by
    dsimp only [ΔZ]
    have : 0 ≤ 2 / (b : ℝ) := by positivity
    linarith
  have hZ_ge : M + ΔZ ≤ Z_val := by dsimp only [M, ΔZ]; linarith
  have hlog_Z : ΔZ - (1 + 2 / (b : ℝ)) ≤ M * Real.log (Z_val / M) := by
    have h1 : Real.log (1 + ΔZ / M) ≤ Real.log (Z_val / M) := by
      refine Real.log_le_log (by positivity) ?_
      rw [show 1 + ΔZ / M = (M + ΔZ) / M by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right hZ_ge hMpos.le
    have h2 := log_one_add_ge_quad_even (by positivity : 0 ≤ ΔZ / M)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hMpos.le
    have hid : M * (ΔZ / M - (ΔZ / M) ^ 2 / 2) = ΔZ - ΔZ ^ 2 / (2 * M) := by
      field_simp [hMpos.ne']
    have hquad : ΔZ ^ 2 / (2 * M) ≤ 1 + 2 / (b : ℝ) := by
      rw [div_le_iff₀ (by positivity), hMeq]
      have hsq : ΔZ ^ 2 ≤ (2 * (b : ℝ) + 2) ^ 2 := by nlinarith
      have hdiff : (1 + 2 / (b : ℝ)) * (2 * ((b : ℝ) * (2 * (b : ℝ) + 3))) - (2 * (b : ℝ) + 2) ^ 2 =
          6 * (b : ℝ) + 8 := by field_simp [hbpos.ne']; ring
      linarith
    linarith
  dsimp only [ΔZ] at hlog_Z
  rw [mul_sub]
  rw [neg_mul] at hMeps
  have h8b : 2 / (b : ℝ) + 2 / (b : ℝ) + 2 / (b : ℝ) ≤ 8 / (b : ℝ) := by
    rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hbpos.le
  linarith

open Classical in
/-- Separate disjoint `F_full` and `F_full ∪ F_weak_even` witness sets from `F` and `Wide`
(so `F`-vertices keep full weight `eps` while `Wide`-vertices carry `≥ α_w * eps`)! -/
private theorem wideFan11_multi_F_and_W_disj {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 3)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 → 1 ≤ j → j ≤ q / 2 → i ≠ j → Disjoint (L i) (L j)) :
    let b := q / 2
    let S_lim := (Icc 1 (b - 1)).biUnion L
    let F := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (L i) (L (i + 1)))
    let Wide := (Icc 1 (b - 1)).filter (fun i => HasWideFan11 D V q (L i) (L (i + 1)))
    ∃ S_F S_W : Finset ℕ,
      S_F ⊆ S_lim ∩ F_full D V q ∧
      S_W ⊆ S_lim ∩ (F_full D V q ∪ F_weak_even D V q) ∧
      Disjoint S_F S_W ∧
      (q + 1) * F.card ≤ S_F.card ∧
      (q - 10) * Wide.card ≤ S_W.card := by
  classical
  intro b S_lim F Wide
  let N3_of : ℕ → Finset ℕ := fun i =>
    if h : i ∈ F then Classical.choose (mem_filter.mp h).2 else ∅
  have hN3_spec : ∀ i (hi : i ∈ F), N3_of i ⊆ L i ∧ IsMinFanDelta D V q 3 (N3_of i) (L (i + 1)) := by
    intro i hi; dsimp only [N3_of]; rw [dite_eq_left hi]; exact Classical.choose_spec (mem_filter.mp hi).2
  let N11_of : ℕ → Finset ℕ := fun i =>
    if h : i ∈ Wide then Classical.choose (mem_filter.mp h).2 else ∅
  have hN11_spec : ∀ i (hi : i ∈ Wide), N11_of i ⊆ L i ∧ IsWideFan11 D V q (N11_of i) (L (i + 1)) := by
    intro i hi; dsimp only [N11_of]; rw [dite_eq_left hi]; exact Classical.choose_spec (mem_filter.mp hi).2
  let V1_of : ℕ → Finset ℕ := fun i => (N11_of i).filter (fun w => (outN D (N11_of i) w).card = 1)
  let S_F := F.biUnion N3_of
  let S_W := Wide.biUnion V1_of
  have hSF_sub : S_F ⊆ S_lim ∩ F_full D V q := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hN3L, hN3fan⟩ := hN3_spec i hi
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, hN3L hxi⟩,
      fanN3_subset_F_full D V q (mem_fanN3 hN3fan hxi)⟩
  have hSW_sub : S_W ⊆ S_lim ∩ (F_full D V q ∪ F_weak_even D V q) := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hN11L, hN11wide⟩ := hN11_spec i hi
    obtain ⟨hxN, hxd1⟩ := mem_filter.mp hxi
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, hN11L hxN⟩,
      wideFan11_V1_mem_F_full_or_F_weak_even hq6000 heven free reg hN11wide hxN hxd1⟩
  have hSFW_disj : Disjoint S_F S_W := disjoint_left.mpr fun x hxF hxW => by
    obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hxF
    obtain ⟨j, hjW, hxj⟩ := mem_biUnion.mp hxW
    by_cases hij : i = j
    · subst hij
      exact disjoint_left.mp (wideFan11_disjoint_minFan3 (hN11_spec i hjW).2 (hN3_spec i hiF).2)
        (mem_filter.mp hxj).1 hxi
    · exact disjoint_left.mp (disj i j (mem_Icc.mp (mem_filter.mp hiF).1).1
        (by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega)
        (mem_Icc.mp (mem_filter.mp hjW).1).1
        (by have := (mem_Icc.mp (mem_filter.mp hjW).1).2; omega) hij)
        ((hN3_spec i hiF).1 hxi) ((hN11_spec j hjW).1 (mem_filter.mp hxj).1)
  have hdjF : Set.PairwiseDisjoint (F : Set ℕ) N3_of := fun i hi j hj hne =>
    (disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
      (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
      (hN3_spec i hi).1 (hN3_spec j hj).1
  have hdjW : Set.PairwiseDisjoint (Wide : Set ℕ) V1_of := fun i hi j hj hne =>
    (disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
      (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
      ((filter_subset _ _).trans (hN11_spec i hi).1) ((filter_subset _ _).trans (hN11_spec j hj).1)
  have hSF_card : (q + 1) * F.card ≤ S_F.card := by
    rw [card_biUnion hdjF]
    calc (q + 1) * F.card = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ F, (N3_of i).card := sum_le_sum fun i hi => (hN3_spec i hi).2.2.2.2.1
  have hSW_card : (q - 10) * Wide.card ≤ S_W.card := by
    rw [card_biUnion hdjW]
    calc (q - 10) * Wide.card = ∑ _i ∈ Wide, (q - 10) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i ∈ Wide, (V1_of i).card := sum_le_sum fun i hi =>
          (wideFan11_V1_card_ge (by omega) free (hN11_spec i hi).2).1
  exact ⟨S_F, S_W, hSF_sub, hSW_sub, hSFW_disj, hSF_card, hSW_card⟩

/-- Every vertex in `setLayer2 D V T (i + 1)` (`1 ≤ i`) has a parent in `setLayer2 D V T i`. -/
private theorem setLayer2_parent {D : CH.Digraph} {V T : Finset ℕ} {i y : ℕ}
    (hi : 1 ≤ i) (hy : y ∈ setLayer2 D V T (i + 1)) :
    ∃ x ∈ setLayer2 D V T i, D x y = true := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  change y ∈ setBall2 D V T (m + 1) \ setBall2 D V T m at hy
  obtain ⟨hyB, hyNot⟩ := mem_sdiff.mp hy
  unfold setBall2 at hyB
  rcases mem_union.mp hyB with h0 | h1
  · exact (hyNot h0).elim
  · obtain ⟨hyV, x, hxB, hxy⟩ := mem_filter.mp h1
    refine ⟨x, ?_, hxy⟩
    cases m with
    | zero => simpa [setLayer2, setBall2] using hxB
    | succ m' =>
      change x ∈ setBall2 D V T (m' + 1) \ setBall2 D V T m'
      refine mem_sdiff.mpr ⟨hxB, fun hxPrev => hyNot ?_⟩
      unfold setBall2
      exact mem_union_right _ (mem_filter.mpr ⟨hyV, x, hxPrev, hxy⟩)

/-- Parent induction along any layer system `B`: `u ∈ B c` (`1 ≤ a ≤ c ≤ b`) has a walk of length `c - a` from `B a`. -/
private theorem layer_walk_from {D : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {b : ℕ}
    (sub : ∀ i, 1 ≤ i → i ≤ b → B i ⊆ V)
    (hpar : ∀ i, 1 ≤ i → i ≤ b - 1 → ∀ y ∈ B (i + 1), ∃ x ∈ B i, D x y = true) :
    ∀ d, ∀ a, 1 ≤ a → a + d ≤ b → ∀ u ∈ B (a + d), ∃ y ∈ B a, Walk D V y u d := by
  intro d
  induction d with
  | zero =>
    intro a _ _ u hu
    exact ⟨u, hu, .refl u⟩
  | succ d' ih =>
    intro a ha had u hu
    rw [show a + (d' + 1) = (a + d') + 1 by omega] at hu
    obtain ⟨x, hxB, hxu⟩ := hpar (a + d') (by omega) (by omega) u hu
    obtain ⟨y, hyB, wk⟩ := ih a ha (by omega) x hxB
    exact ⟨y, hyB, wk.snoc (sub (a + d' + 1) (by omega) (by omega) hu) hxu⟩

/-- Exact algebraic decomposition of the partition function `Z v = ∑ u ∈ P, ψ u`. -/
private theorem Z_eq_card_plus_tilt {D : CH.Digraph} {V P : Finset ℕ} {q : ℕ} :
    let b := q / 2
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    let αw : ℝ := 1 - 13 / (b : ℝ)
    let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
    ∑ u ∈ P, ψ u =
      (P.card : ℝ) + eps * ((P ∩ F_full D V q).card : ℝ) + αw * eps * ((P ∩ F_weak_even D V q).card : ℝ) := by
  classical
  intro b eps αw ψ
  have hdj := F_full_disjoint_F_weak_even D V q
  have hpt : ∀ u ∈ P, ψ u = 1 + (if u ∈ F_full D V q then eps else 0) +
      (if u ∈ F_weak_even D V q then αw * eps else 0) := fun u _ => by
    dsimp only [ψ]
    by_cases h1 : u ∈ F_full D V q
    · have h2 : u ∉ F_weak_even D V q := disjoint_left.mp hdj h1
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2]; ring
    · by_cases h2 : u ∈ F_weak_even D V q
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have h1 : ∑ u ∈ P, (if u ∈ F_full D V q then eps else 0) = eps * ((P ∩ F_full D V q).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; congr 2
  have h2 : ∑ u ∈ P, (if u ∈ F_weak_even D V q then αw * eps else 0) =
      αw * eps * ((P ∩ F_weak_even D V q).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; congr 2
  rw [h1, h2]

/-- Cast helper: `(a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ)` for all `a, b : ℕ`. -/
private theorem nat_sub_cast_ge_real (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : a ≤ b)
    simp only [Nat.cast_zero]; linarith

/-- Reusable `Z`-function lower bound from `layer_system_fan_profile_even_6000` (cancelling `13 / b * c1` via
`αw * eps * (A + B) + (1 - αw) * eps * A`!): works uniformly for `F0`, `V0 \ F0`, `Vmid_fan`, `Vmid_nonfan`! -/
private theorem Z_ge_of_profile_even {D : CH.Digraph} {V P A_int S_lim A_top : Finset ℕ}
    {q c1 m errB X_F X_FW base_int : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0)
    (hAint_sub : A_int ⊆ P ∩ F_full D V q)
    (hSlim_sub : S_lim ⊆ P)
    (hAtop_sub : A_top ⊆ P ∩ F_full D V q)
    (hdj_is : Disjoint A_int S_lim) (hdj_it : Disjoint A_int A_top) (hdj_st : Disjoint S_lim A_top)
    (hAint_ge : base_int ≤ A_int.card)
    (hA : (q + 2) * c1 - m - min m (c1 - m) - errB + X_F ≤ (S_lim ∩ F_full D V q).card)
    (hAB : (q + 2) * c1 - m - errB + X_FW ≤ (S_lim ∩ (F_full D V q ∪ F_weak_even D V q)).card) :
    let b := q / 2
    let r := q + 3
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    let αw : ℝ := 1 - 13 / (b : ℝ)
    let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
    (P.card : ℝ) + eps * (base_int : ℝ) + 2 * (c1 : ℝ) + 2 * ((A_top.card : ℝ) / (r : ℝ)) -
      (1 + 13 / (b : ℝ)) * ((m : ℝ) / (b : ℝ)) - (errB : ℝ) / (b : ℝ) +
      αw * eps * (X_FW : ℝ) + (13 / (b : ℝ)) * eps * (X_F : ℝ) ≤
      ∑ u ∈ P, ψ u := by
  classical
  intro b r eps αw ψ
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1pos : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by dsimp only [r]; positivity
  have hq_eq : (q : ℝ) = 2 * (b : ℝ) := by dsimp only [b]; exact_mod_cast (by omega : q = 2 * (q / 2))
  have hr_eq : (r : ℝ) = 2 * (b : ℝ) + 3 := by dsimp only [r]; push_cast; linarith
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have hαw_nn : 0 ≤ αw := by
    dsimp only [αw]; rw [sub_nonneg, div_le_one hbpos]; linarith
  rw [Z_eq_card_plus_tilt]
  -- Lower bound `|P ∩ F_full| ≥ base_int + |S_lim ∩ F_full| + |A_top|` and `|P ∩ F_weak_even| ≥ |S_lim ∩ F_weak_even|`:
  have hFf_ge : base_int + (S_lim ∩ F_full D V q).card + A_top.card ≤ (P ∩ F_full D V q).card := by
    have hsub : A_int ∪ (S_lim ∩ F_full D V q) ∪ A_top ⊆ P ∩ F_full D V q :=
      union_subset (union_subset hAint_sub (inter_subset_inter hSlim_sub Subset.rfl)) hAtop_sub
    have hd1 : Disjoint A_int (S_lim ∩ F_full D V q) := hdj_is.mono_right inter_subset_left
    have hd2 : Disjoint (A_int ∪ (S_lim ∩ F_full D V q)) A_top :=
      disjoint_union_left.mpr ⟨hdj_it, hdj_st.mono_left inter_subset_left⟩
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc; omega
  have hFw_ge : (S_lim ∩ F_weak_even D V q).card ≤ (P ∩ F_weak_even D V q).card :=
    card_le_card (inter_subset_inter hSlim_sub Subset.rfl)
  set A_s : ℝ := ((S_lim ∩ F_full D V q).card : ℝ)
  set B_s : ℝ := ((S_lim ∩ F_weak_even D V q).card : ℝ)
  have hAB_eq : ((S_lim ∩ (F_full D V q ∪ F_weak_even D V q)).card : ℝ) = A_s + B_s := by
    rw [inter_union_distrib_left,
      card_union_of_disjoint ((F_full_disjoint_F_weak_even D V q).mono inter_subset_right inter_subset_right)]
    push_cast; rfl
  have hA_R : (2 * (b : ℝ) + 2) * (c1 : ℝ) - (m : ℝ) - ((min m (c1 - m) : ℕ) : ℝ) - (errB : ℝ) + (X_F : ℝ) ≤ A_s := by
    have h1 : (((q + 2) * c1 - m - min m (c1 - m) - errB + X_F : ℕ) : ℝ) ≤ A_s := by dsimp only [A_s]; exact_mod_cast hA
    have h2 := nat_sub_cast_ge_real ((q + 2) * c1 - m - min m (c1 - m)) errB
    have h3 := nat_sub_cast_ge_real ((q + 2) * c1 - m) (min m (c1 - m))
    have h4 := nat_sub_cast_ge_real ((q + 2) * c1) m
    push_cast at h1 h4
    rw [hq_eq] at h4; linarith
  have hAB_R : (2 * (b : ℝ) + 2) * (c1 : ℝ) - (m : ℝ) - (errB : ℝ) + (X_FW : ℝ) ≤ A_s + B_s := by
    rw [← hAB_eq]
    have h1 : (((q + 2) * c1 - m - errB + X_FW : ℕ) : ℝ) ≤ ((S_lim ∩ (F_full D V q ∪ F_weak_even D V q)).card : ℝ) := by
      exact_mod_cast hAB
    have h2 := nat_sub_cast_ge_real ((q + 2) * c1 - m) errB
    have h3 := nat_sub_cast_ge_real ((q + 2) * c1) m
    push_cast at h1 h3
    rw [hq_eq] at h3; linarith
  have hcomb_S : eps * ((2 * (b : ℝ) + 2) * (c1 : ℝ) - (m : ℝ) - (errB : ℝ)) -
      (13 / (b : ℝ)) * eps * ((min m (c1 - m) : ℕ) : ℝ) + αw * eps * (X_FW : ℝ) + (13 / (b : ℝ)) * eps * (X_F : ℝ) ≤
      eps * A_s + αw * eps * B_s := by
    have hrew : eps * A_s + αw * eps * B_s = αw * eps * (A_s + B_s) + (13 / (b : ℝ)) * eps * A_s := by
      dsimp only [αw]; ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left hAB_R (mul_nonneg hαw_nn heps_pos.le)
    have h2 := mul_le_mul_of_nonneg_left hA_R (by positivity : (0 : ℝ) ≤ (13 / (b : ℝ)) * eps)
    have hsum_id : αw * eps * ((2 * (b : ℝ) + 2) * (c1 : ℝ) - (m : ℝ) - (errB : ℝ) + (X_FW : ℝ)) +
        (13 / (b : ℝ)) * eps * ((2 * (b : ℝ) + 2) * (c1 : ℝ) - (m : ℝ) - ((min m (c1 - m) : ℕ) : ℝ) - (errB : ℝ) + (X_F : ℝ)) =
        eps * ((2 * (b : ℝ) + 2) * (c1 : ℝ) - (m : ℝ) - (errB : ℝ)) -
        (13 / (b : ℝ)) * eps * ((min m (c1 - m) : ℕ) : ℝ) + αw * eps * (X_FW : ℝ) + (13 / (b : ℝ)) * eps * (X_F : ℝ) := by
      dsimp only [αw]; ring
    linarith
  have hc1_id : eps * ((2 * (b : ℝ) + 2) * (c1 : ℝ)) = 2 * (c1 : ℝ) := by
    dsimp only [eps]; field_simp [hb1pos.ne']
  have hm_le : eps * (m : ℝ) + (13 / (b : ℝ)) * eps * ((min m (c1 - m) : ℕ) : ℝ) ≤
      (1 + 13 / (b : ℝ)) * ((m : ℝ) / (b : ℝ)) := by
    have hmin_le : ((min m (c1 - m) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.min_le_left m (c1 - m)
    have heps_le : eps ≤ 1 / (b : ℝ) := by
      dsimp only [eps]; exact one_div_le_one_div_of_le hbpos (by linarith)
    have h1 : eps * (m : ℝ) ≤ (m : ℝ) / (b : ℝ) :=
      (mul_le_mul_of_nonneg_right heps_le (Nat.cast_nonneg (α := ℝ) m)).trans_eq (one_div_mul_eq_div _ _)
    have h2 : (13 / (b : ℝ)) * eps * ((min m (c1 - m) : ℕ) : ℝ) ≤ (13 / (b : ℝ)) * ((m : ℝ) / (b : ℝ)) := by
      have h2a := mul_le_mul_of_nonneg_left hmin_le (by positivity : (0 : ℝ) ≤ (13 / (b : ℝ)) * eps)
      have h2b := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 13 / (b : ℝ))
      rw [mul_assoc] at h2a; linarith
    rw [add_mul, one_mul]; linarith
  have herr_le : eps * (errB : ℝ) ≤ (errB : ℝ) / (b : ℝ) := by
    have heps_le : eps ≤ 1 / (b : ℝ) := by
      dsimp only [eps]; exact one_div_le_one_div_of_le hbpos (by linarith)
    exact (mul_le_mul_of_nonneg_right heps_le (Nat.cast_nonneg (α := ℝ) errB)).trans_eq (one_div_mul_eq_div _ _)
  have htop_ge : 2 * ((A_top.card : ℝ) / (r : ℝ)) ≤ eps * (A_top.card : ℝ) := by
    have h1 : 2 / (r : ℝ) ≤ eps := by
      dsimp only [eps]; rw [div_le_div_iff₀ hrpos hb1pos, hr_eq]; linarith
    have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) A_top.card)
    linarith [show (2 / (r : ℝ)) * (A_top.card : ℝ) = 2 * ((A_top.card : ℝ) / (r : ℝ)) by ring]
  have hFf_R : (base_int : ℝ) + A_s + (A_top.card : ℝ) ≤ ((P ∩ F_full D V q).card : ℝ) := by
    dsimp only [A_s]; exact_mod_cast hFf_ge
  have hFw_R : B_s ≤ ((P ∩ F_weak_even D V q).card : ℝ) := by dsimp only [B_s]; exact_mod_cast hFw_ge
  have hmul1 := mul_le_mul_of_nonneg_left hFf_R heps_pos.le
  simp only [mul_add] at hmul1
  have hmul2 := mul_le_mul_of_nonneg_left hFw_R (mul_nonneg hαw_nn heps_pos.le)
  have hdist : eps * ((2 * (b : ℝ) + 2) * (c1 : ℝ) - (m : ℝ) - (errB : ℝ)) =
      eps * ((2 * (b : ℝ) + 2) * (c1 : ℝ)) - eps * (m : ℝ) - eps * (errB : ℝ) := by ring
  rw [hdist, hc1_id] at hcomb_S
  linarith

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Pointwise `Universal Monotone Rank` Bound on `V_good = V0 ∪ Vmid_fan ∪ Vmid_nonfan` (`universal_monotone_rank_pointwise_even`):**
For ANY `v ∈ V` whose canonical external layer system `B` (`shift ≤ 1`, `E_ext ≤ 3`, `Wide.card ≤ 3`,
`N_nd < 8 * b`, `|P_int v| ≤ b + 3`, `Z v ≥ M`) covers `puncture D V v b = P_int v ⊔ (Icc 1 b).biUnion B`:
proves BOTH
1. `q_v ^ 2 / 2 - 10 / b ≤ ∑ u ∈ F0, K v u * s_K u`, AND
2. `GQuarter q_v - 18 / b ≤ ∑ u ∈ F0, K v u * gQuarter (s_K u)`,
where `q_v := ∑ u ∈ F0, K v u * yF u` and `s_K u := ∑ w ∈ V \ F_full, K u w`! -/
private theorem universal_monotone_rank_pointwise_even
    {D : CH.Digraph} {V F0 P_int_v : Finset ℕ} {B : ℕ → Finset ℕ}
    {extB : ℕ → ℕ → Finset ℕ} {P_int : ℕ → Finset ℕ} {q shift v : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0) (free : QFree D V q)
    (reg : ∀ u ∈ V, (outN D V u).card = q + 3) (hshift : shift ≤ 1)
    (hF0_sub : F0 ⊆ V1Clean D V q)
    (hF0_T : ∀ u ∈ F0, ∀ N' T', IsMinFanDelta D V q 3 N' T' → u ∈ N' → (outN D N' u).card = 1 →
      extB u = setLayer2 D V T')
    (hF0_sz : ∀ u ∈ F0, ∀ s, 1 ≤ s → s ≤ q / 2 →
      (extB u s).card = q + 2 ∨ (extB u s).card = q + 3)
    (hF0_nondrop : ∀ u ∈ F0, ∀ s, 1 ≤ s → s ≤ q / 2 - 1 →
      (extB u (s + 1)).card = q + 3 → (extB u s ∩ fanN3 D V q).card ≤ q)
    (hF0_E0 : ∀ u ∈ F0, ((Icc 1 (q / 2)).biUnion (extB u)).card -
      ((q + 3) * (q / 2) - 1 - layerFanDeltaCount D V q 3 (extB u) (q / 2)) = 0)
    (hF0_W0 : ∀ u ∈ F0, ((Icc 1 (q / 2 - 1)).filter
      (fun i => HasWideFan11 D V q (extB u i) (extB u (i + 1)))).card = 0)
    (hF0_punc : ∀ u ∈ F0, Disjoint ((Icc 1 (q / 2)).biUnion (extB u)) (P_int u) ∧
      puncture D V u (q / 2) = ((Icc 1 (q / 2)).biUnion (extB u)) ∪ P_int u ∧
      P_int u ⊆ F_full D V q ∧ (P_int u).card = q / 2)
    (hF0_Zle : ∀ u ∈ F0,
      let b := q / 2
      let eps : ℝ := 1 / ((b : ℝ) + 1)
      let αw : ℝ := 1 - 13 / (b : ℝ)
      let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
      ((b * (q + 3) : ℕ) : ℝ) ≤ (∑ w ∈ puncture D V u b, ψ w) ∧
      (∑ w ∈ puncture D V u b, ψ w) ≤ ((b * (q + 3) : ℕ) : ℝ) + 3 * (b : ℝ) + 2)
    -- Hypotheses on `v`'s layer system `B` (`V0 ∪ Vmid_fan ∪ Vmid_nonfan`):
    (hB_sub : ∀ i, 1 ≤ i → i ≤ q / 2 → B i ⊆ V)
    (hB_disj : ∀ i j, 1 ≤ i → i ≤ q / 2 → 1 ≤ j → j ≤ q / 2 → i ≠ j → Disjoint (B i) (B j))
    (hB_step : ∀ i, 1 ≤ i → i ≤ q / 2 - 1 → ∀ x ∈ B i, outN D V x ⊆ (Icc 1 (i + 1)).biUnion B)
    (hB_par : ∀ i, 1 ≤ i → i ≤ q / 2 - 1 → ∀ y ∈ B (i + 1), ∃ x ∈ B i, D x y = true)
    (hB_L1 : (B 1).card = q + 3 - shift)
    (hB_E3 : ((Icc 1 (q / 2)).biUnion B).card -
      ((q + 3) * (q / 2) - shift - layerFanDeltaCount D V q 3 B (q / 2)) ≤ 3)
    (hB_W3 : ((Icc 1 (q / 2 - 1)).filter (fun i => HasWideFan11 D V q (B i) (B (i + 1)))).card ≤ 3)
    (hB_Nnd : (((Icc 1 (q / 2 - 1)) \ (Icc 1 (q / 2 - 1)).filter
      (fun i => HasMinFanDelta D V q 3 (B i) (B (i + 1)))).biUnion B ∩ F_full D V q).card ≤ 8 * (q / 2))
    (hB_punc : puncture D V v (q / 2) = ((Icc 1 (q / 2)).biUnion B) ∪ P_int_v)
    (hPint_v : P_int_v.card ≤ q / 2 + 3)
    (hZv_ge : let b := q / 2
      let eps : ℝ := 1 / ((b : ℝ) + 1)
      let αw : ℝ := 1 - 13 / (b : ℝ)
      let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
      ((b * (q + 3) : ℕ) : ℝ) ≤ ∑ w ∈ puncture D V v b, ψ w) :
    let b := q / 2
    let r := q + 3
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    let αw : ℝ := 1 - 13 / (b : ℝ)
    let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
    let Z : ℕ → ℝ := fun x => ∑ w ∈ puncture D V x b, ψ w
    let K : ℕ → ℕ → ℝ := fun x w => if w ∈ puncture D V x b then ψ w / Z x else 0
    let yF : ℕ → ℝ := fun u => 1 - ((extB u b ∩ F_full D V q).card : ℝ) / (r : ℝ)
    let s_K : ℕ → ℝ := fun u => ∑ w ∈ V \ F_full D V q, K u w
    let q_v : ℝ := ∑ u ∈ F0, K v u * yF u
    (q_v ^ 2 / 2 - 10 / (b : ℝ) ≤ ∑ u ∈ F0, K v u * s_K u) ∧
    (GQuarter q_v - 18 / (b : ℝ) ≤ ∑ u ∈ F0, K v u * gQuarter (s_K u)) := by
  classical
  intro b r eps αw ψ Z K yF s_K q_v
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1pos : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  have hr_eq_nat : r = 2 * b + 3 := by dsimp only [r, b]; omega
  have hrR : (r : ℝ) = 2 * (b : ℝ) + 3 := by exact_mod_cast hr_eq_nat
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  set M : ℝ := ((b * r : ℕ) : ℝ)
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; rw [hr_eq_nat]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; positivity
  have heps_pos : 0 < eps := by dsimp only [eps]; positivity
  have hαw_nn : 0 ≤ αw := by dsimp only [αw]; rw [sub_nonneg, div_le_one hbpos]; linarith
  have hψ_pos : ∀ w, 0 < ψ w := fun w => by dsimp only [ψ]; split_ifs <;> nlinarith
  have hψ_le : ∀ w, ψ w ≤ 1 + eps := fun w => by
    dsimp only [ψ]; split_ifs
    · exact le_rfl
    · have : αw ≤ 1 := by dsimp only [αw]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 13) hbpos.le]
      nlinarith
    · linarith
  have hZv_pos : 0 < Z v := hMpos.trans_le hZv_ge
  have hK_nn : ∀ x w, 0 < Z x → 0 ≤ K x w := fun x w hZx => by
    dsimp only [K]; split_ifs
    · exact div_nonneg (hψ_pos w).le hZx.le
    · exact le_rfl
  have hK_sum_le1 : ∀ x, 0 < Z x → ∀ S ⊆ V, ∑ w ∈ S, K x w ≤ 1 := fun x hZx S _ => by
    have h1 : ∑ w ∈ S, K x w = ∑ w ∈ S ∩ puncture D V x b, ψ w / Z x := by
      dsimp only [K]; rw [← sum_filter]; rfl
    rw [h1, ← sum_div, div_le_one hZx]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun w _ _ => (hψ_pos w).le
  have hyF_bounds : ∀ u ∈ F0, 0 ≤ yF u ∧ yF u ≤ 1 := fun u hu => by
    dsimp only [yF]
    have hcard : (extB u b ∩ F_full D V q).card ≤ r := by
      have h1 : (extB u b ∩ F_full D V q).card ≤ (extB u b).card := card_le_card inter_subset_left
      rcases hF0_sz u hu b (by omega) le_rfl with h2 | h3 <;> dsimp only [r] <;> omega
    have hR : ((extB u b ∩ F_full D V q).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcard
    exact ⟨by rw [sub_nonneg, div_le_one hrpos]; exact hR, by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (extB u b ∩ F_full D V q).card) hrpos.le]⟩
  have hsK_bounds : ∀ u ∈ F0, 0 ≤ s_K u ∧ s_K u ≤ 1 := fun u hu => by
    have hZu : 0 < Z u := hMpos.trans_le (hF0_Zle u hu).1
    exact ⟨sum_nonneg fun w _ => hK_nn u w hZu, hK_sum_le1 u hZu (V \ F_full D V q) sdiff_subset⟩
  -- Bounded-excess layer structure on `B`:
  have hcl1 : ∀ z ∈ B 1, outN D V z ⊆ B 1 ∪ B 2 := fun z hz y hy => by
    have h := hB_step 1 le_rfl (by omega) z hz hy
    rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
  have hL12 := seedLayer_hL12_q3 (by omega) free reg (by omega : shift ≤ 3)
    (hB_sub 1 le_rfl (by omega)) (hB_sub 2 (by omega) (by omega))
    (hB_disj 1 2 le_rfl (by omega) (by omega) (by omega) (by decide)) hcl1 hB_L1
  have hfloor := rootStratQ3_floor_even_b (L := B) (shift := shift) (by omega) free reg (by omega)
    hB_sub hB_disj hB_step hB_L1 hL12
  obtain ⟨_, _, hB_int, hB_bad_card⟩ :=
    bounded_excess_layer_structure_even (L := B) (q := q) (shift := shift) (b_lim := b)
      hq6000 heven free reg (by omega) (by omega) le_rfl hB_sub hB_disj hB_step hB_L1
      hfloor hB_E3 hB_W3
  set BadIdx := (Icc 2 b).filter (fun i =>
    (B i).card ≠ if HasMinFanDelta D V q 3 (B (i - 1)) (B i) then q + 2 else q + 3)
  have hBad_le9 : BadIdx.card ≤ 9 := by
    dsimp only at hB_bad_card; dsimp only [BadIdx, b] at hB_bad_card hB_E3 hB_W3 ⊢; omega
  have hB_sz_ub : ∀ i, 1 ≤ i → i ≤ b → (B i).card ≤ r + 7 := fun i hi1 hib => by
    have h := hB_int i i hi1 le_rfl hib
    rw [Icc_self, singleton_biUnion, show i + 1 - i = 1 by omega, Nat.mul_one] at h
    dsimp only [r]; omega
  have hB_sz_clean : ∀ i, 1 ≤ i → i ≤ b → i ∉ BadIdx → (B i).card ≤ r := fun i hi1 hib hnot => by
    rcases Nat.eq_or_lt_of_le hi1 with rfl | hi2
    · dsimp only [r]; omega
    · have heq : (B i).card = if HasMinFanDelta D V q 3 (B (i - 1)) (B i) then q + 2 else q + 3 := by
        by_contra hne; exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi2, hib⟩, hne⟩)
      split_ifs at heq <;> dsimp only [r] <;> omega
  -- Define `F`, canonical `N_t` & `V1_t`, `F0_good_t`, `F0_good`, `F0_bad`:
  set F := (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (B i) (B (i + 1)))
  let N_t : ∀ t, t ∈ F → Finset ℕ := fun t ht => Classical.choose (mem_filter.mp ht).2
  have hNt_spec : ∀ t (ht : t ∈ F), N_t t ht ⊆ B t ∧ IsMinFanDelta D V q 3 (N_t t ht) (B (t + 1)) :=
    fun t ht => Classical.choose_spec (mem_filter.mp ht).2
  let V1_t : ℕ → Finset ℕ := fun t =>
    if ht : t ∈ F then (N_t t ht).filter (fun u => (outN D (N_t t ht) u).card = 1) else ∅
  let F0_good_t : ℕ → Finset ℕ := fun t => V1_t t ∩ F0
  set F0_good := F.biUnion F0_good_t
  set F0_bad := (puncture D V v b ∩ F0) \ F0_good
  have hF0_good_sub : F0_good ⊆ puncture D V v b ∩ F0 := fun u hu => by
    obtain ⟨t, ht, hut⟩ := mem_biUnion.mp hu
    obtain ⟨huV1, huF0⟩ := mem_inter.mp hut
    have huBt : u ∈ B t := by
      dsimp only [V1_t] at huV1; rw [dite_eq_left ht] at huV1
      exact (hNt_spec t ht).1 (mem_filter.mp huV1).1
    refine mem_inter.mpr ⟨?_, huF0⟩
    rw [hB_punc]
    exact mem_union_left _ (mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ht).1).1,
      by have := (mem_Icc.mp (mem_filter.mp ht).1).2; omega⟩, huBt⟩)
  -- Bound `F0_bad.card ≤ 16 * b + 71`:
  have hF0_bad_card : F0_bad.card ≤ 16 * b + 71 := by
    have hsub : F0_bad ⊆ P_int_v ∪ B b ∪ F.biUnion (fun t => B t \ V1_t t) ∪
        (((Icc 1 (b - 1)) \ F).biUnion B ∩ F_full D V q) := by
      intro u hu
      obtain ⟨huPF, huNotG⟩ := mem_sdiff.mp hu
      obtain ⟨huP, huF0⟩ := mem_inter.mp huPF
      rw [hB_punc] at huP
      rcases mem_union.mp huP with huB | huInt
      · obtain ⟨t, ht, hut⟩ := mem_biUnion.mp huB
        obtain ⟨ht1, htb⟩ := mem_Icc.mp ht
        by_cases ht_eqb : t = b
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (ht_eqb ▸ hut)))
        · have htI : t ∈ Icc 1 (b - 1) := mem_Icc.mpr ⟨ht1, by omega⟩
          by_cases htF : t ∈ F
          · have huNotV1 : u ∉ V1_t t := fun hV1 =>
              huNotG (mem_biUnion.mpr ⟨t, htF, mem_inter.mpr ⟨hV1, huF0⟩⟩)
            exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨t, htF, mem_sdiff.mpr ⟨hut, huNotV1⟩⟩))
          · exact mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨t, mem_sdiff.mpr ⟨htI, htF⟩, hut⟩,
              V1Clean_subset_F_full D V q (hF0_sub huF0)⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ huInt))
    have hF_diff : (F.biUnion (fun t => B t \ V1_t t)).card ≤ 5 * b + 58 := by
      calc (F.biUnion (fun t => B t \ V1_t t)).card
          ≤ ∑ t ∈ F, (B t \ V1_t t).card := card_biUnion_le
        _ ≤ ∑ t ∈ F, (5 + if t ∈ BadIdx then 7 else 0) := sum_le_sum fun t ht => by
            have htI := mem_Icc.mp (mem_filter.mp ht).1
            have hV1_sub : V1_t t ⊆ B t := by
              dsimp only [V1_t]; rw [dite_eq_left ht]; exact (filter_subset _ _).trans (hNt_spec t ht).1
            have hV1_ge : q - 2 ≤ (V1_t t).card := by
              dsimp only [V1_t]; rw [dite_eq_left ht]
              exact (minFan3_V1_card_ge (by omega) free (hNt_spec t ht).2).1
            have hsd := card_sdiff_add_card_eq_card hV1_sub
            by_cases htB : t ∈ BadIdx
            · rw [ite_eq_left htB]; have := hB_sz_ub t htI.1 (by omega); dsimp only [r] at this; omega
            · rw [ite_eq_right htB]; have := hB_sz_clean t htI.1 (by omega) htB; dsimp only [r] at this; omega
        _ = 5 * F.card + 7 * (F.filter (fun t => t ∈ BadIdx)).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; ring
        _ ≤ 5 * b + 58 := by
            have hF_le : F.card ≤ b - 1 := by
              dsimp only [F]
              exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
            have hFB_le : (F.filter (fun t => t ∈ BadIdx)).card ≤ 9 :=
              (card_le_card fun t ht => (mem_filter.mp ht).2).trans hBad_le9
            omega
    have hBb_le : (B b).card ≤ 2 * b + 10 := by
      have := hB_sz_ub b (by omega) le_rfl; dsimp only [r] at this; omega
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (P_int_v ∪ B b) (F.biUnion (fun t => B t \ V1_t t))
    have h3 := card_union_le P_int_v (B b)
    dsimp only [F, b] at h1 h2 h3 hF_diff hBb_le hB_Nnd hPint_v ⊢; omega
  -- Split `q_v = q_good + q_bad` and bound `q_bad ≤ 802 / (100 * b)`:
  have hqv_eq : q_v = ∑ u ∈ puncture D V v b ∩ F0, K v u * yF u := by
    dsimp only [q_v, K]
    have h1 : ∀ u ∈ F0, (if u ∈ puncture D V v b then ψ u / Z v else 0) * yF u =
        if u ∈ puncture D V v b then (ψ u / Z v) * yF u else 0 := fun u _ => by split_ifs <;> ring
    rw [sum_congr rfl h1, ← sum_filter]
    have hflt : F0.filter (fun u => u ∈ puncture D V v b) = puncture D V v b ∩ F0 := by
      ext u; simp [mem_filter, mem_inter, and_comm]
    rw [hflt]
    refine sum_congr rfl fun u hu => ?_
    rw [ite_eq_left (mem_inter.mp hu).1]
  set q_good : ℝ := ∑ u ∈ F0_good, K v u * yF u
  set q_bad : ℝ := ∑ u ∈ F0_bad, K v u * yF u
  have hqv_split : q_v = q_good + q_bad := by
    rw [hqv_eq]
    have hun : puncture D V v b ∩ F0 = F0_good ∪ F0_bad := (union_sdiff_of_subset hF0_good_sub).symm
    rw [hun, sum_union disjoint_sdiff_self_right]
  have hqgood_nn : 0 ≤ q_good := sum_nonneg fun u hu =>
    mul_nonneg (hK_nn v u hZv_pos) (hyF_bounds u (mem_inter.mp (hF0_good_sub hu)).2).1
  have hqbad_nn : 0 ≤ q_bad := sum_nonneg fun u hu =>
    mul_nonneg (hK_nn v u hZv_pos) (hyF_bounds u (mem_inter.mp (sdiff_subset hu)).2).1
  have hqv_le1 : q_v ≤ 1 := by
    calc q_v ≤ ∑ u ∈ F0, K v u * 1 := sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (hyF_bounds u hu).2 (hK_nn v u hZv_pos)
      _ = ∑ u ∈ F0, K v u := by simp
      _ ≤ 1 := hK_sum_le1 v hZv_pos F0 (hF0_sub.trans ((V1Clean_subset_F_full D V q).trans (F_full_subset D V q)))
  have hqgood_le1 : q_good ≤ 1 := by linarith
  have hqbad_le : q_bad ≤ 802 / (100 * (b : ℝ)) := by
    have h1 : q_bad ≤ ∑ u ∈ F0_bad, (1 + eps) / M := sum_le_sum fun u hu => by
      have huP : u ∈ puncture D V v b := (mem_inter.mp (sdiff_subset hu)).1
      have huF0 : u ∈ F0 := (mem_inter.mp (sdiff_subset hu)).2
      have hKu : K v u ≤ (1 + eps) / M := by
        dsimp only [K]; rw [ite_eq_left huP]
        exact div_le_div₀ (by positivity) (hψ_le u) hMpos hZv_ge
      calc K v u * yF u ≤ K v u * 1 := mul_le_mul_of_nonneg_left (hyF_bounds u huF0).2 (hK_nn v u hZv_pos)
        _ = K v u := mul_one _
        _ ≤ (1 + eps) / M := hKu
    rw [sum_const, nsmul_eq_mul] at h1
    have hcardR : (F0_bad.card : ℝ) ≤ 16 * (b : ℝ) + 71 := by exact_mod_cast hF0_bad_card
    have h2 : (F0_bad.card : ℝ) * ((1 + eps) / M) ≤ (16 * (b : ℝ) + 71) * ((1 + eps) / M) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    have h3 : (16 * (b : ℝ) + 71) * ((1 + eps) / M) ≤ 802 / (100 * (b : ℝ)) := by
      rw [hMeq]; dsimp only [eps]
      rw [show (16 * (b : ℝ) + 71) * ((1 + 1 / ((b : ℝ) + 1)) / ((b : ℝ) * (2 * (b : ℝ) + 3))) =
        (16 * (b : ℝ) + 71) * ((b : ℝ) + 2) / ((b : ℝ) * ((b : ℝ) + 1) * (2 * (b : ℝ) + 3)) by
          field_simp [hbpos.ne', hb1pos.ne']; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hid : 802 * ((b : ℝ) * ((b : ℝ) + 1) * (2 * (b : ℝ) + 3)) -
          (16 * (b : ℝ) + 71) * ((b : ℝ) + 2) * (100 * (b : ℝ)) =
          (b : ℝ) * (4 * (b : ℝ) ^ 2 - 6290 * (b : ℝ) - 11794) := by ring
      have hq : 0 ≤ 4 * (b : ℝ) ^ 2 - 6290 * (b : ℝ) - 11794 := by nlinarith only [hbR]
      nlinarith only [hid, hq, hbpos]
    linarith only [h1, h2, h3]
  -- Sort `F_ne := F.filter (fun t => (F0_good_t t).Nonempty)` in INCREASING order!
  set F_ne := F.filter (fun t => (F0_good_t t).Nonempty)
  set m := F_ne.card
  let emb : Fin m ↪o ℕ := F_ne.orderEmbOfFin rfl
  let t_of : ℕ → ℕ := fun k => if hk : 1 ≤ k ∧ k ≤ m then emb ⟨k - 1, by omega⟩ else 0
  have ht_mem : ∀ k ∈ Icc 1 m, t_of k ∈ F_ne := fun k hk => by
    have hk1 := (mem_Icc.mp hk).1; have hkm := (mem_Icc.mp hk).2
    dsimp only [t_of]; rw [dite_eq_left ⟨hk1, hkm⟩]
    exact Finset.orderEmbOfFin_mem F_ne rfl ⟨k - 1, by omega⟩
  have ht_strictMono : ∀ k₁ ∈ Icc 1 m, ∀ k₂ ∈ Icc 1 m, k₁ < k₂ → t_of k₁ < t_of k₂ := fun k₁ hk₁ k₂ hk₂ hlt => by
    have h1 := mem_Icc.mp hk₁; have h2 := mem_Icc.mp hk₂
    dsimp only [t_of]; rw [dite_eq_left h1, dite_eq_left h2]
    exact emb.strictMono (by simp only [Fin.mk_lt_mk]; omega)
  have ht_inj : Set.InjOn t_of (Icc 1 m : Set ℕ) := fun k₁ hk₁ k₂ hk₂ heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (ht_strictMono k₁ hk₁ k₂ hk₂ hlt)) heq
    · exact (ne_of_gt (ht_strictMono k₂ hk₂ k₁ hk₁ hgt)) heq
  have ht_img : (Icc 1 m).image t_of = F_ne := by
    refine eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; exact ht_mem k hk) ?_
    rw [card_image_of_injOn ht_inj, Nat.card_Icc]; dsimp only [m]; omega
  -- Pick representative `rep k ∈ F0_good_t (t_of k)` for each `k ∈ Icc 1 m`:
  let rep : ℕ → ℕ := fun k =>
    if hk : k ∈ Icc 1 m then Classical.choose (mem_filter.mp (ht_mem k hk)).2 else 0
  have hrep_mem : ∀ k ∈ Icc 1 m, rep k ∈ F0_good_t (t_of k) := fun k hk => by
    dsimp only [rep]; rw [dite_eq_left hk]; exact Classical.choose_spec (mem_filter.mp (ht_mem k hk)).2
  -- Every `u ∈ F0_good_t t` (`t ∈ F`) has `extB u = setLayer2 D V (B (t + 1))`!
  have hext_eq_B : ∀ t ∈ F, ∀ u ∈ F0_good_t t, extB u = setLayer2 D V (B (t + 1)) := fun t ht u hu => by
    obtain ⟨huV1, huF0⟩ := mem_inter.mp hu
    dsimp only [V1_t] at huV1; rw [dite_eq_left ht] at huV1
    obtain ⟨huNt, hud1⟩ := mem_filter.mp huV1
    exact hF0_T u huF0 (N_t t ht) (B (t + 1)) (hNt_spec t ht).2 huNt hud1
  -- Hence `yF u` and `s_K u` are CONSTANT on `F0_good_t (t_of k)`!
  have hyF_const : ∀ k ∈ Icc 1 m, ∀ u ∈ F0_good_t (t_of k), yF u = yF (rep k) := fun k hk u hu => by
    have htF : t_of k ∈ F := (mem_filter.mp (ht_mem k hk)).1
    dsimp only [yF]
    rw [hext_eq_B (t_of k) htF u hu, hext_eq_B (t_of k) htF (rep k) (hrep_mem k hk)]
  have hsK_const : ∀ k ∈ Icc 1 m, ∀ u ∈ F0_good_t (t_of k), s_K u = s_K (rep k) := fun k hk u hu => by
    have htF : t_of k ∈ F := (mem_filter.mp (ht_mem k hk)).1
    have huF0 : u ∈ F0 := (mem_inter.mp hu).2
    have hrF0 : rep k ∈ F0 := (mem_inter.mp (hrep_mem k hk)).2
    have hext_u : extB u = extB (rep k) := by
      rw [hext_eq_B (t_of k) htF u hu, hext_eq_B (t_of k) htF (rep k) (hrep_mem k hk)]
    obtain ⟨hdj_u, hpunc_u, hPint_u_Ff, hPint_u_card⟩ := hF0_punc u huF0
    obtain ⟨hdj_r, hpunc_r, hPint_r_Ff, hPint_r_card⟩ := hF0_punc (rep k) hrF0
    have hZu_eq : Z u = Z (rep k) := by
      dsimp only [Z]
      rw [hpunc_u, hpunc_r, sum_union hdj_u, sum_union hdj_r, hext_u]
      have hsum_int : ∀ (S : Finset ℕ), S ⊆ F_full D V q → ∑ w ∈ S, ψ w = (S.card : ℝ) * (1 + eps) := fun S hS => by
        have hrew : ∀ w ∈ S, ψ w = 1 + eps := fun w hw => by dsimp only [ψ]; rw [ite_eq_left (hS hw)]
        rw [sum_congr rfl hrew, sum_const, nsmul_eq_mul]
      rw [hsum_int (P_int u) hPint_u_Ff, hsum_int (P_int (rep k)) hPint_r_Ff, hPint_u_card, hPint_r_card]
    dsimp only [s_K, K]
    refine sum_congr rfl fun w hw => ?_
    have hwNotF : w ∉ F_full D V q := (mem_sdiff.mp hw).2
    have hmem_iff : w ∈ puncture D V u b ↔ w ∈ puncture D V (rep k) b := by
      rw [hpunc_u, hpunc_r, mem_union, mem_union, hext_u]
      exact ⟨fun h => Or.inl (h.resolve_right fun hI => hwNotF (hPint_u_Ff hI)),
             fun h => Or.inl (h.resolve_right fun hI => hwNotF (hPint_r_Ff hI))⟩
    rw [hZu_eq]; by_cases hwm : w ∈ puncture D V (rep k) b
    · rw [ite_eq_left (hmem_iff.mpr hwm), ite_eq_left hwm]
    · rw [ite_eq_right (fun h => hwm (hmem_iff.mp h)), ite_eq_right hwm]
  -- **CORE LAYER-LOCKING CHAIN:** For every `1 ≤ j ≤ k ≤ m`, `extB (rep j) b = extB (rep k) (b - (t_of k - t_of j))`!
  have hlock_chain : ∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j ≤ k →
      extB (rep j) b = extB (rep k) (b - (t_of k - t_of j)) := by
    intro j hj k hk hjk
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have htj_F : t_of j ∈ F := (mem_filter.mp (ht_mem j hj)).1
      have htk_F : t_of k ∈ F := (mem_filter.mp (ht_mem k hk)).1
      have htj_I := mem_Icc.mp (mem_filter.mp htj_F).1
      have htk_I := mem_Icc.mp (mem_filter.mp htk_F).1
      have ht_lt : t_of j < t_of k := ht_strictMono j hj k hk hlt
      have hrj_F0 : rep j ∈ F0 := (mem_inter.mp (hrep_mem j hj)).2
      have hrk_F0 : rep k ∈ F0 := (mem_inter.mp (hrep_mem k hk)).2
      have hlock_j := layer_locking_mid_even (B := B) (q := q) (shift := shift) (t := t_of j)
        hq6000 heven free reg hshift hB_sub hB_disj hB_step hB_par hB_L1 hB_E3 hB_W3
        htj_I.1 htj_I.2
        (fun s hs1 hsb => by
          have := hF0_sz (rep j) hrj_F0 s hs1 hsb
          rwa [hext_eq_B (t_of j) htj_F (rep j) (hrep_mem j hj)] at this)
        (fun s hs1 hsb h3 => by
          have := hF0_nondrop (rep j) hrj_F0 s hs1 hsb
          rw [hext_eq_B (t_of j) htj_F (rep j) (hrep_mem j hj)] at this
          exact this h3)
      have hstep_jk : extB (rep j) (t_of k - t_of j + 1) = B (t_of k + 1) := by
        rw [hext_eq_B (t_of j) htj_F (rep j) (hrep_mem j hj)]
        have h := hlock_j (t_of k - t_of j + 1) (by omega) (by dsimp only [b] at htk_I ⊢; omega)
        rwa [show t_of j + (t_of k - t_of j + 1) = t_of k + 1 by omega] at h
      -- Now apply `layer_locking_mid_even` to `extB (rep j)` itself (`E_ext = 0, Wide = ∅`)!
      have hT_j_V : B (t_of j + 1) ⊆ V := hB_sub (t_of j + 1) (by omega) (by dsimp only [b] at htj_I ⊢; omega)
      have hT_j_card : (B (t_of j + 1)).card = q + 2 := by
        have := (hNt_spec (t_of j) htj_F).2.2.2.2.2.2.1; omega
      have hextj_eq := hext_eq_B (t_of j) htj_F (rep j) (hrep_mem j hj)
      have hlock_jk := layer_locking_mid_even (B := extB (rep j)) (q := q) (shift := 1) (t := t_of k - t_of j)
        hq6000 heven free reg le_rfl
        (fun i hi1 hib => by
          rw [hextj_eq]
          have h1 : setLayer2 D V (B (t_of j + 1)) i ⊆ (Icc 1 i).biUnion (setLayer2 D V (B (t_of j + 1))) :=
            subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi1, le_rfl⟩)
          rw [biUnion_setLayer2 D V (B (t_of j + 1)) i hi1] at h1
          exact h1.trans (setBall2_sub hT_j_V (i - 1)))
        (fun i₁ i₂ hi1 _ hi2 _ hne => by rw [hextj_eq]; exact setLayer2_disj D V (B (t_of j + 1)) i₁ i₂ hi1 hi2 hne)
        (fun i hi1 _ => by rw [hextj_eq]; exact setLayer2_step D V (B (t_of j + 1)) i hi1)
        (fun i hi1 _ y hy => by rw [hextj_eq] at hy ⊢; exact setLayer2_parent hi1 hy)
        (by rw [hextj_eq]; simp only [setLayer2]; omega)
        (by have := hF0_E0 (rep j) hrj_F0; omega)
        (by have := hF0_W0 (rep j) hrj_F0; omega)
        (by omega) (by dsimp only [b] at htj_I htk_I ⊢; omega)
        (fun s hs1 hsb => by
          rw [hstep_jk]
          have := hF0_sz (rep k) hrk_F0 s hs1 hsb
          rwa [hext_eq_B (t_of k) htk_F (rep k) (hrep_mem k hk)] at this)
        (fun s hs1 hsb h3 => by
          rw [hstep_jk] at h3 ⊢
          have := hF0_nondrop (rep k) hrk_F0 s hs1 hsb
          rw [hext_eq_B (t_of k) htk_F (rep k) (hrep_mem k hk)] at this
          exact this h3)
      have hfinal := hlock_jk (b - (t_of k - t_of j)) (by dsimp only [b] at htj_I htk_I ⊢; omega) le_rfl
      rw [hstep_jk, ← hext_eq_B (t_of k) htk_F (rep k) (hrep_mem k hk),
        show t_of k - t_of j + (b - (t_of k - t_of j)) = b by dsimp only [b] at htj_I htk_I ⊢; omega] at hfinal
      exact hfinal.symm
  -- Define sequences `w_seq, a_seq, s_seq, s_seq'` on `Icc 1 m` and apply `universal_monotone_rank_finite`!
  let w_seq : ℕ → ℝ := fun k => ∑ u ∈ F0_good_t (t_of k), K v u
  let a_seq : ℕ → ℝ := fun k => w_seq k * yF (rep k)
  let s_seq : ℕ → ℝ := fun k => s_K (rep k)
  set δ_add : ℝ := 55 / (100 * (b : ℝ))
  let s_seq' : ℕ → ℝ := fun k => min 1 (s_seq k + δ_add)
  set ε_rank : ℝ := 26 / (10 * (b : ℝ))
  have hdisj_Fg : Set.PairwiseDisjoint (F_ne : Set ℕ) F0_good_t := fun t₁ ht₁ t₂ ht₂ hne => by
    have h1 := mem_Icc.mp (mem_filter.mp (mem_filter.mp ht₁).1).1
    have h2 := mem_Icc.mp (mem_filter.mp (mem_filter.mp ht₂).1).1
    refine (hB_disj t₁ t₂ h1.1 (by omega) h2.1 (by omega) hne).mono ?_ ?_
    · exact inter_subset_left.trans (by
        dsimp only [V1_t]; rw [dite_eq_left (mem_filter.mp ht₁).1]
        exact (filter_subset _ (N_t t₁ (mem_filter.mp ht₁).1)).trans (hNt_spec t₁ (mem_filter.mp ht₁).1).1)
    · exact inter_subset_left.trans (by
        dsimp only [V1_t]; rw [dite_eq_left (mem_filter.mp ht₂).1]
        exact (filter_subset _ (N_t t₂ (mem_filter.mp ht₂).1)).trans (hNt_spec t₂ (mem_filter.mp ht₂).1).1)
  have hFg_eq_Fne : F0_good = F_ne.biUnion F0_good_t := by
    ext u; simp only [F0_good, F_ne, mem_biUnion, mem_filter]
    exact ⟨fun ⟨t, ht, hu⟩ => ⟨t, ⟨ht, ⟨u, hu⟩⟩, hu⟩, fun ⟨t, ⟨ht, _⟩, hu⟩ => ⟨t, ht, hu⟩⟩
  have hsum_good_f : ∀ (g : ℕ → ℝ),
      ∑ u ∈ F0_good, g u = ∑ k ∈ Icc 1 m, ∑ u ∈ F0_good_t (t_of k), g u := fun g => by
    rw [hFg_eq_Fne, sum_biUnion hdisj_Fg, ← ht_img, sum_image ht_inj]
  have hqgood_eq : q_good = ∑ k ∈ Icc 1 m, a_seq k := by
    dsimp only [q_good]; rw [hsum_good_f]
    refine sum_congr rfl fun k hk => ?_
    dsimp only [a_seq, w_seq]; rw [sum_mul]
    exact sum_congr rfl fun u hu => by rw [hyF_const k hk u hu]
  have hdom : ∀ k ∈ Icc 1 m, (∑ j ∈ Icc 1 k, a_seq j) / (1 + ε_rank) ≤ s_seq' k := by
    intro k hk
    have hkm := (mem_Icc.mp hk).2
    have hrk_F0 : rep k ∈ F0 := (mem_inter.mp (hrep_mem k hk)).2
    have htk_F : t_of k ∈ F := (mem_filter.mp (ht_mem k hk)).1
    have htk_I := mem_Icc.mp (mem_filter.mp htk_F).1
    -- Lower bound `(puncture D V (rep k) b \ F_full).card ≥ ∑ j ∈ Icc 1 k, (extB (rep j) b \ F_full).card`:
    have hdisj_layers : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) (fun j => extB (rep j) b \ F_full D V q) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have hj₁m : j₁ ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hj₁).1, (mem_Icc.mp hj₁).2.trans hkm⟩
      have hj₂m : j₂ ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hj₂).1, (mem_Icc.mp hj₂).2.trans hkm⟩
      dsimp only [Function.onFun]
      rw [hlock_chain j₁ hj₁m k hk (mem_Icc.mp hj₁).2, hlock_chain j₂ hj₂m k hk (mem_Icc.mp hj₂).2,
        hext_eq_B (t_of k) htk_F (rep k) (hrep_mem k hk)]
      have ht1_I := mem_Icc.mp (mem_filter.mp (mem_filter.mp (ht_mem j₁ hj₁m)).1).1
      have ht2_I := mem_Icc.mp (mem_filter.mp (mem_filter.mp (ht_mem j₂ hj₂m)).1).1
      have ht_ne : t_of j₁ ≠ t_of j₂ := fun h => hne (ht_inj hj₁m hj₂m h)
      have ht1_le : t_of j₁ ≤ t_of k := by
        rcases eq_or_lt_of_le (mem_Icc.mp hj₁).2 with rfl | hlt
        · exact le_rfl
        · exact (ht_strictMono j₁ hj₁m k hk hlt).le
      have ht2_le : t_of j₂ ≤ t_of k := by
        rcases eq_or_lt_of_le (mem_Icc.mp hj₂).2 with rfl | hlt
        · exact le_rfl
        · exact (ht_strictMono j₂ hj₂m k hk hlt).le
      exact (setLayer2_disj D V (B (t_of k + 1)) (b - (t_of k - t_of j₁)) (b - (t_of k - t_of j₂))
        (by dsimp only [b] at ht1_I htk_I ⊢; omega) (by dsimp only [b] at ht2_I htk_I ⊢; omega)
        (by dsimp only [b] at ht1_I ht2_I htk_I ⊢; omega)).mono sdiff_subset sdiff_subset
    have hsub_sdiff : (Icc 1 k).biUnion (fun j => extB (rep j) b \ F_full D V q) ⊆
        puncture D V (rep k) b \ F_full D V q := fun x hx => by
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      have hjm : j ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hkm⟩
      rw [hlock_chain j hjm k hk (mem_Icc.mp hj).2] at hxj
      obtain ⟨hxL, hxNotF⟩ := mem_sdiff.mp hxj
      have ht_le : t_of j ≤ t_of k := by
        rcases eq_or_lt_of_le (mem_Icc.mp hj).2 with rfl | hlt
        · exact le_rfl
        · exact (ht_strictMono j hjm k hk hlt).le
      have htj_I := mem_Icc.mp (mem_filter.mp (mem_filter.mp (ht_mem j hjm)).1).1
      refine mem_sdiff.mpr ⟨?_, hxNotF⟩
      rw [(hF0_punc (rep k) hrk_F0).2.1]
      exact mem_union_left _ (mem_biUnion.mpr ⟨b - (t_of k - t_of j),
        mem_Icc.mpr ⟨by dsimp only [b] at htj_I htk_I ⊢; omega, Nat.sub_le _ _⟩, hxL⟩)
    set Y : ℝ := ∑ j ∈ Icc 1 k, yF (rep j)
    have hcard_sdiff : (r : ℝ) * Y - (b : ℝ) ≤ ((puncture D V (rep k) b \ F_full D V q).card : ℝ) := by
      have hc := card_le_card hsub_sdiff
      rw [card_biUnion hdisj_layers] at hc
      have hpt : ∀ j ∈ Icc 1 k, (r : ℝ) * yF (rep j) - 1 ≤ ((extB (rep j) b \ F_full D V q).card : ℝ) := fun j hj => by
        have hjm : j ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hkm⟩
        have hrj_F0 : rep j ∈ F0 := (mem_inter.mp (hrep_mem j hjm)).2
        have hsz : q + 2 ≤ (extB (rep j) b).card := by
          rcases hF0_sz (rep j) hrj_F0 b (by omega) le_rfl with h2 | h3 <;> omega
        have hsd := card_sdiff_add_card_inter (extB (rep j) b) (F_full D V q)
        have hR : (r : ℝ) - 1 - ((extB (rep j) b ∩ F_full D V q).card : ℝ) ≤
            ((extB (rep j) b \ F_full D V q).card : ℝ) := by
          have : r - 1 ≤ (extB (rep j) b \ F_full D V q).card + (extB (rep j) b ∩ F_full D V q).card := by
            dsimp only [r]; omega
          have hZ : ((r - 1 : ℕ) : ℝ) ≤ ((extB (rep j) b \ F_full D V q).card : ℝ) +
              ((extB (rep j) b ∩ F_full D V q).card : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by dsimp only [r]; omega)] at hZ; push_cast at hZ; linarith
        have hid : (r : ℝ) * yF (rep j) - 1 = (r : ℝ) - 1 - ((extB (rep j) b ∩ F_full D V q).card : ℝ) := by
          dsimp only [yF]; field_simp [hrpos.ne']; ring
        linarith
      have hs := sum_le_sum hpt
      rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hs
      have hk_le_b : (k : ℝ) ≤ (b : ℝ) := by
        have hm_le : m ≤ b - 1 := by
          dsimp only [m, F_ne, F]
          exact ((card_le_card (filter_subset _ _)).trans (card_le_card (filter_subset _ _))).trans
            (by rw [Nat.card_Icc]; omega)
        exact_mod_cast (by omega : k ≤ b)
      have hcR : (∑ j ∈ Icc 1 k, ((extB (rep j) b \ F_full D V q).card : ℝ)) ≤
          ((puncture D V (rep k) b \ F_full D V q).card : ℝ) := by exact_mod_cast hc
      have hcard_k : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by rw [show k + 1 - 1 = k by omega]
      rw [hcard_k] at hs; linarith
    -- Express `s_seq k = (puncture D V (rep k) b \ F_full).card / Z (rep k)` (since `ψ = 1` on `V \ F_full`? Wait: `ψ ≥ 1` ALWAYS!):
    have hsk_ge : ((puncture D V (rep k) b \ F_full D V q).card : ℝ) / (M + 3 * (b : ℝ) + 2) ≤ s_seq k := by
      have hsub_s : puncture D V (rep k) b \ F_full D V q ⊆ V \ F_full D V q :=
        sdiff_subset_sdiff (puncture_sub (F_full_subset D V q (V1Clean_subset_F_full D V q (hF0_sub hrk_F0)))) Subset.rfl
      have hZr_ge := (hF0_Zle (rep k) hrk_F0).1
      have hZr_le := (hF0_Zle (rep k) hrk_F0).2
      have hZr_pos : 0 < Z (rep k) := hMpos.trans_le hZr_ge
      have h1 : ∑ w ∈ puncture D V (rep k) b \ F_full D V q, (1 / Z (rep k)) ≤ s_seq k := by
        calc ∑ w ∈ puncture D V (rep k) b \ F_full D V q, (1 / Z (rep k))
            ≤ ∑ w ∈ puncture D V (rep k) b \ F_full D V q, K (rep k) w := sum_le_sum fun w hw => by
              dsimp only [K]; rw [ite_eq_left (mem_sdiff.mp hw).1]
              have hψ1 : 1 ≤ ψ w := by dsimp only [ψ]; split_ifs <;> nlinarith
              exact div_le_div_of_nonneg_right hψ1 hZr_pos.le
          _ ≤ ∑ w ∈ V \ F_full D V q, K (rep k) w :=
              sum_le_sum_of_subset_of_nonneg hsub_s fun w _ _ => hK_nn (rep k) w hZr_pos
      rw [sum_const, nsmul_eq_mul, mul_one_div] at h1
      have h2 : ((puncture D V (rep k) b \ F_full D V q).card : ℝ) / (M + 3 * (b : ℝ) + 2) ≤
          ((puncture D V (rep k) b \ F_full D V q).card : ℝ) / Z (rep k) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hZr_pos hZr_le
      exact h2.trans h1
    -- Upper bound `∑ j ∈ Icc 1 k, a_seq j ≤ ((1 + eps) / b) * Y + 63 * (1 + eps) / M`:
    have ha_sum_le : ∑ j ∈ Icc 1 k, a_seq j ≤ ((1 + eps) / (b : ℝ)) * Y + 63 * (1 + eps) / M := by
      have hpt : ∀ j ∈ Icc 1 k, a_seq j ≤ ((1 + eps) / (b : ℝ)) * yF (rep j) +
          (if t_of j ∈ BadIdx then 7 * (1 + eps) / M else 0) := fun j hj => by
        have hjm : j ∈ Icc 1 m := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hkm⟩
        have htj_F : t_of j ∈ F := (mem_filter.mp (ht_mem j hjm)).1
        have htj_I := mem_Icc.mp (mem_filter.mp htj_F).1
        have hrj_F0 : rep j ∈ F0 := (mem_inter.mp (hrep_mem j hjm)).2
        have hFg_sub_B : F0_good_t (t_of j) ⊆ B (t_of j) :=
          inter_subset_left.trans (by dsimp only [V1_t]; rw [dite_eq_left htj_F]; exact (filter_subset _ _).trans (hNt_spec _ htj_F).1)
        have hw_le : w_seq j ≤ ((B (t_of j)).card : ℝ) * ((1 + eps) / M) := by
          dsimp only [w_seq]
          calc ∑ u ∈ F0_good_t (t_of j), K v u
              ≤ ∑ _u ∈ F0_good_t (t_of j), ((1 + eps) / M) := sum_le_sum fun u _ => by
                dsimp only [K]; split_ifs
                · exact div_le_div₀ (by positivity) (hψ_le u) hMpos hZv_ge
                · positivity
            _ = ((F0_good_t (t_of j)).card : ℝ) * ((1 + eps) / M) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((B (t_of j)).card : ℝ) * ((1 + eps) / M) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hFg_sub_B) (by positivity)
        have hy_nn := (hyF_bounds (rep j) hrj_F0).1
        have hy_le1 := (hyF_bounds (rep j) hrj_F0).2
        have hM_eq_br : M = (b : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
        by_cases hB : t_of j ∈ BadIdx
        · rw [ite_eq_left hB]
          have hcard : ((B (t_of j)).card : ℝ) ≤ (r : ℝ) + 7 := by exact_mod_cast hB_sz_ub (t_of j) htj_I.1 (by omega)
          have hw2 : w_seq j ≤ (1 + eps) / (b : ℝ) + 7 * (1 + eps) / M := by
            have h1 := hw_le.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
            have hid : ((r : ℝ) + 7) * ((1 + eps) / M) = (1 + eps) / (b : ℝ) + 7 * (1 + eps) / M := by
              rw [hM_eq_br]; field_simp [hbpos.ne', hrpos.ne']
            linarith
          have hmul := mul_le_mul_of_nonneg_right hw2 hy_nn
          rw [add_mul] at hmul
          have h7 : (7 * (1 + eps) / M) * yF (rep j) ≤ 7 * (1 + eps) / M := by
            nlinarith [div_nonneg (show 0 ≤ 7 * (1 + eps) by positivity) hMpos.le]
          dsimp only [a_seq]; linarith
        · rw [ite_eq_right hB, add_zero]
          have hcard : ((B (t_of j)).card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hB_sz_clean (t_of j) htj_I.1 (by omega) hB
          have hw2 : w_seq j ≤ (1 + eps) / (b : ℝ) := by
            have h1 := hw_le.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
            have hid : (r : ℝ) * ((1 + eps) / M) = (1 + eps) / (b : ℝ) := by
              rw [hM_eq_br]; field_simp [hbpos.ne', hrpos.ne']
            linarith
          dsimp only [a_seq]; exact mul_le_mul_of_nonneg_right hw2 hy_nn
      have hs := sum_le_sum hpt
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul] at hs
      have hbad_cnt : ((Icc 1 k).filter (fun j => t_of j ∈ BadIdx)).card ≤ 9 := by
        have hsub_img : ((Icc 1 k).filter (fun j => t_of j ∈ BadIdx)).image t_of ⊆ BadIdx := fun x hx => by
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2
        have hinj : Set.InjOn t_of (((Icc 1 k).filter (fun j => t_of j ∈ BadIdx)) : Set ℕ) :=
          ht_inj.mono fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,
            (mem_Icc.mp (mem_filter.mp hj).1).2.trans hkm⟩
        rw [← card_image_of_injOn hinj]
        exact (card_le_card hsub_img).trans hBad_le9
      have hbadR : (((Icc 1 k).filter (fun j => t_of j ∈ BadIdx)).card : ℝ) ≤ 9 := by exact_mod_cast hbad_cnt
      have hprod := mul_le_mul_of_nonneg_right hbadR (by positivity : 0 ≤ 7 * (1 + eps) / M)
      rw [show (9 : ℝ) * (7 * (1 + eps) / M) = 63 * (1 + eps) / M by ring] at hprod
      linarith
    -- Combine into `(∑ j ∈ Icc 1 k, a_seq j) / (1 + ε_rank) ≤ s_seq' k`!
    dsimp only [s_seq']
    refine le_min ?_ ?_
    · have hsum_le1 : ∑ j ∈ Icc 1 k, a_seq j ≤ 1 := by
        calc ∑ j ∈ Icc 1 k, a_seq j
            ≤ ∑ j ∈ Icc 1 m, a_seq j := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hkm)
              fun j hj _ => mul_nonneg (sum_nonneg fun u _ => hK_nn v u hZv_pos)
                (hyF_bounds (rep j) (mem_inter.mp (hrep_mem j hj)).2).1
          _ = q_good := hqgood_eq.symm
          _ ≤ 1 := hqgood_le1
      rw [div_le_one (by dsimp only [ε_rank]; positivity)]
      have : 0 ≤ ε_rank := by dsimp only [ε_rank]; positivity
      linarith
    · set C_mul : ℝ := (1 + eps) * ((M + 3 * (b : ℝ) + 2) / M)
      have hC_ge1 : 1 ≤ C_mul := by
        dsimp only [C_mul]
        have h1 : 1 ≤ 1 + eps := by linarith
        have h2 : 1 ≤ (M + 3 * (b : ℝ) + 2) / M := by rw [one_le_div hMpos]; linarith
        nlinarith
      have hC_le : C_mul ≤ 1 + ε_rank := by
        dsimp only [C_mul, eps, ε_rank]; rw [hMeq]
        have hid : (1 + 1 / ((b : ℝ) + 1)) * (((b : ℝ) * (2 * (b : ℝ) + 3) + 3 * (b : ℝ) + 2) /
            ((b : ℝ) * (2 * (b : ℝ) + 3))) =
            ((b : ℝ) + 2) * (2 * (b : ℝ) ^ 2 + 6 * (b : ℝ) + 2) /
            (((b : ℝ) + 1) * (b : ℝ) * (2 * (b : ℝ) + 3)) := by
          field_simp [hbpos.ne', hb1pos.ne', hrpos.ne']; ring
        rw [hid, show 1 + 26 / (10 * (b : ℝ)) = (10 * (b : ℝ) + 26) / (10 * (b : ℝ)) by
          field_simp [hbpos.ne']]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hbR]
      have hadd_le : (63 * (1 + eps) / M + (1 + eps) / (r : ℝ)) ≤ δ_add := by
        dsimp only [δ_add, eps]; rw [hMeq, hrR]
        have hid : 63 * (1 + 1 / ((b : ℝ) + 1)) / ((b : ℝ) * (2 * (b : ℝ) + 3)) +
            (1 + 1 / ((b : ℝ) + 1)) / (2 * (b : ℝ) + 3) =
            ((b : ℝ) + 2) * ((b : ℝ) + 63) / ((b : ℝ) * ((b : ℝ) + 1) * (2 * (b : ℝ) + 3)) := by
          field_simp [hbpos.ne', hb1pos.ne']; ring
        rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
        have hid2 : 55 * ((b : ℝ) * ((b : ℝ) + 1) * (2 * (b : ℝ) + 3)) -
            ((b : ℝ) + 2) * ((b : ℝ) + 63) * (100 * (b : ℝ)) =
            (b : ℝ) * (10 * (b : ℝ) ^ 2 - 6225 * (b : ℝ) - 12435) := by ring
        have hq : 0 ≤ 10 * (b : ℝ) ^ 2 - 6225 * (b : ℝ) - 12435 := by nlinarith only [hbR]
        nlinarith only [hid2, hq, hbpos]
      have hM_eq_br : M = (b : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
      have hchain : ∑ j ∈ Icc 1 k, a_seq j ≤ C_mul * s_seq k + (63 * (1 + eps) / M + (1 + eps) / (r : ℝ)) := by
        have h1 : ((r : ℝ) * Y - (b : ℝ)) / M ≤ ((M + 3 * (b : ℝ) + 2) / M) * s_seq k := by
          have ha := div_le_div_of_nonneg_right hcard_sdiff (by positivity : 0 ≤ M + 3 * (b : ℝ) + 2)
          have hb := ha.trans hsk_ge
          have hc := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (M + 3 * (b : ℝ) + 2) / M)
          have hid : (M + 3 * (b : ℝ) + 2) / M * (((r : ℝ) * Y - (b : ℝ)) / (M + 3 * (b : ℝ) + 2)) =
              ((r : ℝ) * Y - (b : ℝ)) / M := by
            have hMp : 0 < M + 3 * (b : ℝ) + 2 := by positivity
            field_simp [hMpos.ne', hMp.ne']
          linarith only [hc, hid]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + eps)
        have hid2 : (1 + eps) * (((r : ℝ) * Y - (b : ℝ)) / M) = ((1 + eps) / (b : ℝ)) * Y - (1 + eps) / (r : ℝ) := by
          rw [hM_eq_br]; field_simp [hbpos.ne', hrpos.ne']
        have hid3 : (1 + eps) * (((M + 3 * (b : ℝ) + 2) / M) * s_seq k) = C_mul * s_seq k := by
          dsimp only [C_mul]; ring
        linarith only [ha_sum_le, h2, hid2, hid3]
      have hsk_nn : 0 ≤ s_seq k := (hsK_bounds (rep k) hrk_F0).1
      have hδ0 : 0 ≤ δ_add := by dsimp only [δ_add]; positivity
      have hε0 : 0 ≤ ε_rank := by dsimp only [ε_rank]; positivity
      have h1ε_pos : 0 < 1 + ε_rank := by linarith only [hε0]
      rw [div_le_iff₀ h1ε_pos]
      nlinarith only [hchain, hC_le, hadd_le, hsk_nn, hδ0, hε0]
  -- Invoke `universal_monotone_rank_finite`!
  obtain ⟨hr1, hr2⟩ := universal_monotone_rank_finite (m := m) (a := a_seq) (w := w_seq) (s := s_seq')
    (ε := ε_rank) (by dsimp only [ε_rank]; positivity)
    (fun k hk => mul_nonneg (sum_nonneg fun u _ => hK_nn v u hZv_pos)
      (hyF_bounds (rep k) (mem_inter.mp (hrep_mem k hk)).2).1)
    (fun k hk => by
      dsimp only [a_seq]
      have hw_nn : 0 ≤ w_seq k := sum_nonneg fun u _ => hK_nn v u hZv_pos
      have hy1 := (hyF_bounds (rep k) (mem_inter.mp (hrep_mem k hk)).2).2
      nlinarith)
    (fun k hk => le_min zero_le_one (by
      have := (hsK_bounds (rep k) (mem_inter.mp (hrep_mem k hk)).2).1
      have : 0 ≤ δ_add := by dsimp only [δ_add]; positivity
      linarith))
    (fun k _ => min_le_left _ _)
    (by rw [← hqgood_eq]; exact hqgood_le1)
    hdom
  rw [← hqgood_eq] at hr1 hr2
  have hw_sum_le1 : ∑ k ∈ Icc 1 m, w_seq k ≤ 1 := by
    have heq : ∑ k ∈ Icc 1 m, w_seq k = ∑ u ∈ F0_good, K v u := (hsum_good_f (K v)).symm
    rw [heq]
    exact hK_sum_le1 v hZv_pos F0_good
      (hF0_good_sub.trans (inter_subset_right.trans (hF0_sub.trans ((V1Clean_subset_F_full D V q).trans (F_full_subset D V q)))))
  have hsum_F0_sK : ∑ k ∈ Icc 1 m, w_seq k * s_seq k ≤ ∑ u ∈ F0, K v u * s_K u := by
    have heq : ∑ k ∈ Icc 1 m, w_seq k * s_seq k = ∑ u ∈ F0_good, K v u * s_K u := by
      rw [hsum_good_f]
      refine sum_congr rfl fun k hk => ?_
      dsimp only [w_seq, s_seq]; rw [sum_mul]
      exact sum_congr rfl fun u hu => by rw [hsK_const k hk u hu]
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (hF0_good_sub.trans inter_subset_right) fun u hu _ =>
      mul_nonneg (hK_nn v u hZv_pos) (hsK_bounds u hu).1
  have hsum_F0_gQ : ∑ k ∈ Icc 1 m, w_seq k * gQuarter (s_seq k) ≤ ∑ u ∈ F0, K v u * gQuarter (s_K u) := by
    have heq : ∑ k ∈ Icc 1 m, w_seq k * gQuarter (s_seq k) = ∑ u ∈ F0_good, K v u * gQuarter (s_K u) := by
      rw [hsum_good_f]
      refine sum_congr rfl fun k hk => ?_
      dsimp only [w_seq, s_seq]; rw [sum_mul]
      exact sum_congr rfl fun u hu => by rw [hsK_const k hk u hu]
    rw [heq]
    exact sum_le_sum_of_subset_of_nonneg (hF0_good_sub.trans inter_subset_right) fun u hu _ =>
      mul_nonneg (hK_nn v u hZv_pos) (gQuarter_nonneg (hsK_bounds u hu).1 (hsK_bounds u hu).2)
  -- Strip `δ_add` from `s_seq'` and `q_bad` from `q_v`!
  constructor
  · have hstrip1 : ∑ k ∈ Icc 1 m, w_seq k * s_seq' k ≤ (∑ k ∈ Icc 1 m, w_seq k * s_seq k) + δ_add := by
      have h1 : ∑ k ∈ Icc 1 m, w_seq k * s_seq' k ≤ ∑ k ∈ Icc 1 m, w_seq k * (s_seq k + δ_add) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (min_le_right _ _)
          (sum_nonneg fun u _ => hK_nn v u hZv_pos)
      simp_rw [mul_add, sum_add_distrib, ← sum_mul] at h1
      have hδ_nn : 0 ≤ δ_add := by dsimp only [δ_add]; positivity
      nlinarith only [h1, hw_sum_le1, hδ_nn]
    have hdiff_sq : q_v ^ 2 / 2 - q_good ^ 2 / 2 ≤ q_bad := by
      rw [hqv_split]
      nlinarith only [hqgood_nn, hqbad_nn, hqgood_le1, hqv_le1, hqv_split]
    have htot_err : 802 / (100 * (b : ℝ)) + ε_rank / 2 + δ_add ≤ 10 / (b : ℝ) := by
      dsimp only [ε_rank, δ_add]
      have h1b : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
      linarith only [h1b, show 802 / (100 * (b : ℝ)) + 26 / (10 * (b : ℝ)) / 2 + 55 / (100 * (b : ℝ)) =
        (987 / 100) * (1 / (b : ℝ)) by ring,
        show 10 / (b : ℝ) = 10 * (1 / (b : ℝ)) by ring]
    linarith only [hr1, hstrip1, hsum_F0_sK, hdiff_sq, hqbad_le, htot_err]
  · have hstrip2 : ∑ k ∈ Icc 1 m, w_seq k * gQuarter (s_seq' k) ≤
        (∑ k ∈ Icc 1 m, w_seq k * gQuarter (s_seq k)) + 2 * δ_add := by
      have h1 : ∑ k ∈ Icc 1 m, w_seq k * gQuarter (s_seq' k) ≤
          ∑ k ∈ Icc 1 m, w_seq k * (gQuarter (s_seq k) + 2 * δ_add) := sum_le_sum fun k hk => by
        have hrk_F0 : rep k ∈ F0 := (mem_inter.mp (hrep_mem k hk)).2
        have hs0 := (hsK_bounds (rep k) hrk_F0).1
        have hs1 := (hsK_bounds (rep k) hrk_F0).2
        have hs'0 : 0 ≤ s_seq' k := le_min zero_le_one (by dsimp only [δ_add]; linarith only [hs0, div_nonneg (by norm_num : (0 : ℝ) ≤ 55) (by positivity : (0 : ℝ) ≤ 100 * (b : ℝ))])
        have hs'1 : s_seq' k ≤ 1 := min_le_left _ _
        have hs_le : s_seq k ≤ s_seq' k := le_min hs1 (by dsimp only [δ_add]; linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 55) (by positivity : (0 : ℝ) ≤ 100 * (b : ℝ))])
        have hlip := gQuarter_lipschitz hs0 hs1 hs'0 hs'1 hs_le
        have hdiff : s_seq' k - s_seq k ≤ δ_add := by linarith only [min_le_right (1 : ℝ) (s_seq k + δ_add)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hlip, hdiff]) (sum_nonneg fun u _ => hK_nn v u hZv_pos)
      simp_rw [mul_add, sum_add_distrib, ← sum_mul] at h1
      have hδ_nn : 0 ≤ 2 * δ_add := by dsimp only [δ_add]; positivity
      nlinarith only [h1, hw_sum_le1, hδ_nn]
    have hdiff_GQ : GQuarter q_v - GQuarter q_good ≤ q_bad := by
      -- By `GQuarter_tangent` at `x₀ = q_v`, `GQuarter q_good ≥ GQuarter q_v + gQuarter q_v * (q_good - q_v)`,
      -- and `gQuarter q_v ≤ 1` for all `q_v ∈ [0, 1]`!
      have hqv0 : 0 ≤ q_v := by linarith only [hqv_split, hqgood_nn, hqbad_nn]
      have ht := GQuarter_tangent hqgood_nn hqgood_le1 hqv0 hqv_le1
      have hg_le1 : gQuarter q_v ≤ 1 := by
        unfold gQuarter
        have hmn : 0 ≤ min q_v (1 - q_v) := le_min hqv0 (by linarith only [hqv_le1])
        have hsq : 0 ≤ q_v ^ 2 / 4 := by positivity
        linarith only [hqv_le1, hmn, hsq]
      nlinarith only [ht, hg_le1, hqv_split, hqbad_nn]
    have htot_err : 802 / (100 * (b : ℝ)) + 2 * ε_rank + 2 * δ_add ≤ 18 / (b : ℝ) := by
      dsimp only [ε_rank, δ_add]
      have h1b : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
      linarith only [h1b, show 802 / (100 * (b : ℝ)) + 2 * (26 / (10 * (b : ℝ))) + 2 * (55 / (100 * (b : ℝ))) =
        (1432 / 100) * (1 / (b : ℝ)) by ring,
        show 18 / (b : ℝ) = 18 * (1 / (b : ℝ)) by ring]
    linarith only [hr2, hstrip2, hsum_F0_gQ, hdiff_GQ, hqbad_le, htot_err]

/-- 10-line helper: given disjoint `U₁ ⊆ P ∩ F_full` and `U₂ ⊆ P ∩ (F_full ∪ F_weak_even)`,
`P.card + eps * U₁.card + αw * eps * U₂.card ≤ ∑ w ∈ P, ψ w`! -/
private theorem Z_ge_of_disj_sets {D : CH.Digraph} {V P U₁ U₂ : Finset ℕ} {q : ℕ}
    (hq30 : 30 ≤ q) (hU₁ : U₁ ⊆ P ∩ F_full D V q)
    (hU₂ : U₂ ⊆ P ∩ (F_full D V q ∪ F_weak_even D V q)) (hdj : Disjoint U₁ U₂) :
    let b := q / 2
    let eps : ℝ := 1 / ((b : ℝ) + 1)
    let αw : ℝ := 1 - 13 / (b : ℝ)
    let ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
    (P.card : ℝ) + eps * (U₁.card : ℝ) + αw * eps * (U₂.card : ℝ) ≤ ∑ w ∈ P, ψ w := by
  classical
  intro b eps αw ψ
  have hb15 : 15 ≤ b := by dsimp only [b]; omega
  have hbR : (15 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb15
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have heps : 0 < eps := by dsimp only [eps]; positivity
  have hαw_nn : 0 ≤ αw := by dsimp only [αw]; rw [sub_nonneg, div_le_one hbpos]; linarith
  have hαw_le1 : αw ≤ 1 := by dsimp only [αw]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 13) hbpos.le]
  have hpt : ∀ w ∈ P, 1 + (if w ∈ U₁ then eps else 0) + (if w ∈ U₂ then αw * eps else 0) ≤ ψ w := fun w _ => by
    by_cases h1 : w ∈ U₁
    · have h2 : w ∉ U₂ := disjoint_left.mp hdj h1
      have hF : w ∈ F_full D V q := (mem_inter.mp (hU₁ h1)).2
      rw [ite_eq_left h1, ite_eq_right h2]; dsimp only [ψ]; rw [ite_eq_left hF]; linarith
    · by_cases h2 : w ∈ U₂
      · rw [ite_eq_right h1, ite_eq_left h2]; dsimp only [ψ]
        rcases mem_union.mp (mem_inter.mp (hU₂ h2)).2 with hF | hW
        · rw [ite_eq_left hF]; nlinarith
        · by_cases hF : w ∈ F_full D V q
          · rw [ite_eq_left hF]; nlinarith
          · rw [ite_eq_right hF, ite_eq_left hW]; linarith
      · rw [ite_eq_right h1, ite_eq_right h2]; dsimp only [ψ]; split_ifs <;> nlinarith
  have hs := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hs
  have hsum1 : ∑ w ∈ P, (if w ∈ U₁ then eps else 0) = eps * (U₁.card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3; ext w; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_inter.mp (hU₁ h)).1, h⟩⟩
  have hsum2 : ∑ w ∈ P, (if w ∈ U₂ then αw * eps else 0) = αw * eps * (U₂.card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3; ext w; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_inter.mp (hU₂ h)).1, h⟩⟩
  rw [hsum1, hsum2] at hs; exact hs

set_option maxHeartbeats 4000000 in
/-- **UNCONDITIONAL EVEN-`q` `EvenQ3DischargingBundle` CONSTRUCTOR (`6000 ≤ q` Even):**
Constructs the zero-`T_mid` 6-bucket Route 1B discharging bundle `EvenQ3DischargingBundle D V q`
unconditionally for EVERY even `q ≥ 6000` `q`-free `(q + 3)`-out-regular digraph `(D, V)`! -/
noncomputable def evenQ3DischargingBundle_ge_6000 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq6000 : 6000 ≤ q) (heven : q % 2 = 0)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 3) :
    EvenQ3DischargingBundle D V q := by
  classical
  set b := q / 2
  set r := q + 3
  have hb3000 : 3000 ≤ b := by dsimp only [b]; omega
  have hb_eq : 2 * b = q := by dsimp only [b]; omega
  have hr_eq_nat : r = 2 * b + 3 := by dsimp only [r]; omega
  have hbR : (3000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3000
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1pos : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  have hrR : (r : ℝ) = 2 * (b : ℝ) + 3 := by exact_mod_cast hr_eq_nat
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  -- Canonical `(N_v, T_v)` for `v ∈ V1Clean D V q`:
  have hV1_ex : ∀ v ∈ V1Clean D V q, ∃ p : Finset ℕ × Finset ℕ,
      IsMinFanDelta D V q 3 p.1 p.2 ∧ v ∈ p.1 ∧ (outN D p.1 v).card = 1 := fun v hv => by
    obtain ⟨_, N₀, T₀, hfan, hvN, hvd1⟩ := mem_filter.mp hv
    exact ⟨(N₀, T₀), hfan, hvN, hvd1⟩
  let V1_N : ℕ → Finset ℕ := fun v => if hv : v ∈ V1Clean D V q then (Classical.choose (hV1_ex v hv)).1 else ∅
  let V1_T : ℕ → Finset ℕ := fun v => if hv : v ∈ V1Clean D V q then (Classical.choose (hV1_ex v hv)).2 else ∅
  have hV1_spec : ∀ v ∈ V1Clean D V q,
      IsMinFanDelta D V q 3 (V1_N v) (V1_T v) ∧ v ∈ V1_N v ∧ (outN D (V1_N v) v).card = 1 := fun v hv => by
    dsimp only [V1_N, V1_T]; rw [dite_eq_left hv, dite_eq_left hv]; exact Classical.choose_spec (hV1_ex v hv)
  -- Canonical external layer system `extB`, internal piece `P_int`, and layer-count invariants on all `v ∈ V`:
  let extB : ℕ → ℕ → Finset ℕ := fun v =>
    if v ∈ V1Clean D V q then setLayer2 D V (V1_T v) else bfs D V v
  let P_int : ℕ → Finset ℕ := fun v =>
    if v ∈ V1Clean D V q then puncture D (V1_N v) v b else ∅
  let shift_of : ℕ → ℕ := fun v => if v ∈ V1Clean D V q then 1 else 0
  let c1_of : ℕ → ℕ := fun v =>
    if v ∈ V1Clean D V q then layerFanDeltaCount D V q 3 (extB v) b
    else if hvF : v ∈ F_full D V q then Classical.choose (F_full_floor_even hq6000 heven free reg hvF)
    else layerFanDeltaCount D V q 3 (extB v) b
  let E_card_of : ℕ → ℕ := fun v =>
    if v ∈ F_full D V q then (puncture D V v b).card - (b * r + (b - 1) - c1_of v)
    else (puncture D V v b).card - (b * r - c1_of v)
  let E_fan_of : ℕ → ℕ := fun v =>
    if v ∈ F_full D V q then
      (puncture D V v b ∩ F_full D V q).card - ((b - 1) + (q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card)
    else
      (puncture D V v b ∩ F_full D V q).card - ((q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card)
  let F_of : ℕ → Finset ℕ := fun v =>
    (Icc 1 (b - 1)).filter (fun i => HasMinFanDelta D V q 3 (extB v i) (extB v (i + 1)))
  let Wide_of : ℕ → Finset ℕ := fun v =>
    (Icc 1 (b - 1)).filter (fun i => HasWideFan11 D V q (extB v i) (extB v (i + 1)))
  let k_wide_of : ℕ → ℕ := fun v =>
    if v ∈ F_full D V q \ V1Clean D V q then 0 else (Wide_of v).card
  let N_nd_of : ℕ → ℕ := fun v =>
    if v ∈ F_full D V q \ V1Clean D V q then 0
    else (((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q).card
  -- Basic layer-system axioms for EVERY `v ∈ V \ (F_full \ V1Clean)`:
  have hlayer_axioms : ∀ v ∈ V \ (F_full D V q \ V1Clean D V q),
      (∀ i, 1 ≤ i → i ≤ b → extB v i ⊆ V) ∧
      (∀ i j, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ b → i ≠ j → Disjoint (extB v i) (extB v j)) ∧
      (∀ i, 1 ≤ i → i ≤ b - 1 → ∀ x ∈ extB v i, outN D V x ⊆ (Icc 1 (i + 1)).biUnion (extB v)) ∧
      (∀ i, 1 ≤ i → i ≤ b - 1 → ∀ y ∈ extB v (i + 1), ∃ x ∈ extB v i, D x y = true) ∧
      ((extB v 1).card = q + 3 - shift_of v) ∧
      (Disjoint ((Icc 1 b).biUnion (extB v)) (P_int v) ∧
        puncture D V v b = ((Icc 1 b).biUnion (extB v)) ∪ P_int v) ∧
      (∀ s, 1 ≤ s → s ≤ b → (q + 3) * s - shift_of v - layerFanDeltaCount D V q 3 (extB v) s ≤
        ((Icc 1 s).biUnion (extB v)).card) := by
    intro v hvA
    have hvV : v ∈ V := (mem_sdiff.mp hvA).1
    have hsub_all : ∀ i, 1 ≤ i → i ≤ b → extB v i ⊆ V := by
      intro i hi1 hib
      dsimp only [extB]; split_ifs with hv1
      · have h1 : setLayer2 D V (V1_T v) i ⊆ (Icc 1 i).biUnion (setLayer2 D V (V1_T v)) :=
          subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D V (V1_T v) i hi1] at h1
        exact h1.trans (setBall2_sub (hV1_spec v hv1).1.2.1 (i - 1))
      · exact bfs_sub hvV i
    have hdisj_all : ∀ i j, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ b → i ≠ j → Disjoint (extB v i) (extB v j) := by
      intro i j hi1 _ hj1 _ hne
      dsimp only [extB]; split_ifs with hv1
      · exact setLayer2_disj D V (V1_T v) i j hi1 hj1 hne
      · exact bfs_disj i j hne
    have hstep_all : ∀ i, 1 ≤ i → i ≤ b - 1 → ∀ x ∈ extB v i, outN D V x ⊆ (Icc 1 (i + 1)).biUnion (extB v) := by
      intro i hi1 hib x hx y hy
      dsimp only [extB] at hx ⊢; split_ifs at hx ⊢ with hv1
      · exact setLayer2_step D V (V1_T v) i hi1 x hx hy
      · exact puncture_step free hvV (by omega) (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy
    have hpar_all : ∀ i, 1 ≤ i → i ≤ b - 1 → ∀ y ∈ extB v (i + 1), ∃ x ∈ extB v i, D x y = true := by
      intro i hi1 _ y hy
      dsimp only [extB] at hy ⊢; split_ifs at hy ⊢ with hv1
      · exact setLayer2_parent hi1 hy
      · have h := bfs_parent hvV (by omega : 1 ≤ i + 1) hy
        rwa [show i + 1 - 1 = i by omega] at h
    have hL1_all : (extB v 1).card = q + 3 - shift_of v := by
      dsimp only [extB, shift_of]; split_ifs with hv1
      · simp only [setLayer2]; have := (hV1_spec v hv1).1.2.2.2.2.2.1; omega
      · rw [bfs_one_eq_outN free (by omega) hvV, reg v hvV]; omega
    have hpunc_all : Disjoint ((Icc 1 b).biUnion (extB v)) (P_int v) ∧
        puncture D V v b = ((Icc 1 b).biUnion (extB v)) ∪ P_int v := by
      dsimp only [extB, P_int]; split_ifs with hv1
      · obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
        rw [biUnion_setLayer2 D V (V1_T v) b (by omega)]
        obtain ⟨hd, heq⟩ := puncture_eq_int_union_ext_V1 (b := b) (by omega) free reg (by dsimp only [b]; omega) (by dsimp only [b]; omega) hfan hvN hvd1
        exact ⟨hd.symm, by rw [heq, union_comm]⟩
      · exact ⟨disjoint_empty_right _, by rw [union_empty]; rfl⟩
    have hcl1 : ∀ z ∈ extB v 1, outN D V z ⊆ extB v 1 ∪ extB v 2 := fun z hz y hy => by
      have h := hstep_all 1 le_rfl (by omega) z hz hy
      rw [show Icc 1 2 = {1, 2} by decide, biUnion_insert, singleton_biUnion] at h; exact h
    have hsh3 : shift_of v ≤ 3 := by dsimp only [shift_of]; split_ifs <;> omega
    have hL12 := seedLayer_hL12_q3 (by omega) free reg hsh3
      (hsub_all 1 le_rfl (by omega)) (hsub_all 2 (by omega) (by omega))
      (hdisj_all 1 2 le_rfl (by omega) (by omega) (by omega) (by decide)) hcl1 hL1_all
    have hfl := rootStratQ3_floor_even_b (L := extB v) (shift := shift_of v) (by omega) free reg hsh3
      hsub_all hdisj_all hstep_all hL1_all hL12
    exact ⟨hsub_all, hdisj_all, hstep_all, hpar_all, hL1_all, hpunc_all, hfl⟩
  -- Universal 4-floor inequalities for EVERY `v ∈ V` (`|P(v, b)|`, `|P(v, b-1)|`, `|P ∩ F_full|`, `|P ∩ V1Clean|`):
  have huniv_floor : ∀ v ∈ V,
      c1_of v ≤ b - 1 ∧
      (if v ∈ F_full D V q then b * r + (b - 1) - c1_of v else b * r - c1_of v) ≤ (puncture D V v b).card ∧
      (if v ∈ F_full D V q then (b - 1) * r + (b - 2) - c1_of v else (b - 1) * r - c1_of v) ≤ (puncture D V v (b - 1)).card ∧
      (if v ∈ F_full D V q then (b - 1) + (q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card
        else (q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card) ≤ (puncture D V v b ∩ F_full D V q).card ∧
      (q - 2) * c1_of v ≤ (puncture D V v b ∩ V1Clean D V q).card := by
    intro v hvV
    by_cases hv1 : v ∈ V1Clean D V q
    · have hvF : v ∈ F_full D V q := V1Clean_subset_F_full D V q hv1
      have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := mem_sdiff.mpr ⟨hvV, fun h => (mem_sdiff.mp h).2 hv1⟩
      obtain ⟨_, hdisj, _, _, _, ⟨hdj_ep, hpunc_eq⟩, hfl⟩ := hlayer_axioms v hvA
      obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
      have hc1_eq : c1_of v = layerFanDeltaCount D V q 3 (extB v) b := by dsimp only [c1_of]; rw [ite_eq_left hv1]
      have hc1_le : c1_of v ≤ b - 1 := by rw [hc1_eq]; exact layerFanDeltaCount_le_pred D V q 3 (extB v) b
      have hsh1 : shift_of v = 1 := by dsimp only [shift_of]; rw [ite_eq_left hv1]
      have hPint_eq : P_int v = puncture D (V1_N v) v b := by dsimp only [P_int]; rw [ite_eq_left hv1]
      have hint_b := minFan3_internal_puncture_ge (by omega) free hfan hvN b (by omega) (by dsimp only [b]; omega)
      have hint_b1 := minFan3_internal_puncture_ge (by omega) free hfan hvN (b - 1) (by omega) (by dsimp only [b]; omega)
      have hP_b : b * r + (b - 1) - c1_of v ≤ (puncture D V v b).card := by
        have h1 := hfl b (by omega) le_rfl; rw [hsh1, ← hc1_eq] at h1
        rw [hpunc_eq, card_union_of_disjoint hdj_ep, hPint_eq]
        have hmul : b * r = (q + 3) * b := by dsimp only [r]; ring
        have hsub : 1 + c1_of v ≤ (q + 3) * b := by
          have : 2 * b ≤ (q + 3) * b := Nat.mul_le_mul_right b (by omega); omega
        omega
      have hP_b1 : (b - 1) * r + (b - 2) - c1_of v ≤ (puncture D V v (b - 1)).card := by
        have h1 := hfl (b - 1) (by omega) (by omega); rw [hsh1] at h1
        have hmono : layerFanDeltaCount D V q 3 (extB v) (b - 1) ≤ c1_of v := by
          rw [hc1_eq]; exact layerFanDeltaCount_mono D V q 3 (extB v) (by omega)
        obtain ⟨hd1, heq1⟩ := puncture_eq_int_union_ext_V1 (b := b - 1) (by omega) free reg (by dsimp only [b]; omega) (by dsimp only [b]; omega) hfan hvN hvd1
        have hext_eq : (Icc 1 (b - 1)).biUnion (extB v) = setBall2 D V (V1_T v) (b - 2) := by
          dsimp only [extB]; rw [ite_eq_left hv1, biUnion_setLayer2 D V (V1_T v) (b - 1) (by omega), show b - 1 - 1 = b - 2 by omega]
        rw [heq1, card_union_of_disjoint hd1, show b - 1 - 1 = b - 2 by omega, ← hext_eq]
        have hmul : (b - 1) * r = (q + 3) * (b - 1) := by dsimp only [r]; ring
        have hsub : 1 + layerFanDeltaCount D V q 3 (extB v) (b - 1) ≤ (q + 3) * (b - 1) := by
          have : 2 * (b - 1) ≤ (q + 3) * (b - 1) := Nat.mul_le_mul_right (b - 1) (by omega); omega
        omega
      -- Fan & V1Clean counts inside `(Icc 1 (b - 1)).biUnion (extB v)`:
      have hdj_F_Ff : Set.PairwiseDisjoint (F_of v : Set ℕ) (fun i => extB v i ∩ F_full D V q) := fun i hi j hj hne =>
        (hdisj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
          (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
          inter_subset_left inter_subset_left
      have hdj_F_V1 : Set.PairwiseDisjoint (F_of v : Set ℕ) (fun i => extB v i ∩ V1Clean D V q) := fun i hi j hj hne =>
        (hdisj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
          (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
          inter_subset_left inter_subset_left
      have hFcard_eq : (F_of v).card = c1_of v := by rw [hc1_eq]; rfl
      have hF_Ff_ge : (q + 1) * c1_of v ≤ ((F_of v).biUnion (fun i => extB v i ∩ F_full D V q)).card := by
        rw [card_biUnion hdj_F_Ff, ← hFcard_eq]
        calc (q + 1) * (F_of v).card = ∑ _i ∈ F_of v, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ i ∈ F_of v, (extB v i ∩ F_full D V q).card := sum_le_sum fun i hi => by
              obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
              exact hN'fan.2.2.2.1.trans (card_le_card fun x hx =>
                mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩)
      have hF_V1_ge : (q - 2) * c1_of v ≤ ((F_of v).biUnion (fun i => extB v i ∩ V1Clean D V q)).card := by
        rw [card_biUnion hdj_F_V1, ← hFcard_eq]
        calc (q - 2) * (F_of v).card = ∑ _i ∈ F_of v, (q - 2) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ i ∈ F_of v, (extB v i ∩ V1Clean D V q).card := sum_le_sum fun i hi => by
              obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
              let V1 := N'.filter (fun x => (outN D N' x).card = 1)
              exact (minFan3_V1_card_ge (by omega) free hN'fan).1.trans (card_le_card fun x hx => by
                obtain ⟨hxN, hxd1⟩ := mem_filter.mp hx
                exact mem_inter.mpr ⟨hN'L hxN, mem_filter.mpr ⟨hN'fan.1 hxN, N', _, hN'fan, hxN, hxd1⟩⟩)
      have hFf_tot : (b - 1) + (q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card ≤
          (puncture D V v b ∩ F_full D V q).card := by
        set A1 := puncture D (V1_N v) v (b - 1)
        set A2 := (F_of v).biUnion (fun i => extB v i ∩ F_full D V q)
        set A3 := bfs D V v b ∩ F_full D V q
        have hA1_sub : A1 ⊆ puncture D V v b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨by rw [hpunc_eq, hPint_eq]; exact mem_union_right _ (puncture_mono (by omega) hx),
            fanN3_subset_F_full D V q (mem_fanN3 hfan (puncture_sub hvN hx))⟩
        have hA2_sub : A2 ⊆ puncture D V v b ∩ F_full D V q := fun x hx => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          have hiI := mem_Icc.mp (mem_filter.mp hi).1
          exact mem_inter.mpr ⟨by rw [hpunc_eq]; exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hiI.1, by omega⟩, (mem_inter.mp hxi).1⟩),
            (mem_inter.mp hxi).2⟩
        have hA3_sub : A3 ⊆ puncture D V v b ∩ F_full D V q :=
          inter_subset_inter (fun x hx => mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩) Subset.rfl
        have hd12 : Disjoint A1 A2 :=
          hdj_ep.symm.mono (by rw [hPint_eq]; exact puncture_mono (by omega)) fun x hx => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
            have hiI := mem_Icc.mp (mem_filter.mp hi).1
            exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hiI.1, by omega⟩, (mem_inter.mp hxi).1⟩
        have hbfs_eq := (V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (by omega) le_rfl).2
        have hd13 : Disjoint A1 A3 := disjoint_left.mpr fun x hx1 hx3 => by
          have hxB : x ∈ bfs D V v b := (mem_inter.mp hx3).1
          rw [hbfs_eq] at hxB
          rcases mem_union.mp hxB with hxN | hxT
          · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx1
            exact disjoint_left.mp (bfs_disj j b (by have := (mem_Icc.mp hj).2; omega)) hxj hxN
          · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, by dsimp only [extB]; rwa [ite_eq_left hv1]⟩)
              (by rw [hPint_eq]; exact puncture_mono (by omega) hx1)
        have hd23 : Disjoint A2 A3 := disjoint_left.mpr fun x hx2 hx3 => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx2
          have hiI := mem_Icc.mp (mem_filter.mp hi).1
          have hxB : x ∈ bfs D V v b := (mem_inter.mp hx3).1
          rw [hbfs_eq] at hxB
          rcases mem_union.mp hxB with hxN | hxT
          · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hiI.1, by omega⟩, (mem_inter.mp hxi).1⟩)
              (by rw [hPint_eq]; exact mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hxN⟩)
          · exact disjoint_left.mp (hdisj i b hiI.1 (by omega) (by omega) le_rfl (by omega))
              (mem_inter.mp hxi).1 (by dsimp only [extB]; rwa [ite_eq_left hv1])
        have hc := card_le_card (union_subset (union_subset hA1_sub hA2_sub) hA3_sub)
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13, hd23⟩), card_union_of_disjoint hd12] at hc
        omega
      have hV1_tot : (q - 2) * c1_of v ≤ (puncture D V v b ∩ V1Clean D V q).card :=
        hF_V1_ge.trans (card_le_card fun x hx => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          have hiI := mem_Icc.mp (mem_filter.mp hi).1
          exact mem_inter.mpr ⟨by rw [hpunc_eq]; exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hiI.1, by omega⟩, (mem_inter.mp hxi).1⟩),
            (mem_inter.mp hxi).2⟩)
      rw [ite_eq_left hvF, ite_eq_left hvF, ite_eq_left hvF]
      exact ⟨hc1_le, hP_b, hP_b1, hFf_tot, hV1_tot⟩
    · by_cases hvF : v ∈ F_full D V q
      · have hspec := Classical.choose_spec (F_full_floor_even hq6000 heven free reg hvF)
        have hc1_eq : c1_of v = Classical.choose (F_full_floor_even hq6000 heven free reg hvF) := by
          dsimp only [c1_of]; rw [ite_eq_right hv1, dite_eq_left hvF]
        rw [ite_eq_left hvF, ite_eq_left hvF, ite_eq_left hvF, hc1_eq]
        exact hspec
      · have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := mem_sdiff.mpr ⟨hvV, fun h => hvF (mem_sdiff.mp h).1⟩
        obtain ⟨_, hdisj, _, _, _, _, hfl⟩ := hlayer_axioms v hvA
        have hc1_eq : c1_of v = layerFanDeltaCount D V q 3 (extB v) b := by
          dsimp only [c1_of]; rw [ite_eq_right hv1, dite_eq_right hvF]
        have hc1_le : c1_of v ≤ b - 1 := by rw [hc1_eq]; exact layerFanDeltaCount_le_pred D V q 3 (extB v) b
        have hsh0 : shift_of v = 0 := by dsimp only [shift_of]; rw [ite_eq_right hv1]
        have hext_eq : extB v = bfs D V v := by dsimp only [extB]; rw [ite_eq_right hv1]
        have hP_b : b * r - c1_of v ≤ (puncture D V v b).card := by
          have h1 := hfl b (by omega) le_rfl; rw [hsh0, ← hc1_eq, hext_eq] at h1
          have hmul : b * r = (q + 3) * b := by dsimp only [r]; ring
          change b * r - c1_of v ≤ ((Icc 1 b).biUnion (bfs D V v)).card; omega
        have hP_b1 : (b - 1) * r - c1_of v ≤ (puncture D V v (b - 1)).card := by
          have h1 := hfl (b - 1) (by omega) (by omega); rw [hsh0, hext_eq] at h1
          have hmono : layerFanDeltaCount D V q 3 (bfs D V v) (b - 1) ≤ c1_of v := by
            rw [hc1_eq, hext_eq]; exact layerFanDeltaCount_mono D V q 3 (bfs D V v) (by omega)
          have hmul : (b - 1) * r = (q + 3) * (b - 1) := by dsimp only [r]; ring
          change (b - 1) * r - c1_of v ≤ ((Icc 1 (b - 1)).biUnion (bfs D V v)).card; omega
        have hdj_F_Ff : Set.PairwiseDisjoint (F_of v : Set ℕ) (fun i => extB v i ∩ F_full D V q) := fun i hi j hj hne =>
          (hdisj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
            (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
            inter_subset_left inter_subset_left
        have hdj_F_V1 : Set.PairwiseDisjoint (F_of v : Set ℕ) (fun i => extB v i ∩ V1Clean D V q) := fun i hi j hj hne =>
          (hdisj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
            (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
            inter_subset_left inter_subset_left
        have hFcard_eq : (F_of v).card = c1_of v := by rw [hc1_eq]; rfl
        have hF_Ff_ge : (q + 1) * c1_of v ≤ ((F_of v).biUnion (fun i => extB v i ∩ F_full D V q)).card := by
          rw [card_biUnion hdj_F_Ff, ← hFcard_eq]
          calc (q + 1) * (F_of v).card = ∑ _i ∈ F_of v, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ F_of v, (extB v i ∩ F_full D V q).card := sum_le_sum fun i hi => by
                obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
                exact hN'fan.2.2.2.1.trans (card_le_card fun x hx =>
                  mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩)
        have hF_V1_ge : (q - 2) * c1_of v ≤ ((F_of v).biUnion (fun i => extB v i ∩ V1Clean D V q)).card := by
          rw [card_biUnion hdj_F_V1, ← hFcard_eq]
          calc (q - 2) * (F_of v).card = ∑ _i ∈ F_of v, (q - 2) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ F_of v, (extB v i ∩ V1Clean D V q).card := sum_le_sum fun i hi => by
                obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
                let V1 := N'.filter (fun x => (outN D N' x).card = 1)
                exact (minFan3_V1_card_ge (by omega) free hN'fan).1.trans (card_le_card fun x hx => by
                  obtain ⟨hxN, hxd1⟩ := mem_filter.mp hx
                  exact mem_inter.mpr ⟨hN'L hxN, mem_filter.mpr ⟨hN'fan.1 hxN, N', _, hN'fan, hxN, hxd1⟩⟩)
        have hFf_tot : (q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card ≤ (puncture D V v b ∩ F_full D V q).card := by
          set A2 := (F_of v).biUnion (fun i => extB v i ∩ F_full D V q)
          set A3 := bfs D V v b ∩ F_full D V q
          have hA2_sub : A2 ⊆ puncture D V v b ∩ F_full D V q := fun x hx => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
            have hiI := mem_Icc.mp (mem_filter.mp hi).1
            exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hiI.1, by omega⟩, by rw [← hext_eq]; exact (mem_inter.mp hxi).1⟩,
              (mem_inter.mp hxi).2⟩
          have hA3_sub : A3 ⊆ puncture D V v b ∩ F_full D V q :=
            inter_subset_inter (fun x hx => mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩) Subset.rfl
          have hd23 : Disjoint A2 A3 := disjoint_left.mpr fun x hx2 hx3 => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx2
            have hiI := mem_Icc.mp (mem_filter.mp hi).1
            exact disjoint_left.mp (hdisj i b hiI.1 (by omega) (by omega) le_rfl (by omega))
              (mem_inter.mp hxi).1 (by rw [hext_eq]; exact (mem_inter.mp hx3).1)
          have hc := card_le_card (union_subset hA2_sub hA3_sub)
          rw [card_union_of_disjoint hd23] at hc; omega
        have hV1_tot : (q - 2) * c1_of v ≤ (puncture D V v b ∩ V1Clean D V q).card :=
          hF_V1_ge.trans (card_le_card fun x hx => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
            have hiI := mem_Icc.mp (mem_filter.mp hi).1
            exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hiI.1, by omega⟩, by rw [← hext_eq]; exact (mem_inter.mp hxi).1⟩,
              (mem_inter.mp hxi).2⟩)
        rw [ite_eq_right hvF, ite_eq_right hvF, ite_eq_right hvF]
        exact ⟨hc1_le, hP_b, hP_b1, hFf_tot, hV1_tot⟩
  -- Universal boundary cap: `(bfs D V v b).card ≤ r + 1 + E_card_of v` for EVERY `v ∈ V`!
  have hbfs_cap : ∀ v ∈ V, (bfs D V v b).card ≤ r + 1 + E_card_of v := fun v hvV => by
    obtain ⟨hc1_le, hPb, hPb1, _, _⟩ := huniv_floor v hvV
    have hnext := puncture_next_card D V v (b - 1)
    rw [show b - 1 + 1 = b by omega] at hnext
    have hmul : b * r = (b - 1) * r + r := by
      rw [← Nat.add_one_mul, show b - 1 + 1 = b by omega]
    dsimp only [E_card_of]
    by_cases hvF : v ∈ F_full D V q
    · rw [ite_eq_left hvF] at hPb hPb1 ⊢; omega
    · rw [ite_eq_right hvF] at hPb hPb1 ⊢; omega
  -- Define the exact 6-bucket partition (`V0, Vmid_fan, Vmid_nonfan, Vhi, Vbig`, plus `VnV1lo`)!
  set Vbig := V.filter (fun v => v ∈ F_weak_even D V q ∨ 8 ≤ E_card_of v ∨ 16 * b ≤ E_fan_of v)
  set Vhi := ((V \ (F_full D V q \ V1Clean D V q)) \ Vbig).filter
    (fun v => 4 ≤ E_card_of v ∨ 8 * b ≤ E_fan_of v ∨ 4 ≤ k_wide_of v)
  set V0 := (((V \ (F_full D V q \ V1Clean D V q)) \ Vbig) \ Vhi).filter
    (fun v => E_card_of v = 0 ∧ k_wide_of v = 0 ∧ N_nd_of v ≤ 2 * b)
  set Vmid_fan := ((V1Clean D V q \ Vbig) \ Vhi) \ V0
  set Vmid_nonfan := (((V \ F_full D V q) \ Vbig) \ Vhi) \ V0
  have hV0_sub : V0 ⊆ V \ (F_full D V q \ V1Clean D V q) :=
    (filter_subset _ _).trans (sdiff_subset.trans sdiff_subset)
  have hVmf_sub : Vmid_fan ⊆ V1Clean D V q := sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have hVmn_sub : Vmid_nonfan ⊆ V \ F_full D V q := sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have hVhi_sub : Vhi ⊆ V \ (F_full D V q \ V1Clean D V q) := (filter_subset _ _).trans sdiff_subset
  have hVbig_sub : Vbig ⊆ V := filter_subset _ V
  have hpart_disj : Disjoint V0 (Vmid_fan ∪ Vmid_nonfan ∪ Vhi ∪ Vbig) ∧
      Disjoint Vmid_fan (Vmid_nonfan ∪ Vhi ∪ Vbig) ∧
      Disjoint Vmid_nonfan (Vhi ∪ Vbig) ∧ Disjoint Vhi Vbig := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine disjoint_left.mpr fun v hv0 hvR => ?_
      have h1 := (mem_filter.mp hv0).1
      rcases mem_union.mp hvR with h | hvB
      · rcases mem_union.mp h with h' | hvH
        · rcases mem_union.mp h' with hmf | hmn
          · exact (mem_sdiff.mp hmf).2 hv0
          · exact (mem_sdiff.mp hmn).2 hv0
        · exact (mem_sdiff.mp h1).2 hvH
      · exact (mem_sdiff.mp (mem_sdiff.mp h1).1).2 hvB
    · refine disjoint_left.mpr fun v hmf hvR => ?_
      have h1 := (mem_sdiff.mp hmf).1
      have h2 := (mem_sdiff.mp h1).1
      rcases mem_union.mp hvR with h | hvB
      · rcases mem_union.mp h with hmn | hvH
        · exact (mem_sdiff.mp (hVmn_sub hmn)).2 (V1Clean_subset_F_full D V q (hVmf_sub hmf))
        · exact (mem_sdiff.mp h1).2 hvH
      · exact (mem_sdiff.mp h2).2 hvB
    · refine disjoint_left.mpr fun v hmn hvR => ?_
      have h1 := (mem_sdiff.mp hmn).1
      rcases mem_union.mp hvR with hvH | hvB
      · exact (mem_sdiff.mp h1).2 hvH
      · exact (mem_sdiff.mp (mem_sdiff.mp h1).1).2 hvB
    · exact disjoint_left.mpr fun v hvH hvB => (mem_sdiff.mp (mem_filter.mp hvH).1).2 hvB
  have hpart_cover : V ⊆ V0 ∪ Vmid_fan ∪ Vmid_nonfan ∪ Vhi ∪ Vbig ∪ ((F_full D V q \ V1Clean D V q) \ Vbig) := by
    intro v hvV
    by_cases hvB : v ∈ Vbig
    · exact mem_union_left _ (mem_union_right _ hvB)
    · by_cases hvNV : v ∈ F_full D V q \ V1Clean D V q
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hvNV, hvB⟩)
      · by_cases hvH : v ∈ Vhi
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hvH))
        · by_cases hv0 : v ∈ V0
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hv0))))
          · by_cases hv1 : v ∈ V1Clean D V q
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
                (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv1, hvB⟩, hvH⟩, hv0⟩)))))
            · have hvNotF : v ∉ F_full D V q := fun hF => hvNV (mem_sdiff.mpr ⟨hF, hv1⟩)
              exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
                (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvV, hvNotF⟩, hvB⟩, hvH⟩, hv0⟩))))
  -- External excess `E_ext_of v ≤ E_card_of v` on ALL `v ∈ V \ (F_full \ V1Clean)`:
  have hEext_le : ∀ v ∈ V \ (F_full D V q \ V1Clean D V q),
      ((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v) ≤ E_card_of v ∧
      (v ∈ V1Clean D V q → (P_int v).card ≤ b + E_card_of v) := by
    intro v hvA
    obtain ⟨_, _, _, _, _, ⟨hdj_ep, hpunc_eq⟩, hfl⟩ := hlayer_axioms v hvA
    have hflb := hfl b (by omega) le_rfl
    have hc1_le := (huniv_floor v (mem_sdiff.mp hvA).1).1
    have hmul : b * r = (q + 3) * b := by dsimp only [r]; ring
    by_cases hv1 : v ∈ V1Clean D V q
    · have hvF : v ∈ F_full D V q := V1Clean_subset_F_full D V q hv1
      obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
      have hint_b := minFan3_internal_puncture_ge (by omega) free hfan hvN b (by omega) (by dsimp only [b]; omega)
      have hc1_eq : c1_of v = layerFanDeltaCount D V q 3 (extB v) b := by dsimp only [c1_of]; rw [ite_eq_left hv1]
      have hsh1 : shift_of v = 1 := by dsimp only [shift_of]; rw [ite_eq_left hv1]
      have hPint_eq : P_int v = puncture D (V1_N v) v b := by dsimp only [P_int]; rw [ite_eq_left hv1]
      have hcard_p : (puncture D V v b).card = ((Icc 1 b).biUnion (extB v)).card + (P_int v).card := by
        rw [hpunc_eq, card_union_of_disjoint hdj_ep]
      have hsub : 1 + c1_of v ≤ (q + 3) * b := by
        have : 2 * b ≤ (q + 3) * b := Nat.mul_le_mul_right b (by omega); omega
      dsimp only [E_card_of]; rw [ite_eq_left hvF, hcard_p]
      rw [hsh1, ← hc1_eq] at hflb; rw [hPint_eq] at hcard_p ⊢; rw [hsh1]
      exact ⟨by omega, fun _ => by omega⟩
    · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
      have hsh0 : shift_of v = 0 := by dsimp only [shift_of]; rw [ite_eq_right hv1]
      have hPint0 : P_int v = ∅ := by dsimp only [P_int]; rw [ite_eq_right hv1]
      rw [hPint0, union_empty] at hpunc_eq
      dsimp only [E_card_of]; rw [ite_eq_right hvNotF, ← hpunc_eq, hsh0, Nat.sub_zero, hmul]
      exact ⟨le_rfl, fun h => (hv1 h).elim⟩
  -- Clean exact layer sizes on `V0`:
  have hV0_exact_sz : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ b →
      (extB v j).card = if j = 1 then q + 3 - shift_of v
        else if HasMinFanDelta D V q 3 (extB v (j - 1)) (extB v j) then q + 2 else q + 3 := by
    intro v hv0 j hj1 hjb
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := hV0_sub hv0
    have hspec0 := (mem_filter.mp hv0).2
    obtain ⟨hsub, hdisj, hstep, _, hL1, _, hfl⟩ := hlayer_axioms v hvA
    have hc1_eq : c1_of v = layerFanDeltaCount D V q 3 (extB v) b := by
      dsimp only [c1_of]
      by_cases hv1 : v ∈ V1Clean D V q
      · rw [ite_eq_left hv1]
      · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
        rw [ite_eq_right hv1, dite_eq_right hvNotF]
    have hE0 : ((Icc 1 b).biUnion (extB v)).card -
        ((q + 3) * b - shift_of v - layerFanDeltaCount D V q 3 (extB v) b) = 0 := by
      have h := (hEext_le v hvA).1; rw [← hc1_eq]; omega
    have hW0 : (Wide_of v).card = 0 := by
      have := hspec0.2.1; dsimp only [k_wide_of] at this; rw [ite_eq_right (mem_sdiff.mp hvA).2] at this; exact this
    obtain ⟨_, _, _, hbad⟩ :=
      bounded_excess_layer_structure_even (L := extB v) (q := q) (shift := shift_of v) (b_lim := b)
        hq6000 heven free reg (by dsimp only [shift_of]; split_ifs <;> omega) (by omega) le_rfl
        hsub hdisj hstep hL1 hfl (by omega) (by dsimp only [Wide_of] at hW0; omega)
    have hbad0 : ((Icc 2 b).filter (fun i =>
        (extB v i).card ≠ if HasMinFanDelta D V q 3 (extB v (i - 1)) (extB v i) then q + 2 else q + 3)).card = 0 := by
      dsimp only [Wide_of] at hW0 hbad; omega
    rcases Nat.eq_or_lt_of_le hj1 with rfl | hj2
    · simp [hL1]
    · rw [ite_eq_right (by omega)]
      by_contra hne
      have hmem : j ∈ (Icc 2 b).filter (fun i =>
          (extB v i).card ≠ if HasMinFanDelta D V q 3 (extB v (i - 1)) (extB v i) then q + 2 else q + 3) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hj2, hjb⟩, hne⟩
      have := card_pos.mpr ⟨j, hmem⟩; omega
  -- Define `X_exc v` on `V0` (`|X_exc v| ≤ 7 * b` and zero backward pairs `hext_no_back`!):
  let N_fan_of : ∀ v t, t ∈ F_of v → Finset ℕ := fun v t ht => Classical.choose (mem_filter.mp ht).2
  have hNfan_spec : ∀ v t (ht : t ∈ F_of v),
      N_fan_of v t ht ⊆ extB v t ∧ IsMinFanDelta D V q 3 (N_fan_of v t ht) (extB v (t + 1)) :=
    fun v t ht => Classical.choose_spec (mem_filter.mp ht).2
  let V1_fan_of : ℕ → ℕ → Finset ℕ := fun v t =>
    if ht : t ∈ F_of v then (N_fan_of v t ht).filter (fun x => (outN D (N_fan_of v t ht) x).card = 1) else ∅
  let X_exc : ℕ → Finset ℕ := fun v =>
    ((F_of v).biUnion (fun t => extB v t \ V1_fan_of v t)) ∪
    ((((Icc 1 (b - 1)) \ F_of v).biUnion (extB v)) ∩ V1Clean D V q)
  -- Define run-end function `u : ℕ → ℝ` (`Starts.card / b` when `v ∈ V0 ∪ Vmid_nonfan` and `k_wide_of v ≤ 1`, else `0`):
  let Starts_of : ℕ → Finset ℕ := fun v =>
    (F_of v).filter (fun i => i = 1 ∨ i - 1 ∉ F_of v)
  let u : ℕ → ℝ := fun v =>
    if v ∈ V0 ∪ Vmid_nonfan ∧ k_wide_of v ≤ 1 then ((Starts_of v).card : ℝ) / (b : ℝ) else 0
  have hu_nn : ∀ v ∈ V, 0 ≤ u v := fun v _ => by
    dsimp only [u]; split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) hbpos.le
    · exact le_rfl
  -- Verify structural fields on `V0`:
  have hext_Blo : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ b → q + 2 ≤ (extB v j).card := fun v hv0 j hj1 hjb => by
    have h := hV0_exact_sz v hv0 j hj1 hjb
    dsimp only [shift_of] at h; split_ifs at h <;> omega
  have hext_Bhi : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ b → (extB v j).card ≤ q + 3 := fun v hv0 j hj1 hjb => by
    have h := hV0_exact_sz v hv0 j hj1 hjb
    dsimp only [shift_of] at h; split_ifs at h <;> omega
  have hfanDelta_eq : fanNDelta D V q 3 = fanN3 D V q := by
    ext w; unfold fanNDelta fanN3; simp only [mem_filter]
  have hext_nondrop : ∀ v ∈ V0, ∀ j, 1 ≤ j → j ≤ b - 1 → (extB v (j + 1)).card = q + 3 →
      (extB v j ∩ fanNDelta D V q 3).card ≤ q := by
    intro v hv0 j hj1 hjb h3
    rw [hfanDelta_eq]
    have hvA := hV0_sub hv0
    have hspec0 := (mem_filter.mp hv0).2
    have hnotF : j ∉ F_of v := by
      intro hjF
      have hsz := hV0_exact_sz v hv0 (j + 1) (by omega) (by omega)
      rw [ite_eq_right (by omega), show j + 1 - 1 = j by omega, ite_eq_left (mem_filter.mp hjF).2] at hsz
      omega
    have hsub : extB v j ∩ fanN3 D V q ⊆ ((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q := fun x hx =>
      mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hj1, hjb⟩, hnotF⟩, (mem_inter.mp hx).1⟩,
        fanN3_subset_F_full D V q (mem_inter.mp hx).2⟩
    have hNnd : N_nd_of v ≤ 2 * b := hspec0.2.2
    dsimp only [N_nd_of] at hNnd; rw [ite_eq_right (mem_sdiff.mp hvA).2] at hNnd
    exact (card_le_card hsub).trans (by omega)
  have hext_Xexc_card : ∀ v ∈ V0, (X_exc v).card ≤ 7 * b := by
    intro v hv0
    have hvA := hV0_sub hv0
    have hNnd : N_nd_of v ≤ 2 * b := (mem_filter.mp hv0).2.2.2
    dsimp only [N_nd_of] at hNnd; rw [ite_eq_right (mem_sdiff.mp hvA).2] at hNnd
    have hpart1 : ((F_of v).biUnion (fun t => extB v t \ V1_fan_of v t)).card ≤ 5 * b := by
      calc ((F_of v).biUnion (fun t => extB v t \ V1_fan_of v t)).card
          ≤ ∑ t ∈ F_of v, (extB v t \ V1_fan_of v t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ F_of v, 5 := sum_le_sum fun t ht => by
            have htI := mem_Icc.mp (mem_filter.mp ht).1
            have hV1_sub : V1_fan_of v t ⊆ extB v t := by
              dsimp only [V1_fan_of]; rw [dite_eq_left ht]; exact (filter_subset _ _).trans (hNfan_spec v t ht).1
            have hV1_ge : q - 2 ≤ (V1_fan_of v t).card := by
              dsimp only [V1_fan_of]; rw [dite_eq_left ht]
              exact (minFan3_V1_card_ge (by omega) free (hNfan_spec v t ht).2).1
            have hhi := hext_Bhi v hv0 t htI.1 (by omega)
            have := card_sdiff_add_card_eq_card hV1_sub; omega
        _ = 5 * (F_of v).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ 5 * b := by
            have : (F_of v).card ≤ b - 1 := by
              dsimp only [F_of]
              exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
            omega
    have hpart2 : ((((Icc 1 (b - 1)) \ F_of v).biUnion (extB v)) ∩ V1Clean D V q).card ≤ 2 * b :=
      (card_le_card (inter_subset_inter Subset.rfl (V1Clean_subset_F_full D V q))).trans hNnd
    exact (card_union_le _ _).trans (by omega)
  have hext_no_back : ∀ v ∈ V0, ∀ t ∈ Icc 1 b, ∀ x ∈ (extB v t ∩ V1Clean D V q) \ X_exc v,
      ∀ j ∈ Icc (t + 1) b, ∀ u' ∈ extB v j, x ∉ puncture D V u' (b - j) := by
    intro v hv0 t ht x hx j hj u' hu' hxP
    have ht1 := (mem_Icc.mp ht).1; have hj1 := (mem_Icc.mp hj).1; have hjb := (mem_Icc.mp hj).2
    have htb1 : t ≤ b - 1 := by omega
    obtain ⟨hx_ev, hxNotX⟩ := mem_sdiff.mp hx
    obtain ⟨hxBt, hxV1⟩ := mem_inter.mp hx_ev
    have htF : t ∈ F_of v := by
      by_contra hnotF
      exact hxNotX (mem_union_right _ (mem_inter.mpr
        ⟨mem_biUnion.mpr ⟨t, mem_sdiff.mpr ⟨mem_Icc.mpr ⟨ht1, htb1⟩, hnotF⟩, hxBt⟩, hxV1⟩))
    have hxV1t : x ∈ V1_fan_of v t := by
      by_contra hnotV1
      exact hxNotX (mem_union_left _ (mem_biUnion.mpr ⟨t, htF, mem_sdiff.mpr ⟨hxBt, hnotV1⟩⟩))
    dsimp only [V1_fan_of] at hxV1t; rw [dite_eq_left htF] at hxV1t
    obtain ⟨hxN, hxd1⟩ := mem_filter.mp hxV1t
    obtain ⟨hsub, _, _, hpar, _, _, _⟩ := hlayer_axioms v (hV0_sub hv0)
    obtain ⟨y, hyT, wk1⟩ := layer_walk_from hsub hpar (j - (t + 1)) (t + 1) (by omega) (by omega) u'
      (by rwa [show t + 1 + (j - (t + 1)) = j by omega])
    have hxy : D x y = true := (mem_outN.mp (minFan3_V1_complete_T (hNfan_spec v t htF).2 reg hxN hxd1 hyT)).2
    obtain ⟨l, hl, hxl⟩ := mem_biUnion.mp hxP
    have wk2 := bfs_depth l x hxl
    have hcyc : Walk D V x x (j - (t + 1) + 1 + l) :=
      ((Walk.step (hsub (t + 1) (by omega) (by omega) hyT) hxy wk1).append wk2)
    exact free x (j - (t + 1) + 1 + l) (by have := (mem_Icc.mp hl).1; omega)
      (by have := (mem_Icc.mp hl).2; omega) hcyc
  -- Now construct `EvenQ3DischargingBundle D V q`!
  refine
    { V0 := V0
      Vmid_fan := Vmid_fan
      Vmid_nonfan := Vmid_nonfan
      Vhi := Vhi
      Vbig := Vbig
      hV0_sub := hV0_sub
      hVmf_sub := hVmf_sub
      hVmn_sub := hVmn_sub
      hVhi_sub := hVhi_sub
      hVbig_sub := hVbig_sub
      hpart_disj := hpart_disj
      hpart_cover := hpart_cover
      extB := extB
      P_int := P_int
      X_exc := X_exc
      hext_sub := fun v hv0 => (hlayer_axioms v (hV0_sub hv0)).1
      hext_disj := fun v hv0 => (hlayer_axioms v (hV0_sub hv0)).2.1
      hext_step := fun v hv0 => (hlayer_axioms v (hV0_sub hv0)).2.2.1
      hext_Blo := hext_Blo
      hext_Bhi := hext_Bhi
      hext_nondrop := hext_nondrop
      hext_punc_eq := fun v hv0 => (hlayer_axioms v (hV0_sub hv0)).2.2.2.2.2.1
      hext_Xexc_card := hext_Xexc_card
      hext_no_back := hext_no_back
      u := u
      hu_nn := hu_nn
      hL_all := ?_ }
  -- ===== PROVE ALL 19 CONJUNCTS OF `hL_all` =====
  intro μ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hμ_nn hμ_sum hμ_stat
  set M : ℝ := ((b * r : ℕ) : ℝ)
  set eps : ℝ := 1 / ((b : ℝ) + 1)
  set αw : ℝ := 1 - 13 / (b : ℝ)
  set ψ : ℕ → ℝ := fun w => if w ∈ F_full D V q then 1 + eps else if w ∈ F_weak_even D V q then 1 + αw * eps else 1
  set Z : ℕ → ℝ := fun v => ∑ u' ∈ puncture D V v b, ψ u'
  set K : ℕ → ℕ → ℝ := fun v w => if w ∈ puncture D V v b then ψ w / Z v else 0
  change ∀ w ∈ V, ∑ v ∈ V, μ v * K v w = μ w at hμ_stat
  set L : ℕ → ℝ := fun v => (((puncture D V v b).card : ℝ) - M) + M * (Real.log (Z v / M) - Real.log (ψ v))
  set F_core := V1Clean D V q
  set F0 := V0 ∩ F_core
  set VnV1lo := (F_full D V q \ F_core) \ Vbig
  set yF : ℕ → ℝ := fun v => 1 - ((extB v b ∩ F_full D V q).card : ℝ) / (r : ℝ)
  set δfull : ℕ → ℝ := fun v => ((bfs D V v b ∩ F_full D V q).card : ℝ) / (r : ℝ)
  set δcore : ℕ → ℝ := fun v => ((bfs D V v b ∩ F_core).card : ℝ) / (r : ℝ)
  set δexc : ℕ → ℝ := fun v => δcore v - min 1 (δcore v)
  have hMeq : M = (b : ℝ) * (2 * (b : ℝ) + 3) := by dsimp only [M]; rw [hr_eq_nat]; push_cast; ring
  have hM_br : M = (b : ℝ) * (r : ℝ) := by dsimp only [M]; push_cast; ring
  have hMpos : 0 < M := by rw [hMeq]; exact mul_pos hbpos (by linarith only [hbpos])
  have heps_pos : 0 < eps := by dsimp only [eps]; exact one_div_pos.mpr hb1pos
  have h1eps_pos : (0 : ℝ) < 1 + eps := by linarith only [heps_pos]
  have hαw_nn : 0 ≤ αw := by dsimp only [αw]; rw [sub_nonneg, div_le_one hbpos]; linarith
  have hαw_le1 : αw ≤ 1 := by dsimp only [αw]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 13) hbpos.le]
  have hψ_ge1 : ∀ w, 1 ≤ ψ w := fun w => by dsimp only [ψ]; split_ifs <;> nlinarith only [heps_pos, hαw_nn]
  have hψ_pos : ∀ w, 0 < ψ w := fun w => lt_of_lt_of_le zero_lt_one (hψ_ge1 w)
  have hψ_le : ∀ w, ψ w ≤ 1 + eps := fun w => by dsimp only [ψ]; split_ifs <;> nlinarith only [heps_pos, hαw_le1]
  -- Universal `M ≤ Z v` for EVERY `v ∈ V`!
  have hZ_ge_M_all : ∀ v ∈ V, M ≤ Z v := fun v hvV => by
    obtain ⟨hc1_le, hPb, _, hFf, _⟩ := huniv_floor v hvV
    dsimp only [Z]; rw [Z_eq_card_plus_tilt]
    have hFw_nn : 0 ≤ αw * eps * ((puncture D V v b ∩ F_weak_even D V q).card : ℝ) :=
      mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
    by_cases hvF : v ∈ F_full D V q
    · rw [ite_eq_left hvF] at hPb hFf
      have hP_R : M + ((b : ℝ) - 1) - (c1_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
        have h1 : ((b * r + (b - 1) - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
        have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
        have h3 := nat_sub_cast_ge_real b 1
        push_cast at h2 h3; dsimp only [M]; push_cast; linarith
      have hFf_R : ((b : ℝ) - 1) + (2 * (b : ℝ) + 1) * (c1_of v : ℝ) ≤ ((puncture D V v b ∩ F_full D V q).card : ℝ) := by
        have h1 : (((b - 1) + (q + 1) * c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b ∩ F_full D V q).card : ℝ) := by
          exact_mod_cast (show (b - 1) + (q + 1) * c1_of v ≤ (puncture D V v b ∩ F_full D V q).card by omega)
        have h2 := nat_sub_cast_ge_real b 1
        have hqR : (q : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hb_eq.symm
        push_cast at h1 h2; rw [hqR] at h1; linarith
      have hmul := mul_le_mul_of_nonneg_left hFf_R heps_pos.le
      rw [mul_add, ← mul_assoc] at hmul
      have hcoef : (1 : ℝ) ≤ eps * (2 * (b : ℝ) + 1) := by
        dsimp only [eps]; rw [one_div_mul_eq_div, one_le_div hb1pos]; linarith
      have hc1_nn : (0 : ℝ) ≤ (c1_of v : ℝ) := Nat.cast_nonneg _
      have hbm1 : (0 : ℝ) ≤ eps * ((b : ℝ) - 1) := mul_nonneg heps_pos.le (by linarith)
      nlinarith
    · rw [ite_eq_right hvF] at hPb hFf
      have hP_R : M - (c1_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
        have h1 : ((b * r - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
        have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
        dsimp only [M]; linarith
      have hFf_R : (2 * (b : ℝ) + 1) * (c1_of v : ℝ) ≤ ((puncture D V v b ∩ F_full D V q).card : ℝ) := by
        have h1 : (((q + 1) * c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b ∩ F_full D V q).card : ℝ) := by
          exact_mod_cast (show (q + 1) * c1_of v ≤ (puncture D V v b ∩ F_full D V q).card by omega)
        have hqR : (q : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hb_eq.symm
        push_cast at h1; rw [hqR] at h1; linarith
      have hmul := mul_le_mul_of_nonneg_left hFf_R heps_pos.le
      rw [← mul_assoc] at hmul
      have hcoef : (1 : ℝ) ≤ eps * (2 * (b : ℝ) + 1) := by
        dsimp only [eps]; rw [one_div_mul_eq_div, one_le_div hb1pos]; linarith
      have hc1_nn : (0 : ℝ) ≤ (c1_of v : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hZ_pos : ∀ v ∈ V, 0 < Z v := fun v hv => hMpos.trans_le (hZ_ge_M_all v hv)
  have hK_nn : ∀ v ∈ V, ∀ w, 0 ≤ K v w := fun v hv w => by
    dsimp only [K]; split_ifs
    · exact div_nonneg (hψ_pos w).le (hZ_pos v hv).le
    · exact le_rfl
  have hK_sum_V : ∀ v ∈ V, ∑ w ∈ V, K v w = 1 := fun v hv => by
    have h1 : ∑ w ∈ V, K v w = ∑ w ∈ puncture D V v b, ψ w / Z v := by
      dsimp only [K]; rw [← sum_filter]
      congr 1; ext w; simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨puncture_sub hv h, h⟩⟩
    rw [h1, ← sum_div, div_self (hZ_pos v hv).ne']
  -- Helper: `Z` lower bound on any `v ∈ V \ (F_full \ V1Clean)` with `E_card ≤ 3` & `k_wide ≤ 1` from `layer_system_fan_profile_even_6000`!
  have hZ_profile : ∀ v ∈ V \ (F_full D V q \ V1Clean D V q), E_card_of v ≤ 3 → k_wide_of v ≤ 1 →
      let c1 := c1_of v
      let m := (Starts_of v).card
      let E_ext := ((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1)
      let errB := 2 * (E_ext + 2 * (Wide_of v).card)
      (c1 = 0 → m = 0) ∧
      (1 ≤ c1 → 1 ≤ m ∧ m ≤ c1 ∧ m + c1 ≤ b) ∧
      (∀ (A_top : Finset ℕ), A_top ⊆ bfs D V v b ∩ F_full D V q →
        ((puncture D V v b).card : ℝ) + (if v ∈ V1Clean D V q then eps * ((b : ℝ) - 1) else 0) +
          2 * (c1 : ℝ) + 2 * ((A_top.card : ℝ) / (r : ℝ)) -
          (1 + 13 / (b : ℝ)) * ((m : ℝ) / (b : ℝ)) - (errB : ℝ) / (b : ℝ) +
          αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) +
          (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ) ≤ Z v) := by
    intro v hvA hE3 hW1 c1 m E_ext errB
    obtain ⟨hsub, hdisj, hstep, hpar, hL1, ⟨hdj_ep, hpunc_eq⟩, _⟩ := hlayer_axioms v hvA
    have hkw_eq : (Wide_of v).card = k_wide_of v := by
      dsimp only [k_wide_of]; rw [ite_eq_right (mem_sdiff.mp hvA).2]
    have hNnd_eq : N_nd_of v = (((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q).card := by
      dsimp only [N_nd_of]; rw [ite_eq_right (mem_sdiff.mp hvA).2]
    have hc1_eq : c1 = layerFanDeltaCount D V q 3 (extB v) b := by
      dsimp only [c1, c1_of]
      by_cases hv1 : v ∈ V1Clean D V q
      · rw [ite_eq_left hv1]
      · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
        rw [ite_eq_right hv1, dite_eq_right hvNotF]
    have hEext3 : E_ext ≤ 3 := (hEext_le v hvA).1.trans hE3
    obtain ⟨_, h0m, hposm, hFf_prof, hFW_prof⟩ :=
      layer_system_fan_profile_even_6000 (L := extB v) (q := q) (shift := shift_of v)
        hq6000 heven free reg (by dsimp only [shift_of]; split_ifs <;> omega)
        hsub hdisj hstep hL1 (fun z hz => hpar 1 le_rfl (by omega) z hz)
        (by dsimp only [E_ext] at hEext3; rwa [← hc1_eq]) (by dsimp only [Wide_of, b] at hkw_eq; omega)
    rw [← hc1_eq] at h0m hposm hFf_prof hFW_prof
    refine ⟨h0m, hposm, fun A_top hAtop => ?_⟩
    set S_lim := (Icc 1 (b - 1)).biUnion (extB v)
    have hSlim_sub : S_lim ⊆ puncture D V v b := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      rw [hpunc_eq]; exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hxi⟩)
    have hAtop_sub : A_top ⊆ puncture D V v b ∩ F_full D V q :=
      hAtop.trans (inter_subset_inter (fun x hx => mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩) Subset.rfl)
    have hXf_le : (q + 2) * c1 - m - min m (c1 - m) - errB + (if (Wide_of v).Nonempty then 0 else N_nd_of v) ≤
        (S_lim ∩ F_full D V q).card := by
      split_ifs
      · rw [Nat.add_zero]; exact (Nat.le_add_right _ _).trans hFf_prof
      · rw [hNnd_eq]; exact hFf_prof
    have hXfw_le : (q + 2) * c1 - m - errB + (if (Wide_of v).Nonempty then q - 10 else N_nd_of v) ≤
        (S_lim ∩ (F_full D V q ∪ F_weak_even D V q)).card := by
      rw [hNnd_eq]; exact hFW_prof
    by_cases hv1 : v ∈ V1Clean D V q
    · rw [ite_eq_left hv1]
      obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
      set A_int := puncture D (V1_N v) v (b - 1)
      have hPint_eq : P_int v = puncture D (V1_N v) v b := by dsimp only [P_int]; rw [ite_eq_left hv1]
      have hAint_sub : A_int ⊆ puncture D V v b ∩ F_full D V q := fun x hx =>
        mem_inter.mpr ⟨by rw [hpunc_eq, hPint_eq]; exact mem_union_right _ (puncture_mono (by omega) hx),
          fanN3_subset_F_full D V q (mem_fanN3 hfan (puncture_sub hvN hx))⟩
      have hdj_is : Disjoint A_int S_lim :=
        hdj_ep.symm.mono (by rw [hPint_eq]; exact puncture_mono (by omega))
          (biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right (by omega)))
      have hbfs_eq := (V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (by omega) le_rfl).2
      have hdj_it : Disjoint A_int A_top := disjoint_left.mpr fun x hx1 hx2 => by
        have hxB : x ∈ bfs D V v b := (mem_inter.mp (hAtop hx2)).1
        rw [hbfs_eq] at hxB
        rcases mem_union.mp hxB with hxN | hxT
        · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx1
          exact disjoint_left.mp (bfs_disj j b (by have := (mem_Icc.mp hj).2; omega)) hxj hxN
        · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, by dsimp only [extB]; rwa [ite_eq_left hv1]⟩)
            (by rw [hPint_eq]; exact puncture_mono (by omega) hx1)
      have hdj_st : Disjoint S_lim A_top := disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
        have hxB : x ∈ bfs D V v b := (mem_inter.mp (hAtop hx2)).1
        rw [hbfs_eq] at hxB
        rcases mem_union.mp hxB with hxN | hxT
        · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hxi⟩)
            (by rw [hPint_eq]; exact mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hxN⟩)
        · exact disjoint_left.mp (hdisj i b (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega))
            hxi (by dsimp only [extB]; rwa [ite_eq_left hv1])
      have hAint_ge : b - 1 ≤ A_int.card := by
        have := minFan3_internal_puncture_ge (by omega) free hfan hvN (b - 1) (by omega) (by dsimp only [b]; omega)
        dsimp only [A_int]; omega
      have hz := Z_ge_of_profile_even hq6000 heven hAint_sub hSlim_sub hAtop_sub hdj_is hdj_it hdj_st hAint_ge hXf_le hXfw_le
      have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
      rw [hbm1] at hz; exact hz
    · rw [ite_eq_right hv1]
      have hext_eq : extB v = bfs D V v := by dsimp only [extB]; rw [ite_eq_right hv1]
      have hdj_st : Disjoint S_lim A_top := disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
        exact disjoint_left.mp (hdisj i b (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega))
          hxi (by rw [hext_eq]; exact (mem_inter.mp (hAtop hx2)).1)
      have hz := Z_ge_of_profile_even (A_int := ∅) (base_int := 0) hq6000 heven (empty_subset _) hSlim_sub hAtop_sub
        (disjoint_empty_left _) (disjoint_empty_left _) hdj_st le_rfl hXf_le hXfw_le
      simp only [Nat.cast_zero, mul_zero] at hz; exact hz
  -- Helper: upper bound `Z v ≤ M + 3 * b + 2` on `F0`!
  have hZ_le_F0 : ∀ v ∈ F0, Z v ≤ M + 3 * (b : ℝ) + 2 := fun v hvF0 => by
    have hv0 : v ∈ V0 := (mem_inter.mp hvF0).1
    have hv1 : v ∈ V1Clean D V q := (mem_inter.mp hvF0).2
    have hvF : v ∈ F_full D V q := V1Clean_subset_F_full D V q hv1
    have hE0 : E_card_of v = 0 := (mem_filter.mp hv0).2.1
    have hc1_le := (huniv_floor v (mem_sdiff.mp (hV0_sub hv0)).1).1
    have hPb_le : (puncture D V v b).card ≤ b * r + b := by
      dsimp only [E_card_of] at hE0; rw [ite_eq_left hvF] at hE0; omega
    have hZ_ub : Z v ≤ ((puncture D V v b).card : ℝ) * (1 + eps) := by
      dsimp only [Z]
      calc ∑ u' ∈ puncture D V v b, ψ u'
          ≤ ∑ _u' ∈ puncture D V v b, (1 + eps) := sum_le_sum fun u' _ => hψ_le u'
        _ = ((puncture D V v b).card : ℝ) * (1 + eps) := by rw [sum_const, nsmul_eq_mul]
    have hPR : ((puncture D V v b).card : ℝ) ≤ M + (b : ℝ) := by
      have : ((puncture D V v b).card : ℝ) ≤ ((b * r + b : ℕ) : ℝ) := by exact_mod_cast hPb_le
      push_cast at this; dsimp only [M]; push_cast; linarith
    have hprod : (M + (b : ℝ)) * (1 + eps) ≤ M + 3 * (b : ℝ) + 2 := by
      rw [hMeq]; dsimp only [eps]
      have h1 : ((b : ℝ) * (2 * (b : ℝ) + 3) + (b : ℝ)) * (1 / ((b : ℝ) + 1)) ≤ 2 * (b : ℝ) + 2 := by
        rw [mul_one_div, div_le_iff₀ hb1pos]; nlinarith
      linarith
    nlinarith
  -- Helper: `C1` (`∀ v ∈ V0, M ≤ Z v`):
  have hC1 : ∀ v ∈ V0, M ≤ Z v := fun v hv0 => hZ_ge_M_all v (mem_sdiff.mp (hV0_sub hv0)).1
  -- Helper: `C2` (`∀ v ∈ V0, ∑ w ∈ P_int v, K v w ≤ (1 + eps) / (2 * b)`):
  have hC2 : ∀ v ∈ V0, ∑ w ∈ P_int v, K v w ≤ (1 + eps) / (2 * (b : ℝ)) := fun v hv0 => by
    have hvA := hV0_sub hv0
    by_cases hv1 : v ∈ V1Clean D V q
    · have hE0 : E_card_of v = 0 := (mem_filter.mp hv0).2.1
      have hPint_le : (P_int v).card ≤ b := by have := (hEext_le v hvA).2 hv1; omega
      have h1 : ∑ w ∈ P_int v, K v w ≤ ((P_int v).card : ℝ) * ((1 + eps) / M) := by
        calc ∑ w ∈ P_int v, K v w
            ≤ ∑ _w ∈ P_int v, ((1 + eps) / M) := sum_le_sum fun w _ => by
              dsimp only [K]; split_ifs
              · exact div_le_div₀ (by positivity) (hψ_le w) hMpos (hC1 v hv0)
              · positivity
          _ = ((P_int v).card : ℝ) * ((1 + eps) / M) := by rw [sum_const, nsmul_eq_mul]
      have hcardR : ((P_int v).card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hPint_le
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hcardR (by positivity))
      have h3 : (b : ℝ) * ((1 + eps) / M) ≤ (1 + eps) / (2 * (b : ℝ)) := by
        rw [hMeq, show (b : ℝ) * ((1 + eps) / ((b : ℝ) * (2 * (b : ℝ) + 3))) = (1 + eps) / (2 * (b : ℝ) + 3) by
          field_simp [hbpos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      exact h2.trans h3
    · have hP0 : P_int v = ∅ := by dsimp only [P_int]; rw [ite_eq_right hv1]
      rw [hP0, sum_empty]; positivity
  -- Helper: `C3` (`∀ v ∈ V0, K(v, F_core) - 1 / b ≤ (1 / b) * ∑ extB ∩ F_core / r`):
  have hC3 : ∀ v ∈ V0, (∑ w ∈ F_core, K v w) - 1 / (b : ℝ) ≤
      (1 / (b : ℝ)) * ∑ t ∈ Icc 1 b, ((extB v t ∩ F_core).card : ℝ) / (r : ℝ) := by
    intro v hv0
    have hvA := hV0_sub hv0
    have hvV := (mem_sdiff.mp hvA).1
    obtain ⟨_, hdisj, _, _, _, ⟨hdj_ep, hpunc_eq⟩, _⟩ := hlayer_axioms v hvA
    set S_core := (((Icc 1 b).biUnion (extB v)) ∩ F_core).card
    have hScore_eq : ((1 / (b : ℝ)) * ∑ t ∈ Icc 1 b, ((extB v t ∩ F_core).card : ℝ) / (r : ℝ)) = (S_core : ℝ) / M := by
      have hcard_biU : S_core = ∑ t ∈ Icc 1 b, (extB v t ∩ F_core).card := by
        dsimp only [S_core]; rw [biUnion_inter, card_biUnion fun i hi j hj hne =>
          (hdisj i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne).mono inter_subset_left inter_subset_left]
      rw [hcard_biU, ← sum_div, hM_br]; push_cast; ring
    rw [hScore_eq]
    have hK_eq : ∑ w ∈ F_core, K v w = (1 + eps) * ((puncture D V v b ∩ F_core).card : ℝ) / Z v := by
      have h1 : ∑ w ∈ F_core, K v w = ∑ w ∈ puncture D V v b ∩ F_core, (1 + eps) / Z v := by
        dsimp only [K]; rw [← sum_filter]
        have hflt : F_core.filter (fun w => w ∈ puncture D V v b) = puncture D V v b ∩ F_core := by
          ext w; simp [mem_filter, mem_inter, and_comm]
        rw [hflt]; refine sum_congr rfl fun w hw => ?_
        dsimp only [ψ]; rw [ite_eq_left (V1Clean_subset_F_full D V q (mem_inter.mp hw).2)]
      rw [h1, sum_const, nsmul_eq_mul]; ring
    rw [hK_eq]
    have hScore_leM : S_core ≤ b * r := by
      calc S_core ≤ ((Icc 1 b).biUnion (extB v)).card := card_le_card inter_subset_left
        _ ≤ ∑ t ∈ Icc 1 b, (extB v t).card := card_biUnion_le
        _ ≤ ∑ _t ∈ Icc 1 b, r := sum_le_sum fun t ht => hext_Bhi v hv0 t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
        _ = b * r := by rw [sum_const, Nat.card_Icc, smul_eq_mul, show b + 1 - 1 = b by omega]
    have hScoreR_le : (S_core : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hScore_leM
    by_cases hv1 : v ∈ V1Clean D V q
    · have hE0 : E_card_of v = 0 := (mem_filter.mp hv0).2.1
      have hW0 : k_wide_of v = 0 := (mem_filter.mp hv0).2.2.1
      have hPint_le : (P_int v).card ≤ b := by have := (hEext_le v hvA).2 hv1; omega
      have hpunc_Fc : (puncture D V v b ∩ F_core).card ≤ b + S_core := by
        rw [hpunc_eq, union_inter_distrib_right, card_union_of_disjoint (hdj_ep.mono inter_subset_left inter_subset_left)]
        have : (P_int v ∩ F_core).card ≤ (P_int v).card := card_le_card inter_subset_left
        omega
      have hPFc_R : ((puncture D V v b ∩ F_core).card : ℝ) ≤ (b : ℝ) + (S_core : ℝ) := by exact_mod_cast hpunc_Fc
      rcases Nat.eq_zero_or_pos (c1_of v) with hc0 | hc_pos
      · -- `c1 = 0`: `S_core ≤ N_nd + |extB v b| ≤ 2 * b + r = 4 * b + 3`, so `((1 + eps)*b + eps*S_core) / M ≤ 1 / b`!
        have hFemp : F_of v = ∅ := by
          refine card_eq_zero.mp ?_
          have hc1_eq : c1_of v = (F_of v).card := by dsimp only [c1_of]; rw [ite_eq_left hv1]; rfl
          omega
        have hNnd_le : N_nd_of v ≤ 2 * b := (mem_filter.mp hv0).2.2.2
        dsimp only [N_nd_of] at hNnd_le; rw [ite_eq_right (mem_sdiff.mp hvA).2, hFemp, sdiff_empty] at hNnd_le
        have hScore_small : S_core ≤ 4 * b + 3 := by
          have hsub : ((Icc 1 b).biUnion (extB v)) ∩ F_core ⊆
              (((Icc 1 (b - 1)).biUnion (extB v)) ∩ F_full D V q) ∪ extB v b := fun x hx => by
            obtain ⟨hxU, hxFc⟩ := mem_inter.mp hx
            obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxU
            obtain ⟨ht1, htb⟩ := mem_Icc.mp ht
            by_cases htb_eq : t = b
            · exact mem_union_right _ (htb_eq ▸ hxt)
            · exact mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht1, by omega⟩, hxt⟩,
                V1Clean_subset_F_full D V q hxFc⟩)
          have hBb := hext_Bhi v hv0 b (by omega) le_rfl
          have := (card_le_card hsub).trans (card_union_le _ _); omega
        have hSc_R : (S_core : ℝ) ≤ 4 * (b : ℝ) + 3 := by exact_mod_cast hScore_small
        have hstep1 : (1 + eps) * ((puncture D V v b ∩ F_core).card : ℝ) / Z v ≤
            (1 + eps) * ((b : ℝ) + (S_core : ℝ)) / M :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPFc_R h1eps_pos.le) (hZ_pos v hvV).le).trans
            (div_le_div_of_nonneg_left (mul_nonneg h1eps_pos.le (add_nonneg hbpos.le (Nat.cast_nonneg _))) hMpos (hC1 v hv0))
        have hstep2 : (1 + eps) * ((b : ℝ) + (S_core : ℝ)) / M - (S_core : ℝ) / M ≤ 1 / (b : ℝ) := by
          rw [show (1 + eps) * ((b : ℝ) + (S_core : ℝ)) / M - (S_core : ℝ) / M =
            ((1 + eps) * (b : ℝ) + eps * (S_core : ℝ)) / M by ring]
          rw [hMeq, div_le_div_iff₀ (mul_pos hbpos (by linarith only [hbpos])) hbpos]
          have h1 : eps * (S_core : ℝ) ≤ 4 := by
            dsimp only [eps]; rw [one_div_mul_eq_div, div_le_iff₀ hb1pos]; linarith
          have h2 : eps * (b : ℝ) ≤ 1 := by
            dsimp only [eps]; rw [one_div_mul_eq_div, div_le_iff₀ hb1pos]; linarith
          nlinarith only [h1, h2, hbR, hbpos]
        linarith
      · -- `1 ≤ c1_of v`: `Z v ≥ M + b`, so `(1 + eps)*(b + S)/Z - S/M ≤ eps*(b + M)/M < 1 / b`!
        obtain ⟨_, hposm, hZp⟩ := hZ_profile v hvA (by omega) (by omega)
        obtain ⟨_, hm_c1, hm_sum⟩ := hposm hc_pos
        have hZ_mb : M + (b : ℝ) ≤ Z v := by
          have hz0 := hZp ∅ (empty_subset _)
          rw [ite_eq_left hv1] at hz0
          have hEext0 : ((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v) = 0 := by
            have := (hEext_le v hvA).1; omega
          have hW_card0 : (Wide_of v).card = 0 := by
            have := hW0; dsimp only [k_wide_of] at this; rw [ite_eq_right (mem_sdiff.mp hvA).2] at this; exact this
          have hPb_ge := (huniv_floor v hvV).2.1
          rw [ite_eq_left (V1Clean_subset_F_full D V q hv1)] at hPb_ge
          have hP_R : M + ((b : ℝ) - 1) - (c1_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
            have h1 : ((b * r + (b - 1) - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb_ge
            have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
            have h3 := nat_sub_cast_ge_real b 1
            push_cast at h2 h3; dsimp only [M]; push_cast; linarith
          have hbm1 : 1 - 2 / (b : ℝ) ≤ eps * ((b : ℝ) - 1) := by
            dsimp only [eps]; rw [one_div_mul_eq_div, le_div_iff₀ hb1pos]
            have hid : (1 - 2 / (b : ℝ)) * ((b : ℝ) + 1) = (b : ℝ) - 1 - 2 / (b : ℝ) := by field_simp [hbpos.ne']; ring
            rw [hid]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
          have hm_half : ((Starts_of v).card : ℝ) / (b : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hbpos]; have : 2 * (Starts_of v).card ≤ b := by omega
            have hR : ((2 * (Starts_of v).card : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
            push_cast at hR; linarith
          have hc1_ge1 : (1 : ℝ) ≤ (c1_of v : ℝ) := by exact_mod_cast hc_pos
          have hX1 : 0 ≤ αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) :=
            mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
          have hX2 : 0 ≤ (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ) :=
            mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hbpos.le) heps_pos.le) (Nat.cast_nonneg _)
          have herr0 : ((2 * ((((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v)) +
              2 * (Wide_of v).card) : ℕ) : ℝ) = 0 := by rw [hEext0, hW_card0]; simp
          rw [herr0, zero_div, card_empty, Nat.cast_zero, zero_div, mul_zero] at hz0
          have h13 : (1 + 13 / (b : ℝ)) * (((Starts_of v).card : ℝ) / (b : ℝ)) ≤ 3 / 4 := by
            have h13_le : 13 / (b : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hbpos]; linarith
            have hm_nn : (0 : ℝ) ≤ ((Starts_of v).card : ℝ) / (b : ℝ) := div_nonneg (Nat.cast_nonneg _) hbpos.le
            nlinarith only [h13_le, hm_half, hm_nn]
          have h2b : 2 / (b : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hbpos]; linarith
          linarith
        have hMb_pos : 0 < M + (b : ℝ) := add_pos hMpos hbpos
        have h1 : (1 + eps) * ((puncture D V v b ∩ F_core).card : ℝ) / Z v ≤
            (1 + eps) * ((b : ℝ) + (S_core : ℝ)) / (M + (b : ℝ)) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPFc_R h1eps_pos.le) (hZ_pos v hvV).le).trans
            (div_le_div_of_nonneg_left (mul_nonneg h1eps_pos.le (add_nonneg hbpos.le (Nat.cast_nonneg _))) hMb_pos hZ_mb)
        have h2 : (1 + eps) * ((b : ℝ) + (S_core : ℝ)) / (M + (b : ℝ)) - (S_core : ℝ) / M ≤ 1 / (b : ℝ) := by
          have hdiff : (1 + eps) * ((b : ℝ) + (S_core : ℝ)) / (M + (b : ℝ)) - (S_core : ℝ) / M =
              ((1 + eps) * (b : ℝ) * M + (S_core : ℝ) * (eps * M - (b : ℝ))) / (M * (M + (b : ℝ))) := by
            field_simp [hMpos.ne', hMb_pos.ne']; ring
          rw [hdiff, div_le_div_iff₀ (mul_pos hMpos hMb_pos) hbpos]
          have hepsM : 0 ≤ eps * M - (b : ℝ) := by
            rw [hMeq]; dsimp only [eps]; rw [sub_nonneg, one_div_mul_eq_div, le_div_iff₀ hb1pos]; nlinarith only [hbR]
          have hnum : (1 + eps) * (b : ℝ) * M + (S_core : ℝ) * (eps * M - (b : ℝ)) ≤
              (1 + eps) * (b : ℝ) * M + M * (eps * M - (b : ℝ)) := by nlinarith only [hScoreR_le, hepsM]
          have hnum_id : (1 + eps) * (b : ℝ) * M + M * (eps * M - (b : ℝ)) = eps * M * ((b : ℝ) + M) := by ring
          have hfin : eps * M * ((b : ℝ) + M) * (b : ℝ) ≤ M * (M + (b : ℝ)) := by
            have hepsb : eps * (b : ℝ) ≤ 1 := by
              dsimp only [eps]; rw [one_div_mul_eq_div, div_le_iff₀ hb1pos]; linarith
            have hMb_nn : 0 ≤ M * ((b : ℝ) + M) := (mul_pos hMpos (add_pos hbpos hMpos)).le
            have hid : eps * M * ((b : ℝ) + M) * (b : ℝ) = (eps * (b : ℝ)) * (M * ((b : ℝ) + M)) := by ring
            have hid2 : M * (M + (b : ℝ)) = M * ((b : ℝ) + M) := by ring
            nlinarith only [hepsb, hMb_nn, hid, hid2]
          nlinarith only [hnum, hnum_id, hfin, hbpos]
        linarith
    · have hP0 : P_int v = ∅ := by dsimp only [P_int]; rw [ite_eq_right hv1]
      rw [hP0, union_empty] at hpunc_eq
      have hcard_eq : (puncture D V v b ∩ F_core).card = S_core := by rw [hpunc_eq]
      rw [hcard_eq]
      have h1 : (1 + eps) * (S_core : ℝ) / Z v ≤ (1 + eps) * (S_core : ℝ) / M :=
        div_le_div_of_nonneg_left (mul_nonneg h1eps_pos.le (Nat.cast_nonneg _)) hMpos (hC1 v hv0)
      have h2 : (1 + eps) * (S_core : ℝ) / M - (S_core : ℝ) / M ≤ 1 / (b : ℝ) := by
        rw [show (1 + eps) * (S_core : ℝ) / M - (S_core : ℝ) / M = eps * ((S_core : ℝ) / M) by ring]
        have hle1 : (S_core : ℝ) / M ≤ 1 := by rw [div_le_one hMpos]; exact hScoreR_le
        have heps_le : eps ≤ 1 / (b : ℝ) := by dsimp only [eps]; exact one_div_le_one_div_of_le hbpos (by linarith)
        have hdiv_nn : 0 ≤ (S_core : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hMpos.le
        nlinarith only [hle1, heps_le, heps_pos, hdiv_nn]
      linarith
  -- Helper: `C4` (`∀ v ∈ V0, ∑ geomWeight * (extB ∩ F_core / r) ≤ geomPot v`):
  have hC4 : ∀ v ∈ V0, ∑ t ∈ Icc 1 b, geomWeight b t * (((extB v t ∩ F_core).card : ℝ) / (r : ℝ)) ≤
      geomPot D V F_core b r v := fun v hv0 => by
    unfold geomPot
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (geomWeight_pos (by omega)).le
    unfold fFrac
    refine le_min ?_ ?_
    · rw [div_le_one hrpos]
      exact_mod_cast (card_le_card inter_subset_left).trans (hext_Bhi v hv0 t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2)
    · have hsub_t : extB v t ⊆ bfs D V v t := by
        dsimp only [extB]; split_ifs with hv1
        · obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
          rw [(V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (mem_Icc.mp ht).1 (mem_Icc.mp ht).2).2]
          exact subset_union_right
        · exact Subset.rfl
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (inter_subset_inter hsub_t Subset.rfl))) hrpos.le
  -- Helper: `C5` & `C6` (`∀ v ∈ Vmid_fan ∪ Vmid_nonfan, K(v, F_core) - 10 / b ≤ (1 / b) * geomPot v`):
  have hPhi_Vmid : ∀ v ∈ V \ (F_full D V q \ V1Clean D V q), E_card_of v ≤ 3 → k_wide_of v ≤ 3 →
      (∑ w ∈ F_core, K v w) - 10 / (b : ℝ) ≤ (1 / (b : ℝ)) * geomPot D V F_core b r v := by
    intro v hvA hE3 hW3
    have hvV := (mem_sdiff.mp hvA).1
    obtain ⟨hsub, hdisj, hstep, _, hL1, _, hfl⟩ := hlayer_axioms v hvA
    have hc1_eq : c1_of v = layerFanDeltaCount D V q 3 (extB v) b := by
      dsimp only [c1_of]
      by_cases hv1 : v ∈ V1Clean D V q
      · rw [ite_eq_left hv1]
      · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
        rw [ite_eq_right hv1, dite_eq_right hvNotF]
    have hEext3 := (hEext_le v hvA).1.trans hE3
    have hW3' : (Wide_of v).card ≤ 3 := by dsimp only [k_wide_of] at hW3; rw [ite_eq_right (mem_sdiff.mp hvA).2] at hW3; exact hW3
    obtain ⟨_, _, hint, hbad_c⟩ :=
      bounded_excess_layer_structure_even (L := extB v) (q := q) (shift := shift_of v) (b_lim := b)
        hq6000 heven free reg (by dsimp only [shift_of]; split_ifs <;> omega) (by omega) le_rfl
        hsub hdisj hstep hL1 hfl (by rwa [← hc1_eq]) hW3'
    set Bad := (Icc 2 b).filter (fun i =>
      (extB v i).card ≠ if HasMinFanDelta D V q 3 (extB v (i - 1)) (extB v i) then q + 2 else q + 3)
    have hBad9 : Bad.card ≤ 9 := by
      dsimp only at hbad_c; dsimp only [Bad, Wide_of] at hbad_c hEext3 hW3' ⊢; omega
    -- Bound `∑ s ∈ Icc 1 b, ((bfs D V v s).card - r) ≤ b + 66`:
    have hexcess_sum : ∑ s ∈ Icc 1 b, ((bfs D V v s).card - r) ≤ b + 66 := by
      have hext_exc : ∑ s ∈ Icc 1 b, ((extB v s).card - r) ≤ 63 := by
        calc ∑ s ∈ Icc 1 b, ((extB v s).card - r)
            ≤ ∑ s ∈ Icc 1 b, (if s ∈ Bad then 7 else 0) := sum_le_sum fun s hs => by
              have hs1 := (mem_Icc.mp hs).1; have hsb := (mem_Icc.mp hs).2
              by_cases hsB : s ∈ Bad
              · rw [ite_eq_left hsB]
                have h := hint s s hs1 le_rfl hsb
                rw [Icc_self, singleton_biUnion, show s + 1 - s = 1 by omega, Nat.mul_one] at h
                dsimp only [r]; omega
              · rw [ite_eq_right hsB]
                rcases Nat.eq_or_lt_of_le hs1 with rfl | hs2
                · dsimp only [r]; omega
                · have heq : (extB v s).card = if HasMinFanDelta D V q 3 (extB v (s - 1)) (extB v s) then q + 2 else q + 3 := by
                    by_contra hne; exact hsB (mem_filter.mpr ⟨mem_Icc.mpr ⟨hs2, hsb⟩, hne⟩)
                  split_ifs at heq <;> dsimp only [r] <;> omega
          _ = 7 * ((Icc 1 b).filter (fun s => s ∈ Bad)).card := by
              rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ 63 := by
              have : ((Icc 1 b).filter (fun s => s ∈ Bad)).card ≤ 9 :=
                (card_le_card fun s hs => (mem_filter.mp hs).2).trans hBad9
              omega
      by_cases hv1 : v ∈ V1Clean D V q
      · obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
        have hPint_le : (P_int v).card ≤ b + 3 := ((hEext_le v hvA).2 hv1).trans (by omega)
        have hPint_sum : ∑ s ∈ Icc 1 b, (bfs D (V1_N v) v s).card = (P_int v).card := by
          dsimp only [P_int]; rw [ite_eq_left hv1, puncture_card]
        have hpt : ∀ s ∈ Icc 1 b, (bfs D V v s).card - r ≤ (bfs D (V1_N v) v s).card + ((extB v s).card - r) := fun s hs => by
          obtain ⟨hd, heq⟩ := V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
          have hcard : (bfs D V v s).card = (bfs D (V1_N v) v s).card + (extB v s).card := by
            dsimp only [extB]; rw [ite_eq_left hv1, heq, card_union_of_disjoint hd]
          omega
        calc ∑ s ∈ Icc 1 b, ((bfs D V v s).card - r)
            ≤ ∑ s ∈ Icc 1 b, ((bfs D (V1_N v) v s).card + ((extB v s).card - r)) := sum_le_sum hpt
          _ = (P_int v).card + ∑ s ∈ Icc 1 b, ((extB v s).card - r) := by rw [sum_add_distrib, hPint_sum]
          _ ≤ b + 66 := by omega
      · have hext_eq : extB v = bfs D V v := by dsimp only [extB]; rw [ite_eq_right hv1]
        rw [← hext_eq]; omega
    -- Hence `(1 / b) * geomPot v ≥ |P(v, b) ∩ F_core| / M - 1 / b`!
    have hPot_ge : ((puncture D V v b ∩ F_core).card : ℝ) / M - 1 / (b : ℝ) ≤
        (1 / (b : ℝ)) * geomPot D V F_core b r v := by
      have hsum_f : ((puncture D V v b ∩ F_core).card : ℝ) / M =
          (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, ((bfs D V v s ∩ F_core).card : ℝ) / (r : ℝ) := by
        have hc : (puncture D V v b ∩ F_core).card = ∑ s ∈ Icc 1 b, (bfs D V v s ∩ F_core).card := by
          unfold puncture; rw [biUnion_inter, card_biUnion fun i _ j _ hne => (bfs_disj i j hne).mono inter_subset_left inter_subset_left]
        rw [hc, ← sum_div, hM_br]; push_cast; ring
      have hpt_f : ∀ s ∈ Icc 1 b,
          ((bfs D V v s ∩ F_core).card : ℝ) / (r : ℝ) - (((bfs D V v s).card - r : ℕ) : ℝ) / (r : ℝ) ≤
          geomWeight b s * fFrac D V F_core r v s := fun s _ => by
        have hw1 : 1 ≤ geomWeight b s := geomWeight_ge_one (by omega)
        have hfnn : 0 ≤ fFrac D V F_core r v s := fFrac_nonneg D V F_core r v s
        have hstep : ((bfs D V v s ∩ F_core).card : ℝ) / (r : ℝ) - (((bfs D V v s).card - r : ℕ) : ℝ) / (r : ℝ) ≤
            fFrac D V F_core r v s := by
          unfold fFrac
          refine le_min ?_ ?_
          · rw [← sub_div, div_le_one hrpos]
            have h1 : (bfs D V v s ∩ F_core).card ≤ (bfs D V v s).card := card_le_card inter_subset_left
            have h2 := nat_sub_cast_ge_real (bfs D V v s).card r
            have h3 : ((bfs D V v s ∩ F_core).card : ℝ) ≤ ((bfs D V v s).card : ℝ) := by exact_mod_cast h1
            linarith
          · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ((bfs D V v s).card - r)) hrpos.le]
        nlinarith
      have hsum_g := sum_le_sum hpt_f
      rw [sum_sub_distrib, ← sum_div, ← sum_div] at hsum_g
      have hmul := mul_le_mul_of_nonneg_left hsum_g (div_nonneg zero_le_one hbpos.le)
      rw [mul_sub] at hmul
      have hexc_le : (1 / (b : ℝ)) * ((∑ s ∈ Icc 1 b, (((bfs D V v s).card - r : ℕ) : ℝ)) / (r : ℝ)) ≤ 1 / (b : ℝ) := by
        have h1 : (∑ s ∈ Icc 1 b, (((bfs D V v s).card - r : ℕ) : ℝ)) ≤ (b : ℝ) + 66 := by exact_mod_cast hexcess_sum
        have h2 : ((b : ℝ) + 66) / (r : ℝ) ≤ 1 := by rw [div_le_one hrpos, hrR]; linarith
        have h3 : (∑ s ∈ Icc 1 b, (((bfs D V v s).card - r : ℕ) : ℝ)) / (r : ℝ) ≤ 1 :=
          (div_le_div_of_nonneg_right h1 hrpos.le).trans h2
        nlinarith only [h3, div_nonneg zero_le_one hbpos.le]
      rw [hsum_f, ← sum_div]; unfold geomPot; linarith
    -- Compare `K(v, F_core)` to `|P ∩ F_core| / M`:
    have hK_le1 : ∑ w ∈ F_core, K v w ≤ 1 := by
      have h1 := sum_le_sum_of_subset_of_nonneg ((V1Clean_subset_F_full D V q).trans (F_full_subset D V q))
        fun w _ _ => hK_nn v hvV w
      linarith [hK_sum_V v hvV]
    by_cases hbig : M ≤ ((puncture D V v b ∩ F_core).card : ℝ)
    · have hge1 : 1 ≤ ((puncture D V v b ∩ F_core).card : ℝ) / M := by rw [one_le_div hMpos]; exact hbig
      have : 1 / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
      linarith
    · push Not at hbig
      have hK_eq : ∑ w ∈ F_core, K v w = (1 + eps) * ((puncture D V v b ∩ F_core).card : ℝ) / Z v := by
        have h1 : ∑ w ∈ F_core, K v w = ∑ w ∈ puncture D V v b ∩ F_core, (1 + eps) / Z v := by
          dsimp only [K]; rw [← sum_filter]
          have hflt : F_core.filter (fun w => w ∈ puncture D V v b) = puncture D V v b ∩ F_core := by
            ext w; simp [mem_filter, mem_inter, and_comm]
          rw [hflt]; refine sum_congr rfl fun w hw => ?_
          dsimp only [ψ]; rw [ite_eq_left (V1Clean_subset_F_full D V q (mem_inter.mp hw).2)]
        rw [h1, sum_const, nsmul_eq_mul]; ring
      have h1 : ∑ w ∈ F_core, K v w ≤ (1 + eps) * (((puncture D V v b ∩ F_core).card : ℝ) / M) := by
        rw [hK_eq, ← mul_div_assoc]
        exact div_le_div_of_nonneg_left
          (mul_nonneg h1eps_pos.le (Nat.cast_nonneg (puncture D V v b ∩ F_core).card))
          hMpos (hZ_ge_M_all v hvV)
      have hdiv_le1 : ((puncture D V v b ∩ F_core).card : ℝ) / M ≤ 1 := by rw [div_le_one hMpos]; exact hbig.le
      have hdiv_nn : 0 ≤ ((puncture D V v b ∩ F_core).card : ℝ) / M := div_nonneg (Nat.cast_nonneg _) hMpos.le
      have heps_le : eps ≤ 1 / (b : ℝ) := by dsimp only [eps]; exact one_div_le_one_div_of_le hbpos (by linarith)
      have h9b : 0 ≤ 8 / (b : ℝ) := div_nonneg (by norm_num) hbpos.le
      have hmul_eps : eps * (((puncture D V v b ∩ F_core).card : ℝ) / M) ≤ 1 / (b : ℝ) := by
        nlinarith only [hdiv_le1, hdiv_nn, heps_le, heps_pos]
      linarith [h1, hmul_eps, hPot_ge, h9b, show 1 / (b : ℝ) + 1 / (b : ℝ) + 8 / (b : ℝ) = 10 / (b : ℝ) by ring]
  have hC5 : ∀ v ∈ Vmid_fan, (∑ w ∈ F_core, K v w) - 10 / (b : ℝ) ≤ (1 / (b : ℝ)) * geomPot D V F_core b r v := by
    intro v hv
    have hv1 : v ∈ V1Clean D V q := hVmf_sub hv
    have hvV : v ∈ V := F_full_subset D V q (V1Clean_subset_F_full D V q hv1)
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := mem_sdiff.mpr ⟨hvV, fun h => (mem_sdiff.mp h).2 hv1⟩
    have hvNotB : v ∉ Vbig := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2
    have hvNotH : v ∉ Vhi := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
    have hE3 : E_card_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inl (by omega)⟩)
    have hW3 : k_wide_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inr (Or.inr (by omega))⟩)
    exact hPhi_Vmid v hvA hE3 hW3
  have hC6 : ∀ v ∈ Vmid_nonfan, (∑ w ∈ F_core, K v w) - 10 / (b : ℝ) ≤ (1 / (b : ℝ)) * geomPot D V F_core b r v := by
    intro v hv
    have hvNF : v ∈ V \ F_full D V q := hVmn_sub hv
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) :=
      mem_sdiff.mpr ⟨(mem_sdiff.mp hvNF).1, fun h => (mem_sdiff.mp hvNF).2 (mem_sdiff.mp h).1⟩
    have hvNotB : v ∉ Vbig := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2
    have hvNotH : v ∉ Vhi := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
    have hE3 : E_card_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inl (by omega)⟩)
    have hW3 : k_wide_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inr (Or.inr (by omega))⟩)
    exact hPhi_Vmid v hvA hE3 hW3
  -- Helper: `C7` & `C8` on `F0 = V0 ∩ V1Clean`!
  have hC78 : (∀ v ∈ F0, -2 * yF v + gQuarter (∑ w ∈ V \ F_full D V q, K v w) -
        (1 / 4 + 13 / (b : ℝ)) * u v - 10 / (b : ℝ) ≤ L v) ∧
      (∀ v ∈ F0, u v ≤ (∑ w ∈ V \ F_full D V q, K v w) + 4 / (b : ℝ)) := by
    have hboth : ∀ v ∈ F0, (-2 * yF v + gQuarter (∑ w ∈ V \ F_full D V q, K v w) -
          (1 / 4 + 13 / (b : ℝ)) * u v - 10 / (b : ℝ) ≤ L v) ∧
        (u v ≤ (∑ w ∈ V \ F_full D V q, K v w) + 4 / (b : ℝ)) := by
      intro v hvF0
      have hv0 : v ∈ V0 := (mem_inter.mp hvF0).1
      have hv1 : v ∈ V1Clean D V q := (mem_inter.mp hvF0).2
      have hvF : v ∈ F_full D V q := V1Clean_subset_F_full D V q hv1
      have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := hV0_sub hv0
      have hvV : v ∈ V := (mem_sdiff.mp hvA).1
      have hspec0 := (mem_filter.mp hv0).2
      have hE0 : E_card_of v = 0 := hspec0.1
      have hW0 : k_wide_of v = 0 := hspec0.2.1
      have hNnd_le : N_nd_of v ≤ 2 * b := hspec0.2.2
      obtain ⟨hsub, hdisj, _, _, _, ⟨hdj_ep, hpunc_eq⟩, _⟩ := hlayer_axioms v hvA
      obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
      have hc1_le := (huniv_floor v hvV).1
      have hc1_eq : c1_of v = (F_of v).card := by dsimp only [c1_of]; rw [ite_eq_left hv1]; rfl
      have hEext0 : ((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v) = 0 := by
        have := (hEext_le v hvA).1; omega
      have hW_card0 : (Wide_of v).card = 0 := by
        have := hW0; dsimp only [k_wide_of] at this; rw [ite_eq_right (mem_sdiff.mp hvA).2] at this; exact this
      have hPint_eq : (P_int v).card = b := by
        have h1 := (hEext_le v hvA).2 hv1
        have h2 := minFan3_internal_puncture_ge (by omega) free hfan hvN b (by omega) (by dsimp only [b]; omega)
        dsimp only [P_int] at h1 ⊢; rw [ite_eq_left hv1] at h1 ⊢; omega
      obtain ⟨h0m, hposm, hZp⟩ := hZ_profile v hvA (by omega) (by omega)
      have hu_eq : u v = ((Starts_of v).card : ℝ) / (b : ℝ) := by
        dsimp only [u]; rw [ite_eq_left ⟨mem_union_left _ hv0, by omega⟩]
      set s_c : ℝ := ((b : ℝ) - (c1_of v : ℝ)) / (b : ℝ)
      have hsc0 : 0 ≤ s_c := by
        dsimp only [s_c]
        have hc1_leR : (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : c1_of v ≤ b)
        exact div_nonneg (by linarith only [hc1_leR]) hbpos.le
      have hsc1 : s_c ≤ 1 := by
        dsimp only [s_c]; rw [div_le_one hbpos]; linarith [Nat.cast_nonneg (α := ℝ) (c1_of v)]
      have hu0 : 0 ≤ u v := hu_nn v hvV
      have hu_min : u v ≤ min s_c (1 - s_c) := by
        rw [hu_eq]
        have h1mc : 1 - s_c = (c1_of v : ℝ) / (b : ℝ) := by dsimp only [s_c]; rw [sub_div, div_self hbpos.ne']; ring
        rw [h1mc]
        rcases Nat.eq_zero_or_pos (c1_of v) with hc0 | hcpos
        · rw [h0m hc0, hc0, Nat.cast_zero, zero_div]; exact le_min hsc0 le_rfl
        · obtain ⟨_, hm_le, hm_sum⟩ := hposm hcpos
          refine le_min ?_ ?_
          · dsimp only [s_c]; refine div_le_div_of_nonneg_right ?_ hbpos.le
            have hR : ((Starts_of v).card : ℝ) + (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm_sum
            linarith
          · exact div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hbpos.le
      have hu1 : u v ≤ 1 := (hu_min.trans (min_le_left _ _)).trans hsc1
      -- Apply `L_psi_F0_clean_lb` with `δ_ext := 1 - yF v = (extB v b ∩ F_full).card / r`:
      set δ_ext : ℝ := ((extB v b ∩ F_full D V q).card : ℝ) / (r : ℝ)
      have hδ0 : 0 ≤ δ_ext := div_nonneg (Nat.cast_nonneg _) hrpos.le
      have hδ1 : δ_ext ≤ 1 := by
        dsimp only [δ_ext]; rw [div_le_one hrpos]
        exact_mod_cast (card_le_card inter_subset_left).trans (hext_Bhi v hv0 b (by omega) le_rfl)
      have hAtop_sub : extB v b ∩ F_full D V q ⊆ bfs D V v b ∩ F_full D V q :=
        inter_subset_inter (by
          dsimp only [extB]; rw [ite_eq_left hv1, (V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (by omega) le_rfl).2]
          exact subset_union_right) Subset.rfl
      have hPb_ge := (huniv_floor v hvV).2.1
      rw [ite_eq_left hvF] at hPb_ge
      have hPb_eq_nat : (puncture D V v b).card = b * r + (b - 1) - c1_of v := by
        dsimp only [E_card_of] at hE0; rw [ite_eq_left hvF] at hE0; omega
      have hP_R : M + ((b : ℝ) - 1) - (c1_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
        rw [hPb_eq_nat]
        have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
        have h3 := nat_sub_cast_ge_real b 1
        push_cast at h2 h3; dsimp only [M]; push_cast; linarith
      have hZ_clean : M + (b : ℝ) + (c1_of v : ℝ) + 2 * δ_ext - (1 + 13 / (b : ℝ)) * u v - 2 / (b : ℝ) ≤ Z v := by
        have hz := hZp (extB v b ∩ F_full D V q) hAtop_sub
        rw [ite_eq_left hv1] at hz
        have hbm1 : 1 - 2 / (b : ℝ) ≤ eps * ((b : ℝ) - 1) := by
          dsimp only [eps]; rw [one_div_mul_eq_div, le_div_iff₀ hb1pos]
          have hid : (1 - 2 / (b : ℝ)) * ((b : ℝ) + 1) = (b : ℝ) - 1 - 2 / (b : ℝ) := by field_simp [hbpos.ne']; ring
          rw [hid]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
        have herr0 : ((2 * ((((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v)) +
            2 * (Wide_of v).card) : ℕ) : ℝ) = 0 := by rw [hEext0, hW_card0]; simp
        have hX1 : 0 ≤ αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) :=
          mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
        have hX2 : 0 ≤ (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ) :=
          mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hbpos.le) heps_pos.le) (Nat.cast_nonneg _)
        rw [herr0, zero_div] at hz
        dsimp only [δ_ext] at *; rw [hu_eq]; linarith
      have hL_sc : -2 * yF v + gQuarter s_c - (1 / 4 + 13 / (b : ℝ)) * u v - 5 / (b : ℝ) ≤ L v := by
        have hbase := L_psi_F0_clean_lb (b := b) (c := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
          (Z_val := Z v) (δ_b := δ_ext) (u := u v) (by omega) hc1_le hδ0 hδ1 hu0 hu1
          (by dsimp only [M] at hP_R; rw [hr_eq_nat] at hP_R; exact hP_R)
          (by dsimp only [M] at hZ_clean; rw [hr_eq_nat] at hZ_clean; exact hZ_clean)
        have hcan := pointwise_F0_cancel (s := s_c) (u := u v) (ρ := 13 / (b : ℝ)) hu_min
        have hψv : ψ v = 1 + eps := by dsimp only [ψ]; rw [ite_eq_left hvF]
        have hMeq_nat : ((b * (2 * b + 3) : ℕ) : ℝ) = M := by dsimp only [M]; rw [hr_eq_nat]
        rw [hMeq_nat] at hbase
        dsimp only [L]; rw [hψv]; dsimp only at hbase; dsimp only [yF, δ_ext, s_c, eps] at hcan ⊢; linarith
      -- Compare `s_K := ∑ w ∈ V \ F_full, K v w` to `s_c`: `s_c - 4 / b ≤ s_K ≤ s_c + 2 / b`!
      set s_K : ℝ := ∑ w ∈ V \ F_full D V q, K v w
      have hsK0 : 0 ≤ s_K := sum_nonneg fun w _ => hK_nn v hvV w
      have hsK1 : s_K ≤ 1 := by
        have h1 : ∑ w ∈ V \ F_full D V q, K v w ≤ ∑ w ∈ V, K v w :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun w _ _ => hK_nn v hvV w
        dsimp only [s_K]; linarith [hK_sum_V v hvV]
      have hsK_ge_card : ((puncture D V v b \ F_full D V q).card : ℝ) / Z v ≤ s_K := by
        have hsub_s : puncture D V v b \ F_full D V q ⊆ V \ F_full D V q := sdiff_subset_sdiff (puncture_sub hvV) Subset.rfl
        have h1 : ∑ w ∈ puncture D V v b \ F_full D V q, (1 / Z v) ≤ s_K :=
          (sum_le_sum fun w hw => by
            dsimp only [K]; rw [ite_eq_left (mem_sdiff.mp hw).1]
            exact div_le_div_of_nonneg_right (hψ_ge1 w) (hZ_pos v hvV).le).trans
            (sum_le_sum_of_subset_of_nonneg hsub_s fun w _ _ => hK_nn v hvV w)
        rwa [sum_const, nsmul_eq_mul, mul_one_div] at h1
      have hsK_le_card : s_K ≤ (1 + eps) * ((puncture D V v b \ F_full D V q).card : ℝ) / Z v := by
        have h1 : s_K = ∑ w ∈ puncture D V v b \ F_full D V q, ψ w / Z v := by
          dsimp only [s_K, K]; rw [← sum_filter]
          congr 1; ext w; simp only [mem_filter, mem_sdiff]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨puncture_sub hvV h1, h2⟩, h1⟩⟩
        rw [h1]
        calc ∑ w ∈ puncture D V v b \ F_full D V q, ψ w / Z v
            ≤ ∑ _w ∈ puncture D V v b \ F_full D V q, ((1 + eps) / Z v) :=
              sum_le_sum fun w _ => div_le_div_of_nonneg_right (hψ_le w) (hZ_pos v hvV).le
          _ = (1 + eps) * ((puncture D V v b \ F_full D V q).card : ℝ) / Z v := by
              rw [sum_const, nsmul_eq_mul]; ring
      -- Bound `(puncture D V v b ∩ F_full).card` from BOTH sides!
      have hFf_ub : (puncture D V v b ∩ F_full D V q).card ≤ r * c1_of v + 5 * b + 3 := by
        have hsub_u : puncture D V v b ∩ F_full D V q ⊆
            P_int v ∪ (F_of v).biUnion (extB v) ∪ (((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q) ∪ extB v b := by
          intro x hx
          obtain ⟨hxP, hxF⟩ := mem_inter.mp hx
          rw [hpunc_eq] at hxP
          rcases mem_union.mp hxP with hxE | hxI
          · obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxE
            obtain ⟨ht1, htb⟩ := mem_Icc.mp ht
            by_cases htb_eq : t = b
            · exact mem_union_right _ (htb_eq ▸ hxt)
            · by_cases htF : t ∈ F_of v
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨t, htF, hxt⟩)))
              · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨t, mem_sdiff.mpr ⟨mem_Icc.mpr ⟨ht1, by omega⟩, htF⟩, hxt⟩, hxF⟩))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hxI))
        have hFbiU : ((F_of v).biUnion (extB v)).card ≤ r * c1_of v := by
          calc ((F_of v).biUnion (extB v)).card ≤ ∑ t ∈ F_of v, (extB v t).card := card_biUnion_le
            _ ≤ ∑ _t ∈ F_of v, r := sum_le_sum fun t ht => hext_Bhi v hv0 t (mem_Icc.mp (mem_filter.mp ht).1).1 (by have := (mem_Icc.mp (mem_filter.mp ht).1).2; omega)
            _ = r * c1_of v := by rw [sum_const, smul_eq_mul, Nat.mul_comm, ← hc1_eq]
        have hBb := hext_Bhi v hv0 b (by omega) le_rfl
        have hNnd' : (((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q).card ≤ 2 * b := by
          dsimp only [N_nd_of] at hNnd_le; rwa [ite_eq_right (mem_sdiff.mp hvA).2] at hNnd_le
        have h1 := (card_le_card hsub_u).trans (card_union_le _ _)
        have h2 := card_union_le (P_int v ∪ (F_of v).biUnion (extB v)) (((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q)
        have h3 := card_union_le (P_int v) ((F_of v).biUnion (extB v))
        dsimp only [r] at *; omega
      have hFf_lb : (b - 1) + (q + 1) * c1_of v ≤ (puncture D V v b ∩ F_full D V q).card := by
        have h := (huniv_floor v hvV).2.2.2.1; rw [ite_eq_left hvF] at h; omega
      have hsd := card_sdiff_add_card_inter (puncture D V v b) (F_full D V q)
      have hsdiff_lb : s_c * M - (5 * (b : ℝ) + 4) ≤ ((puncture D V v b \ F_full D V q).card : ℝ) := by
        have hnat : (b - c1_of v) * r ≤ (puncture D V v b \ F_full D V q).card + (5 * b + 4) := by
          have hmul : (b - c1_of v) * r + r * c1_of v = b * r := by
            rw [Nat.mul_comm r, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        have hR : ((b - c1_of v : ℕ) : ℝ) * (r : ℝ) ≤ ((puncture D V v b \ F_full D V q).card : ℝ) + (5 * (b : ℝ) + 4) := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at this; exact this
        have hid : ((b - c1_of v : ℕ) : ℝ) * (r : ℝ) = s_c * M := by
          rw [Nat.cast_sub (by omega : c1_of v ≤ b), hM_br]; dsimp only [s_c]
          rw [← mul_assoc, div_mul_cancel₀ _ hbpos.ne']
        linarith
      have hsdiff_ub : ((puncture D V v b \ F_full D V q).card : ℝ) ≤ s_c * M + (b : ℝ) := by
        have hnat : (puncture D V v b \ F_full D V q).card ≤ (b - c1_of v) * r + c1_of v := by
          have hmul : (b - c1_of v) * r + r * c1_of v = b * r := by
            rw [Nat.mul_comm r, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have hmul2 : r * c1_of v = (q + 1) * c1_of v + 2 * c1_of v := by dsimp only [r]; ring
          omega
        have hR : ((puncture D V v b \ F_full D V q).card : ℝ) ≤ ((b - c1_of v : ℕ) : ℝ) * (r : ℝ) + (c1_of v : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at this; exact this
        have hid : ((b - c1_of v : ℕ) : ℝ) * (r : ℝ) = s_c * M := by
          rw [Nat.cast_sub (by omega : c1_of v ≤ b), hM_br]; dsimp only [s_c]
          rw [← mul_assoc, div_mul_cancel₀ _ hbpos.ne']
        have hc1_leR : (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : c1_of v ≤ b)
        linarith
      -- Deduce `s_c - 4 / b ≤ s_K` AND `s_K ≤ s_c + 2 / b`!
      have hsc_le_sK : s_c - 4 / (b : ℝ) ≤ s_K := by
        have hZ_ub := hZ_le_F0 v hvF0
        have hZ_lb := hC1 v hv0
        have hnum : s_c * Z v - ((puncture D V v b \ F_full D V q).card : ℝ) ≤ 8 * (b : ℝ) + 6 := by
          nlinarith only [hZ_ub, hsdiff_lb, hsc0, hsc1]
        have hdiv : s_c - ((puncture D V v b \ F_full D V q).card : ℝ) / Z v ≤ (8 * (b : ℝ) + 6) / M := by
          have h1 : s_c - ((puncture D V v b \ F_full D V q).card : ℝ) / Z v =
              (s_c * Z v - ((puncture D V v b \ F_full D V q).card : ℝ)) / Z v := by
            rw [sub_div, mul_div_cancel_right₀ _ (hZ_pos v hvV).ne']
          rw [h1]
          exact (div_le_div_of_nonneg_right hnum (hZ_pos v hvV).le).trans
            (div_le_div_of_nonneg_left (by linarith only [hbpos]) hMpos hZ_lb)
        have h86 : (8 * (b : ℝ) + 6) / M ≤ 4 / (b : ℝ) := by
          rw [hMeq, div_le_div_iff₀ (mul_pos hbpos (by linarith only [hbpos])) hbpos]; nlinarith only [hbR]
        linarith
      have hsK_le_sc : s_K ≤ s_c + 2 / (b : ℝ) := by
        have h1 := hsK_le_card.trans (div_le_div_of_nonneg_left (mul_nonneg h1eps_pos.le (Nat.cast_nonneg _)) hMpos (hC1 v hv0))
        have h2 : (1 + eps) * ((puncture D V v b \ F_full D V q).card : ℝ) / M ≤
            (1 + eps) * (s_c + (b : ℝ) / M) := by
          have := mul_le_mul_of_nonneg_left hsdiff_ub h1eps_pos.le
          have h3 := div_le_div_of_nonneg_right this hMpos.le
          have hid : (1 + eps) * (s_c * M + (b : ℝ)) / M = (1 + eps) * (s_c + (b : ℝ) / M) := by
            rw [mul_div_assoc, add_div, mul_div_cancel_right₀ _ hMpos.ne']
          linarith
        have h3 : eps * s_c + (1 + eps) * ((b : ℝ) / M) ≤ 2 / (b : ℝ) := by
          have heps_le : eps ≤ 1 / (b : ℝ) := by dsimp only [eps]; exact one_div_le_one_div_of_le hbpos (by linarith)
          have hbM : (b : ℝ) / M ≤ 1 / (2 * (b : ℝ)) := by
            rw [hMeq, div_le_div_iff₀ (mul_pos hbpos (by linarith only [hbpos])) (by linarith only [hbpos])]; nlinarith only [hbR]
          have hbM0 : 0 ≤ (b : ℝ) / M := div_nonneg hbpos.le hMpos.le
          have heps1 : eps ≤ 1 := by dsimp only [eps]; rw [div_le_one hb1pos]; linarith
          have ha : eps * s_c ≤ 1 / (b : ℝ) := by nlinarith only [heps_le, heps_pos, hsc0, hsc1]
          have hb' : (1 + eps) * ((b : ℝ) / M) ≤ 1 / (b : ℝ) := by
            have : (1 + eps) * ((b : ℝ) / M) ≤ 2 * (1 / (2 * (b : ℝ))) := by nlinarith only [hbM, hbM0, heps1, heps_pos]
            linarith [show 2 * (1 / (2 * (b : ℝ))) = 1 / (b : ℝ) by ring]
          linarith [show 1 / (b : ℝ) + 1 / (b : ℝ) = 2 / (b : ℝ) by ring]
        linarith only [h1, h2, h3, show (1 + eps) * (s_c + (b : ℝ) / M) = s_c + eps * s_c + (1 + eps) * ((b : ℝ) / M) by ring]
      -- Compare `gQuarter s_K ≤ gQuarter s_c + 4 / b` (since `gQuarter` is monotone & `2`-Lipschitz!)
      have hgQ_cmp : gQuarter s_K - 4 / (b : ℝ) ≤ gQuarter s_c := by
        by_cases hle : s_K ≤ s_c
        · have := gQuarter_mono hsK0 hle hsc1
          have : 0 ≤ 4 / (b : ℝ) := div_nonneg (by norm_num) hbpos.le
          linarith
        · push Not at hle
          have hlip := gQuarter_lipschitz hsc0 hsc1 hsK0 hsK1 hle.le
          linarith [show 2 * (2 / (b : ℝ)) = 4 / (b : ℝ) by ring]
      exact ⟨by linarith [show 4 / (b : ℝ) + 5 / (b : ℝ) + 1 / (b : ℝ) = 10 / (b : ℝ) by ring, div_nonneg zero_le_one hbpos.le],
        by linarith [hu_min.trans (min_le_left _ _)]⟩
    exact ⟨fun v hv => (hboth v hv).1, fun v hv => (hboth v hv).2⟩
  -- Helper: `C9` (`V0 \ F0`), `C10` (`Vmid_nonfan`), `C11` (`hu_Vnf`), `C12` (`Vmid_fan`)!
  have hC9 : ∀ v ∈ V0 \ F0, 2 * δfull v - 1 / 4 - (5 / 8 + 13 / (b : ℝ)) * u v - 5 / (b : ℝ) ≤ L v := by
    intro v hv
    have hv0 : v ∈ V0 := (mem_sdiff.mp hv).1
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := hV0_sub hv0
    have hvV : v ∈ V := (mem_sdiff.mp hvA).1
    have hvNot1 : v ∉ V1Clean D V q := fun h1 => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hv0, h1⟩)
    have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hvNot1⟩)
    have hvNotW : v ∉ F_weak_even D V q := fun hW =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hv0).1).1).2 (mem_filter.mpr ⟨hvV, Or.inl hW⟩)
    have hE0 : E_card_of v = 0 := (mem_filter.mp hv0).2.1
    have hW0 : k_wide_of v = 0 := (mem_filter.mp hv0).2.2.1
    have hc1_le := (huniv_floor v hvV).1
    have hEext0 : ((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v) = 0 := by
      have := (hEext_le v hvA).1; omega
    have hW_card0 : (Wide_of v).card = 0 := by
      have := hW0; dsimp only [k_wide_of] at this; rw [ite_eq_right (mem_sdiff.mp hvA).2] at this; exact this
    obtain ⟨h0m, hposm, hZp⟩ := hZ_profile v hvA (by omega) (by omega)
    have hu_eq : u v = ((Starts_of v).card : ℝ) / (b : ℝ) := by
      dsimp only [u]; rw [ite_eq_left ⟨mem_union_left _ hv0, by omega⟩]
    set x_c : ℝ := (c1_of v : ℝ) / (b : ℝ)
    have hxc0 : 0 ≤ x_c := div_nonneg (Nat.cast_nonneg _) hbpos.le
    have hxc1 : x_c ≤ 1 := by
      dsimp only [x_c]; rw [div_le_one hbpos]; exact_mod_cast (by omega : c1_of v ≤ b)
    have hu0 : 0 ≤ u v := hu_nn v hvV
    have hu_min : u v ≤ min x_c (1 - x_c) := by
      rw [hu_eq]
      have h1x : 1 - x_c = ((b : ℝ) - (c1_of v : ℝ)) / (b : ℝ) := by dsimp only [x_c]; rw [sub_div, div_self hbpos.ne']
      rw [h1x]
      rcases Nat.eq_zero_or_pos (c1_of v) with hc0 | hcpos
      · rw [h0m hc0, hc0, Nat.cast_zero, zero_div, sub_zero]; exact le_min hxc0 (div_nonneg hbpos.le hbpos.le)
      · obtain ⟨_, hm_le, hm_sum⟩ := hposm hcpos
        have hR : ((Starts_of v).card : ℝ) + (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm_sum
        refine le_min (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hbpos.le)
          (div_le_div_of_nonneg_right (by linarith only [hR]) hbpos.le)
    have hu1 : u v ≤ 1 := (hu_min.trans (min_le_left _ _)).trans hxc1
    have hδ0 : 0 ≤ δfull v := div_nonneg (Nat.cast_nonneg _) hrpos.le
    have hδ1 : δfull v ≤ 1 := by
      dsimp only [δfull]; rw [div_le_one hrpos]
      have hext_eq : extB v b = bfs D V v b := by dsimp only [extB]; rw [ite_eq_right hvNot1]
      exact_mod_cast (card_le_card inter_subset_left).trans (hext_eq ▸ hext_Bhi v hv0 b (by omega) le_rfl)
    have hPb_ge := (huniv_floor v hvV).2.1; rw [ite_eq_right hvNotF] at hPb_ge
    have hP_R : M - (c1_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
      have h1 : ((b * r - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb_ge
      have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
      dsimp only [M]; linarith
    have hZ_clean : M + (c1_of v : ℝ) + 2 * δfull v - (1 + 13 / (b : ℝ)) * u v - 2 / (b : ℝ) ≤ Z v := by
      have hz := hZp (bfs D V v b ∩ F_full D V q) Subset.rfl
      rw [ite_eq_right hvNot1] at hz
      have herr0 : ((2 * ((((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v)) +
          2 * (Wide_of v).card) : ℕ) : ℝ) = 0 := by rw [hEext0, hW_card0]; simp
      have hX1 : 0 ≤ αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
      have hX2 : 0 ≤ (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hbpos.le) heps_pos.le) (Nat.cast_nonneg _)
      have h2b : 0 ≤ 2 / (b : ℝ) := by positivity
      rw [herr0, zero_div] at hz; rw [hu_eq]; dsimp only [δfull] at *; linarith
    have hbase := L_psi_nonfan_clean_lb (b := b) (c := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
      (Z_val := Z v) (δ_b := δfull v) (u := u v) (by omega) hc1_le hδ0 hδ1 hu0 hu1
      (by dsimp only [M] at hP_R; rw [hr_eq_nat] at hP_R; exact hP_R)
      (by dsimp only [M] at hZ_clean; rw [hr_eq_nat] at hZ_clean; exact hZ_clean)
    have hconv := (convex_penalty_nonfan hxc0 hxc1 hu0 hu_min (ρ := 13 / (b : ℝ))).1
    have hψv : ψ v = 1 := by dsimp only [ψ]; rw [ite_eq_right hvNotF, ite_eq_right hvNotW]
    have hMeq_nat : ((b * (2 * b + 3) : ℕ) : ℝ) = M := by dsimp only [M]; rw [hr_eq_nat]
    rw [hMeq_nat] at hbase
    have h2b : 0 ≤ 2 / (b : ℝ) := div_nonneg (by norm_num) hbpos.le
    dsimp only [L]; rw [hψv]; dsimp only at hbase; dsimp only [x_c] at hconv
    linarith [show 3 / (b : ℝ) + 2 / (b : ℝ) = 5 / (b : ℝ) by ring,
      show ((c1_of v : ℝ) / (b : ℝ)) ^ 2 / 4 = 1 / 4 * ((c1_of v : ℝ) / (b : ℝ)) ^ 2 by ring]
  -- Helper: `C11` (`∀ v ∈ (V0 \ F0) ∪ Vmid_nonfan, u v ≤ min K(v, F_full) (1 - K(v, F_full)) + 8 / b`):
  have hC11 : ∀ v ∈ (V0 \ F0) ∪ Vmid_nonfan,
      u v ≤ min (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w) + 8 / (b : ℝ) := by
    intro v hv
    have hvNotF : v ∉ F_full D V q := by
      rcases mem_union.mp hv with h0 | hmn
      · have hv0 := (mem_sdiff.mp h0).1
        have hv1 : v ∉ V1Clean D V q := fun h => (mem_sdiff.mp h0).2 (mem_inter.mpr ⟨hv0, h⟩)
        exact fun hF => (mem_sdiff.mp (hV0_sub hv0)).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
      · exact (mem_sdiff.mp (hVmn_sub hmn)).2
    have hvV : v ∈ V := by
      rcases mem_union.mp hv with h0 | hmn
      · exact (mem_sdiff.mp (hV0_sub (mem_sdiff.mp h0).1)).1
      · exact (mem_sdiff.mp (hVmn_sub hmn)).1
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := mem_sdiff.mpr ⟨hvV, fun h => hvNotF (mem_sdiff.mp h).1⟩
    have hvNotB : v ∉ Vbig := by
      rcases mem_union.mp hv with h0 | hmn
      · exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h0).1).1).1).2
      · exact (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hmn).1).1).2
    have hvNotH : v ∉ Vhi := by
      rcases mem_union.mp hv with h0 | hmn
      · exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp h0).1).1).2
      · exact (mem_sdiff.mp (mem_sdiff.mp hmn).1).2
    have hE3 : E_card_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inl (by omega)⟩)
    have hEfan_lt : E_fan_of v < 8 * b := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inr (Or.inl (by omega))⟩)
    have hKF0 : 0 ≤ ∑ w ∈ F_full D V q, K v w := sum_nonneg fun w _ => hK_nn v hvV w
    have hKF1 : ∑ w ∈ F_full D V q, K v w ≤ 1 := by
      have := sum_le_sum_of_subset_of_nonneg (F_full_subset D V q) fun w _ _ => hK_nn v hvV w
      linarith [hK_sum_V v hvV]
    by_cases hW1 : k_wide_of v ≤ 1
    · have hv_u : v ∈ V0 ∪ Vmid_nonfan := by
        rcases mem_union.mp hv with h | h
        · exact mem_union_left _ (mem_sdiff.mp h).1
        · exact mem_union_right _ h
      have hu_eq : u v = ((Starts_of v).card : ℝ) / (b : ℝ) := by
        dsimp only [u]; rw [ite_eq_left ⟨hv_u, hW1⟩]
      obtain ⟨h0m, hposm, _⟩ := hZ_profile v hvA hE3 hW1
      set x_c : ℝ := (c1_of v : ℝ) / (b : ℝ)
      have hc1_le := (huniv_floor v hvV).1
      have hu_xc : u v ≤ x_c := by
        rw [hu_eq]; dsimp only [x_c]
        rcases Nat.eq_zero_or_pos (c1_of v) with hc0 | hcpos
        · rw [h0m hc0, hc0, Nat.cast_zero, zero_div]
        · exact div_le_div_of_nonneg_right (by exact_mod_cast (hposm hcpos).2.1) hbpos.le
      have hu_1xc : u v ≤ 1 - x_c := by
        rw [hu_eq]
        have h1x : 1 - x_c = ((b : ℝ) - (c1_of v : ℝ)) / (b : ℝ) := by dsimp only [x_c]; rw [sub_div, div_self hbpos.ne']
        rw [h1x]
        rcases Nat.eq_zero_or_pos (c1_of v) with hc0 | hcpos
        · rw [h0m hc0, hc0, Nat.cast_zero, zero_div, sub_zero]; exact div_nonneg hbpos.le hbpos.le
        · have hR : ((Starts_of v).card : ℝ) + (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hposm hcpos).2.2
          exact div_le_div_of_nonneg_right (by linarith only [hR]) hbpos.le
      have hPb_ge := (huniv_floor v hvV).2.1; rw [ite_eq_right hvNotF] at hPb_ge
      have hPb_le : (puncture D V v b).card ≤ b * r + 3 := by
        dsimp only [E_card_of] at hE3; rw [ite_eq_right hvNotF] at hE3; omega
      have hZ_ub : Z v ≤ ((puncture D V v b).card : ℝ) * (1 + eps) := by
        dsimp only [Z]
        calc ∑ u' ∈ puncture D V v b, ψ u' ≤ ∑ _u' ∈ puncture D V v b, (1 + eps) := sum_le_sum fun u' _ => hψ_le u'
          _ = ((puncture D V v b).card : ℝ) * (1 + eps) := by rw [sum_const, nsmul_eq_mul]
      -- Side 1: `x_c - 8 / b ≤ K(v, F_full)`:
      have hside1 : x_c - 8 / (b : ℝ) ≤ ∑ w ∈ F_full D V q, K v w := by
        have hK_eq : ∑ w ∈ F_full D V q, K v w = (1 + eps) * ((puncture D V v b ∩ F_full D V q).card : ℝ) / Z v := by
          have h1 : ∑ w ∈ F_full D V q, K v w = ∑ w ∈ puncture D V v b ∩ F_full D V q, (1 + eps) / Z v := by
            dsimp only [K]; rw [← sum_filter]
            have hflt : (F_full D V q).filter (fun w => w ∈ puncture D V v b) = puncture D V v b ∩ F_full D V q := by
              ext w; simp [mem_filter, mem_inter, and_comm]
            rw [hflt]; refine sum_congr rfl fun w hw => by dsimp only [ψ]; rw [ite_eq_left (mem_inter.mp hw).2]
          rw [h1, sum_const, nsmul_eq_mul]; ring
        have hK_ge : ((puncture D V v b ∩ F_full D V q).card : ℝ) / ((puncture D V v b).card : ℝ) ≤
            ∑ w ∈ F_full D V q, K v w := by
          rw [hK_eq]
          have h1 : (1 + eps) * ((puncture D V v b ∩ F_full D V q).card : ℝ) / (((puncture D V v b).card : ℝ) * (1 + eps)) ≤
              (1 + eps) * ((puncture D V v b ∩ F_full D V q).card : ℝ) / Z v :=
            div_le_div_of_nonneg_left
              (mul_nonneg h1eps_pos.le (Nat.cast_nonneg (puncture D V v b ∩ F_full D V q).card))
              (hZ_pos v hvV) hZ_ub
          have hid : (1 + eps) * ((puncture D V v b ∩ F_full D V q).card : ℝ) / (((puncture D V v b).card : ℝ) * (1 + eps)) =
              ((puncture D V v b ∩ F_full D V q).card : ℝ) / ((puncture D V v b).card : ℝ) := by
            rw [mul_comm (1 + eps), mul_div_mul_right _ _ h1eps_pos.ne']
          rwa [hid] at h1
        have hFf_ge := (huniv_floor v hvV).2.2.2.1; rw [ite_eq_right hvNotF] at hFf_ge
        have hFf_R : (2 * (b : ℝ) + 1) * (c1_of v : ℝ) ≤ ((puncture D V v b ∩ F_full D V q).card : ℝ) := by
          have h1 : (((q + 1) * c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b ∩ F_full D V q).card : ℝ) := by
            exact_mod_cast (show (q + 1) * c1_of v ≤ (puncture D V v b ∩ F_full D V q).card by omega)
          have hqR : (q : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hb_eq.symm
          push_cast at h1; rw [hqR] at h1; linarith
        have hP_ubR : ((puncture D V v b).card : ℝ) ≤ M + 3 := by
          have : ((puncture D V v b).card : ℝ) ≤ ((b * r + 3 : ℕ) : ℝ) := by exact_mod_cast hPb_le
          push_cast at this; dsimp only [M]; push_cast; linarith
        have hP_lbR : M - (b : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
          have h1 : ((b * r - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb_ge
          have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
          have h3 : (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : c1_of v ≤ b)
          dsimp only [M]; linarith
        have hPpos : 0 < ((puncture D V v b).card : ℝ) := by rw [hMeq] at hP_lbR; nlinarith
        have hnum : x_c * ((puncture D V v b).card : ℝ) - ((puncture D V v b ∩ F_full D V q).card : ℝ) ≤ 2 * (b : ℝ) + 3 := by
          have hxc0 : 0 ≤ x_c := div_nonneg (Nat.cast_nonneg _) hbpos.le
          have hxc1 : x_c ≤ 1 := by dsimp only [x_c]; rw [div_le_one hbpos]; exact_mod_cast (by omega : c1_of v ≤ b)
          have hid : x_c * M = (2 * (b : ℝ) + 3) * (c1_of v : ℝ) := by
            dsimp only [x_c]; rw [hMeq, ← mul_assoc, div_mul_cancel₀ _ hbpos.ne', mul_comm]
          have hc1_leR : (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : c1_of v ≤ b)
          nlinarith only [hxc0, hxc1, hid, hc1_leR, hP_ubR, hFf_R]
        have hdiff : x_c - ((puncture D V v b ∩ F_full D V q).card : ℝ) / ((puncture D V v b).card : ℝ) ≤ 8 / (b : ℝ) := by
          have h1 : x_c - ((puncture D V v b ∩ F_full D V q).card : ℝ) / ((puncture D V v b).card : ℝ) =
              (x_c * ((puncture D V v b).card : ℝ) - ((puncture D V v b ∩ F_full D V q).card : ℝ)) / ((puncture D V v b).card : ℝ) := by
            rw [sub_div, mul_div_cancel_right₀ _ hPpos.ne']
          rw [h1]
          have hMb_pos : 0 < M - (b : ℝ) := by rw [hMeq]; nlinarith only [hbR]
          have h2 := (div_le_div_of_nonneg_right hnum hPpos.le).trans
            (div_le_div_of_nonneg_left (by linarith only [hbpos]) hMb_pos hP_lbR)
          have h3 : (2 * (b : ℝ) + 3) / (M - (b : ℝ)) ≤ 8 / (b : ℝ) := by
            rw [div_le_div_iff₀ hMb_pos hbpos, hMeq]; nlinarith only [hbR]
          linarith
        linarith
      -- Side 2: `1 - x_c - 8 / b ≤ 1 - K(v, F_full)`:
      have hside2 : (1 - x_c) - 8 / (b : ℝ) ≤ 1 - ∑ w ∈ F_full D V q, K v w := by
        have h1mK : 1 - ∑ w ∈ F_full D V q, K v w = ∑ w ∈ V \ F_full D V q, K v w := by
          have hun := union_sdiff_of_subset (F_full_subset D V q)
          have hsumV := hK_sum_V v hvV
          rw [← hun, sum_union disjoint_sdiff_self_right] at hsumV; linarith
        rw [h1mK]
        have hsK_ge : ((puncture D V v b \ F_full D V q).card : ℝ) / Z v ≤ ∑ w ∈ V \ F_full D V q, K v w := by
          have hsub_s : puncture D V v b \ F_full D V q ⊆ V \ F_full D V q := sdiff_subset_sdiff (puncture_sub hvV) Subset.rfl
          have h1 : ∑ w ∈ puncture D V v b \ F_full D V q, (1 / Z v) ≤ ∑ w ∈ V \ F_full D V q, K v w :=
            (sum_le_sum fun w hw => by
              dsimp only [K]; rw [ite_eq_left (mem_sdiff.mp hw).1]
              exact div_le_div_of_nonneg_right (hψ_ge1 w) (hZ_pos v hvV).le).trans
              (sum_le_sum_of_subset_of_nonneg hsub_s fun w _ _ => hK_nn v hvV w)
          rwa [sum_const, nsmul_eq_mul, mul_one_div] at h1
        have hFf_ub : (puncture D V v b ∩ F_full D V q).card ≤ (q + 1) * c1_of v + (r + 4) + 8 * b := by
          have hbc := hbfs_cap v hvV
          have hbfs_F : (bfs D V v b ∩ F_full D V q).card ≤ r + 4 :=
            (card_le_card inter_subset_left).trans (by omega)
          dsimp only [E_fan_of] at hEfan_lt; rw [ite_eq_right hvNotF] at hEfan_lt; omega
        have hsd := card_sdiff_add_card_inter (puncture D V v b) (F_full D V q)
        have hsdiff_lb : (1 - x_c) * M - (10 * (b : ℝ) + 7) ≤ ((puncture D V v b \ F_full D V q).card : ℝ) := by
          have hnat : (b - c1_of v) * r ≤ (puncture D V v b \ F_full D V q).card + (10 * b + 7) := by
            have hmul : (b - c1_of v) * r + r * c1_of v = b * r := by
              rw [Nat.mul_comm r, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have hmul2 : r * c1_of v = (q + 1) * c1_of v + 2 * c1_of v := by dsimp only [r]; ring
            dsimp only [r] at *; omega
          have hR : ((b - c1_of v : ℕ) : ℝ) * (r : ℝ) ≤ ((puncture D V v b \ F_full D V q).card : ℝ) + (10 * (b : ℝ) + 7) := by
            have := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at this; exact this
          have hid : ((b - c1_of v : ℕ) : ℝ) * (r : ℝ) = (1 - x_c) * M := by
            rw [Nat.cast_sub (by omega : c1_of v ≤ b), hM_br]; dsimp only [x_c]
            rw [sub_mul, sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hbpos.ne']
          linarith
        have hZ_le_M : Z v ≤ M + 2 * (b : ℝ) + 6 := by
          have hPR : ((puncture D V v b).card : ℝ) ≤ M + 3 := by
            have : ((puncture D V v b).card : ℝ) ≤ ((b * r + 3 : ℕ) : ℝ) := by exact_mod_cast hPb_le
            push_cast at this; dsimp only [M]; push_cast; linarith
          have h1 : (M + 3) * (1 + eps) ≤ M + 2 * (b : ℝ) + 6 := by
            rw [hMeq]; dsimp only [eps]
            have : ((b : ℝ) * (2 * (b : ℝ) + 3) + 3) * (1 / ((b : ℝ) + 1)) ≤ 2 * (b : ℝ) + 3 := by
              rw [mul_one_div, div_le_iff₀ hb1pos]; nlinarith only [hbR]
            linarith
          nlinarith only [hZ_ub, hPR, h1, h1eps_pos]
        have h1xc_le1 : 1 - x_c ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (c1_of v)) hbpos.le]
        have h1xc_nn : 0 ≤ 1 - x_c := by
          dsimp only [x_c]; rw [sub_nonneg, div_le_one hbpos]; exact_mod_cast (by omega : c1_of v ≤ b)
        have hnum : (1 - x_c) * Z v - ((puncture D V v b \ F_full D V q).card : ℝ) ≤ 12 * (b : ℝ) + 13 := by
          have hZ_ge := hZ_ge_M_all v hvV
          nlinarith only [hZ_le_M, hZ_ge, hsdiff_lb, h1xc_le1, h1xc_nn]
        have hdiff : (1 - x_c) - ((puncture D V v b \ F_full D V q).card : ℝ) / Z v ≤ 8 / (b : ℝ) := by
          have h1 : (1 - x_c) - ((puncture D V v b \ F_full D V q).card : ℝ) / Z v =
              ((1 - x_c) * Z v - ((puncture D V v b \ F_full D V q).card : ℝ)) / Z v := by
            rw [sub_div, mul_div_cancel_right₀ _ (hZ_pos v hvV).ne']
          rw [h1]
          have h2 := (div_le_div_of_nonneg_right hnum (hZ_pos v hvV).le).trans
            (div_le_div_of_nonneg_left (by linarith only [hbpos]) hMpos (hZ_ge_M_all v hvV))
          have h3 : (12 * (b : ℝ) + 13) / M ≤ 8 / (b : ℝ) := by
            rw [hMeq, div_le_div_iff₀ (mul_pos hbpos (by linarith only [hbpos])) hbpos]; nlinarith only [hbR]
          linarith
        linarith
      have hmin : min (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w) ≥ u v - 8 / (b : ℝ) :=
        le_min (by linarith) (by linarith)
      linarith
    · have hu0 : u v = 0 := by dsimp only [u]; rw [ite_eq_right (fun h => hW1 h.2)]
      rw [hu0]
      have : 0 ≤ min (∑ w ∈ F_full D V q, K v w) (1 - ∑ w ∈ F_full D V q, K v w) := le_min hKF0 (by linarith)
      have : 0 ≤ 8 / (b : ℝ) := by positivity
      linarith
  -- Reusable multi-WideFan11 (`2 ≤ k_wide`) `Z` lower bound on `V \ (F_full \ V1Clean)`:
  have hZ_multiW : ∀ v ∈ V \ (F_full D V q \ V1Clean D V q),
      let k := k_wide_of v
      ((puncture D V v b).card : ℝ) + (if v ∈ V1Clean D V q then eps * ((b : ℝ) - 1) else 0) +
        eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) + 2 * δfull v +
        αw * eps * ((k : ℝ) * (2 * (b : ℝ) - 10)) ≤ Z v := by
    intro v hvA k
    obtain ⟨_, hdisj, _, _, _, ⟨hdj_ep, hpunc_eq⟩, _⟩ := hlayer_axioms v hvA
    obtain ⟨S_F, S_W, hSF_sub, hSW_sub, hSFW_disj, hSF_card, hSW_card⟩ :=
      wideFan11_multi_F_and_W_disj hq6000 heven free reg hdisj
    set S_lim := (Icc 1 (b - 1)).biUnion (extB v)
    have hSlim_sub : S_lim ⊆ puncture D V v b := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      rw [hpunc_eq]; exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hxi⟩)
    set A_top := bfs D V v b ∩ F_full D V q
    have hAtop_sub : A_top ⊆ puncture D V v b ∩ F_full D V q :=
      inter_subset_inter (fun x hx => mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩) Subset.rfl
    have hc1_eq : (F_of v).card = c1_of v := by
      dsimp only [c1_of]
      by_cases hv1 : v ∈ V1Clean D V q
      · rw [ite_eq_left hv1]; rfl
      · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
        rw [ite_eq_right hv1, dite_eq_right hvNotF]; rfl
    have hk_eq : (Wide_of v).card = k := by dsimp only [k, k_wide_of]; rw [ite_eq_right (mem_sdiff.mp hvA).2]
    have htop_ge : 2 * δfull v ≤ eps * (A_top.card : ℝ) := by
      dsimp only [δfull, A_top]
      have h1 : 2 / (r : ℝ) ≤ eps := by dsimp only [eps]; rw [div_le_div_iff₀ hrpos hb1pos, hrR]; linarith
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (bfs D V v b ∩ F_full D V q).card)
      linarith [show (2 / (r : ℝ)) * ((bfs D V v b ∩ F_full D V q).card : ℝ) =
        2 * (((bfs D V v b ∩ F_full D V q).card : ℝ) / (r : ℝ)) by ring]
    have hqR : (q : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hb_eq.symm
    have hSW_R : (k : ℝ) * (2 * (b : ℝ) - 10) ≤ (S_W.card : ℝ) := by
      have h1 : (((q - 10) * (Wide_of v).card : ℕ) : ℝ) ≤ (S_W.card : ℝ) := by exact_mod_cast hSW_card
      rw [hk_eq, Nat.cast_mul, Nat.cast_sub (by omega : 10 ≤ q)] at h1; push_cast at h1; rw [hqR] at h1; linarith
    have hSF_R : (2 * (b : ℝ) + 1) * (c1_of v : ℝ) ≤ (S_F.card : ℝ) := by
      have h1 : (((q + 1) * (F_of v).card : ℕ) : ℝ) ≤ (S_F.card : ℝ) := by exact_mod_cast hSF_card
      rw [hc1_eq] at h1; push_cast at h1; rw [hqR] at h1; exact h1
    by_cases hv1 : v ∈ V1Clean D V q
    · rw [ite_eq_left hv1]
      obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
      set A_int := puncture D (V1_N v) v (b - 1)
      have hPint_eq : P_int v = puncture D (V1_N v) v b := by dsimp only [P_int]; rw [ite_eq_left hv1]
      have hAint_sub : A_int ⊆ puncture D V v b ∩ F_full D V q := fun x hx =>
        mem_inter.mpr ⟨by rw [hpunc_eq, hPint_eq]; exact mem_union_right _ (puncture_mono (by omega) hx),
          fanN3_subset_F_full D V q (mem_fanN3 hfan (puncture_sub hvN hx))⟩
      have hdj_is : Disjoint A_int S_lim :=
        hdj_ep.symm.mono (by rw [hPint_eq]; exact puncture_mono (by omega))
          (biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right (by omega)))
      have hbfs_eq := (V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (by omega) le_rfl).2
      have hdj_it : Disjoint A_int A_top := disjoint_left.mpr fun x hx1 hx2 => by
        have hxB : x ∈ bfs D V v b := (mem_inter.mp hx2).1; rw [hbfs_eq] at hxB
        rcases mem_union.mp hxB with hxN | hxT
        · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx1
          exact disjoint_left.mp (bfs_disj j b (by have := (mem_Icc.mp hj).2; omega)) hxj hxN
        · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, by dsimp only [extB]; rwa [ite_eq_left hv1]⟩)
            (by rw [hPint_eq]; exact puncture_mono (by omega) hx1)
      have hdj_st : Disjoint S_lim A_top := disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
        have hxB : x ∈ bfs D V v b := (mem_inter.mp hx2).1; rw [hbfs_eq] at hxB
        rcases mem_union.mp hxB with hxN | hxT
        · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hxi⟩)
            (by rw [hPint_eq]; exact mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hxN⟩)
        · exact disjoint_left.mp (hdisj i b (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega))
            hxi (by dsimp only [extB]; rwa [ite_eq_left hv1])
      have hU1_sub : A_int ∪ S_F ∪ A_top ⊆ puncture D V v b ∩ F_full D V q :=
        union_subset (union_subset hAint_sub (hSF_sub.trans (inter_subset_inter hSlim_sub Subset.rfl))) hAtop_sub
      have hU2_sub : S_W ⊆ puncture D V v b ∩ (F_full D V q ∪ F_weak_even D V q) :=
        hSW_sub.trans (inter_subset_inter hSlim_sub Subset.rfl)
      have hdj_U12 : Disjoint (A_int ∪ S_F ∪ A_top) S_W :=
        disjoint_union_left.mpr ⟨disjoint_union_left.mpr
          ⟨hdj_is.mono_right (hSW_sub.trans inter_subset_left), hSFW_disj⟩,
          hdj_st.symm.mono_right (hSW_sub.trans inter_subset_left)⟩
      have hz := Z_ge_of_disj_sets (by omega) hU1_sub hU2_sub hdj_U12
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_it, hdj_st.mono_left (hSF_sub.trans inter_subset_left)⟩),
        card_union_of_disjoint (hdj_is.mono_right (hSF_sub.trans inter_subset_left))] at hz
      have hAint_ge : (b : ℝ) - 1 ≤ (A_int.card : ℝ) := by
        have h1 : b - 1 ≤ A_int.card := by
          have := minFan3_internal_puncture_ge (by omega) free hfan hvN (b - 1) (by omega) (by dsimp only [b]; omega)
          dsimp only [A_int]; omega
        have h2 : ((b - 1 : ℕ) : ℝ) ≤ (A_int.card : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega : 1 ≤ b)] at h2; push_cast at h2; exact h2
      push_cast at hz
      have h1 := mul_le_mul_of_nonneg_left (show ((b : ℝ) - 1) + (2 * (b : ℝ) + 1) * (c1_of v : ℝ) + (A_top.card : ℝ) ≤
        (A_int.card : ℝ) + (S_F.card : ℝ) + (A_top.card : ℝ) by linarith) heps_pos.le
      simp only [mul_add] at hz h1
      have h2 := mul_le_mul_of_nonneg_left hSW_R (mul_nonneg hαw_nn heps_pos.le)
      linarith
    · rw [ite_eq_right hv1, add_zero]
      have hext_eq : extB v = bfs D V v := by dsimp only [extB]; rw [ite_eq_right hv1]
      have hdj_st : Disjoint S_lim A_top := disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
        exact disjoint_left.mp (hdisj i b (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega))
          hxi (by rw [hext_eq]; exact (mem_inter.mp hx2).1)
      have hU1_sub : S_F ∪ A_top ⊆ puncture D V v b ∩ F_full D V q :=
        union_subset (hSF_sub.trans (inter_subset_inter hSlim_sub Subset.rfl)) hAtop_sub
      have hU2_sub : S_W ⊆ puncture D V v b ∩ (F_full D V q ∪ F_weak_even D V q) :=
        hSW_sub.trans (inter_subset_inter hSlim_sub Subset.rfl)
      have hdj_U12 : Disjoint (S_F ∪ A_top) S_W :=
        disjoint_union_left.mpr ⟨hSFW_disj, hdj_st.symm.mono_right (hSW_sub.trans inter_subset_left)⟩
      have hz := Z_ge_of_disj_sets (by omega) hU1_sub hU2_sub hdj_U12
      rw [card_union_of_disjoint (hdj_st.mono_left (hSF_sub.trans inter_subset_left))] at hz
      push_cast at hz
      have h1 := mul_le_mul_of_nonneg_left (show (2 * (b : ℝ) + 1) * (c1_of v : ℝ) + (A_top.card : ℝ) ≤
        (S_F.card : ℝ) + (A_top.card : ℝ) by linarith) heps_pos.le
      simp only [mul_add] at hz h1
      have h2 := mul_le_mul_of_nonneg_left hSW_R (mul_nonneg hαw_nn heps_pos.le)
      linarith
  -- Helper: `C10` (`Vmid_nonfan`) & `C12` (`Vmid_fan`)!
  have hC10 : ∀ v ∈ Vmid_nonfan, 2 * δfull v + 7 / 4 - (5 / 8 + 13 / (b : ℝ)) * u v - 75 / (b : ℝ) ≤ L v := by
    intro v hv
    have hvNF : v ∈ V \ F_full D V q := hVmn_sub hv
    have hvV : v ∈ V := (mem_sdiff.mp hvNF).1
    have hvNotF : v ∉ F_full D V q := (mem_sdiff.mp hvNF).2
    have hvNot1 : v ∉ V1Clean D V q := fun h1 => hvNotF (V1Clean_subset_F_full D V q h1)
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := mem_sdiff.mpr ⟨hvV, fun h => hvNotF (mem_sdiff.mp h).1⟩
    have hvNotB : v ∉ Vbig := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2
    have hvNotH : v ∉ Vhi := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
    have hvNot0 : v ∉ V0 := (mem_sdiff.mp hv).2
    have hvNotW : v ∉ F_weak_even D V q := fun hW => hvNotB (mem_filter.mpr ⟨hvV, Or.inl hW⟩)
    have hE3 : E_card_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inl (by omega)⟩)
    have hW3 : k_wide_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inr (Or.inr (by omega))⟩)
    have hc1_le := (huniv_floor v hvV).1
    have hδ0 : 0 ≤ δfull v := div_nonneg (Nat.cast_nonneg _) hrpos.le
    have hδ2 : δfull v ≤ 2 := by
      dsimp only [δfull]; rw [div_le_iff₀ hrpos]
      have : (bfs D V v b ∩ F_full D V q).card ≤ r + 4 := (card_le_card inter_subset_left).trans (by have := hbfs_cap v hvV; omega)
      have hR : ((bfs D V v b ∩ F_full D V q).card : ℝ) ≤ (r : ℝ) + 4 := by exact_mod_cast this
      linarith
    have hPb_ge := (huniv_floor v hvV).2.1; rw [ite_eq_right hvNotF] at hPb_ge
    have hPb_eq : (puncture D V v b).card = b * r - c1_of v + E_card_of v := by
      dsimp only [E_card_of]; rw [ite_eq_right hvNotF]; omega
    have hP_R : M - (c1_of v : ℝ) + (E_card_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
      rw [hPb_eq]; push_cast; have := nat_sub_cast_ge_real (b * r) (c1_of v); dsimp only [M]; linarith
    have hψv : ψ v = 1 := by dsimp only [ψ]; rw [ite_eq_right hvNotF, ite_eq_right hvNotW]
    have hMeq_nat : ((b * (2 * b + 3) : ℕ) : ℝ) = M := by dsimp only [M]; rw [hr_eq_nat]
    by_cases hW1 : k_wide_of v ≤ 1
    · -- `k_wide ≤ 1`: use `L_psi_Vmid_nonfan_bonus_lb`!
      obtain ⟨h0m, hposm, hZp⟩ := hZ_profile v hvA hE3 hW1
      have hu_eq : u v = ((Starts_of v).card : ℝ) / (b : ℝ) := by
        dsimp only [u]; rw [ite_eq_left ⟨mem_union_right _ hv, hW1⟩]
      have hu0 : 0 ≤ u v := hu_nn v hvV
      have hu_xc : u v ≤ min ((c1_of v : ℝ) / (b : ℝ)) (1 - (c1_of v : ℝ) / (b : ℝ)) := by
        rw [hu_eq]
        have h1x : 1 - (c1_of v : ℝ) / (b : ℝ) = ((b : ℝ) - (c1_of v : ℝ)) / (b : ℝ) := by rw [sub_div, div_self hbpos.ne']
        rw [h1x]
        rcases Nat.eq_zero_or_pos (c1_of v) with hc0 | hcpos
        · rw [h0m hc0, hc0, Nat.cast_zero, zero_div, sub_zero]; exact le_min le_rfl (div_nonneg hbpos.le hbpos.le)
        · obtain ⟨_, hm_le, hm_sum⟩ := hposm hcpos
          have hR : ((Starts_of v).card : ℝ) + (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm_sum
          refine le_min (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hbpos.le)
            (div_le_div_of_nonneg_right (by linarith only [hR]) hbpos.le)
      have hz := hZp (bfs D V v b ∩ F_full D V q) Subset.rfl
      rw [ite_eq_right hvNot1, add_zero] at hz
      have hW_card_eq : (Wide_of v).card = k_wide_of v := by dsimp only [k_wide_of]; rw [ite_eq_right (mem_sdiff.mp hvA).2]
      have hEext_le3 := (hEext_le v hvA).1.trans hE3
      set errB := 2 * ((((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v)) + 2 * (Wide_of v).card)
      have herrB_le10 : (errB : ℝ) ≤ 10 := by exact_mod_cast (show errB ≤ 10 by dsimp only [errB]; omega)
      set X_raw : ℝ := (E_card_of v : ℝ) - (errB : ℝ) / (b : ℝ) +
          αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) +
          (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ)
      have hX_bonus : 2 - 50 / (b : ℝ) ≤ (E_card_of v : ℝ) + X_raw := by
        dsimp only [X_raw]
        by_cases hWne : (Wide_of v).Nonempty
        · rw [ite_eq_left hWne, ite_eq_left hWne]
          have hq10 : ((q - 10 : ℕ) : ℝ) = 2 * (b : ℝ) - 10 := by
            rw [Nat.cast_sub (by omega : 10 ≤ q)]; push_cast; rw [show (q : ℝ) = 2 * (b : ℝ) by exact_mod_cast hb_eq.symm]
          rw [hq10]
          have hαw_lb : 2 - 38 / (b : ℝ) ≤ αw * eps * (2 * (b : ℝ) - 10) := by
            dsimp only [αw, eps]
            rw [show (1 - 13 / (b : ℝ)) * (1 / ((b : ℝ) + 1)) * (2 * (b : ℝ) - 10) =
              ((b : ℝ) - 13) * (2 * (b : ℝ) - 10) / ((b : ℝ) * ((b : ℝ) + 1)) by field_simp [hbpos.ne', hb1pos.ne']]
            rw [show 2 - 38 / (b : ℝ) = (2 * (b : ℝ) - 38) / (b : ℝ) by rw [sub_div, mul_div_cancel_right₀ _ hbpos.ne']]
            rw [div_le_div_iff₀ hbpos (mul_pos hbpos hb1pos)]
            have hid : ((b : ℝ) - 13) * (2 * (b : ℝ) - 10) * (b : ℝ) -
                (2 * (b : ℝ) - 38) * ((b : ℝ) * ((b : ℝ) + 1)) = 168 * (b : ℝ) := by ring
            nlinarith only [hid, hbpos]
          have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
          have hEc_nn : (0 : ℝ) ≤ (E_card_of v : ℝ) := Nat.cast_nonneg _
          have hX2_nn : 0 ≤ (13 / (b : ℝ)) * eps * ((0 : ℕ) : ℝ) := by positivity
          linarith [show 38 / (b : ℝ) + 10 / (b : ℝ) + 2 / (b : ℝ) = 50 / (b : ℝ) by ring,
            div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
        · rw [ite_eq_right hWne, ite_eq_right hWne]
          have hW0 : k_wide_of v = 0 := by rw [← hW_card_eq]; exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hWne)
          have hcomb : αw * eps * (N_nd_of v : ℝ) + (13 / (b : ℝ)) * eps * (N_nd_of v : ℝ) = eps * (N_nd_of v : ℝ) := by
            dsimp only [αw]; ring
          rw [add_assoc ((E_card_of v : ℝ) - (errB : ℝ) / (b : ℝ)), hcomb]
          by_cases hEpos : 1 ≤ E_card_of v
          · have hEc1 : (1 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast hEpos
            have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
            have hN_nn : 0 ≤ eps * (N_nd_of v : ℝ) := mul_nonneg heps_pos.le (Nat.cast_nonneg _)
            linarith [show 10 / (b : ℝ) + 40 / (b : ℝ) = 50 / (b : ℝ) by ring,
              div_nonneg (by norm_num : (0 : ℝ) ≤ 40) hbpos.le]
          · have hE0 : E_card_of v = 0 := by omega
            have hNbig : 2 * b + 1 ≤ N_nd_of v := by
              by_contra hle
              exact hvNot0 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, hvNotH⟩, hE0, hW0, by omega⟩)
            have hN_lb : 2 - 2 / (b : ℝ) ≤ eps * (N_nd_of v : ℝ) := by
              have hNR : 2 * (b : ℝ) + 1 ≤ (N_nd_of v : ℝ) := by exact_mod_cast hNbig
              dsimp only [eps]
              have h1 := mul_le_mul_of_nonneg_left hNR (by positivity : (0 : ℝ) ≤ 1 / ((b : ℝ) + 1))
              have h2 : 2 - 2 / (b : ℝ) ≤ (1 / ((b : ℝ) + 1)) * (2 * (b : ℝ) + 1) := by
                rw [one_div_mul_eq_div, le_div_iff₀ hb1pos]
                have hid : (2 - 2 / (b : ℝ)) * ((b : ℝ) + 1) = 2 * (b : ℝ) - 2 / (b : ℝ) := by field_simp [hbpos.ne']; ring
                rw [hid]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
              linarith
            have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
            rw [hE0, Nat.cast_zero]
            linarith [show 2 / (b : ℝ) + 10 / (b : ℝ) + 38 / (b : ℝ) = 50 / (b : ℝ) by ring,
              div_nonneg (by norm_num : (0 : ℝ) ≤ 38) hbpos.le]
      set B_z : ℝ := min 4 (max 0 X_raw)
      have hBz0 : 0 ≤ B_z := le_min (by norm_num) (le_max_left _ _)
      have hBz4 : B_z ≤ 4 := min_le_left _ _
      have hbonus : 2 - 50 / (b : ℝ) ≤ (E_card_of v : ℝ) + B_z := by
        dsimp only [B_z]
        by_cases h4 : 4 ≤ max 0 X_raw
        · rw [min_eq_left h4]
          have : (0 : ℝ) ≤ (E_card_of v : ℝ) := Nat.cast_nonneg _
          have : 0 ≤ 50 / (b : ℝ) := by positivity
          linarith
        · rw [min_eq_right (le_of_not_ge h4)]; linarith [le_max_right (0 : ℝ) X_raw]
      have hZ_ge : M + (c1_of v : ℝ) + 2 * δfull v - (1 + 13 / (b : ℝ)) * u v + B_z - 2 / (b : ℝ) ≤ Z v := by
        have hBz_le : B_z ≤ max 0 X_raw := min_le_right _ _
        have hBz_le_X : B_z - 2 / (b : ℝ) ≤ X_raw := by
          by_cases hX0 : 0 ≤ X_raw
          · rw [max_eq_right hX0] at hBz_le; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
          · -- Wait: `X_raw ≥ -10 / b`, but if `X_raw < 0` then `E_card ≥ 2`, wait: check `X_raw ≥ -2 / b`!
            -- Even simpler: if `X_raw < 0`, `Wide = ∅` and `E_card = 0` -> `errB = 0` so `X_raw ≥ 0`!
            -- And if `E_card ≥ 1` then `X_raw ≥ 1 - 10 / b > 0`! So `0 ≤ X_raw` ALWAYS!
            exfalso; push Not at hX0
            have hEc_nn : (0 : ℝ) ≤ (E_card_of v : ℝ) := Nat.cast_nonneg _
            have hEc_le3 : (E_card_of v : ℝ) ≤ 3 := by exact_mod_cast hE3
            by_cases hE0 : E_card_of v = 0
            · have : 2 - 50 / (b : ℝ) ≤ X_raw := by rw [hE0, Nat.cast_zero, zero_add] at hX_bonus; exact hX_bonus
              have : 50 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
              linarith
            · have hE1 : (1 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast (by omega : 1 ≤ E_card_of v)
              have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
              have h10b : 10 / (b : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hbpos]; linarith
              have hX1 : 0 ≤ αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) :=
                mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
              have hX2 : 0 ≤ (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ) :=
                mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hbpos.le) heps_pos.le) (Nat.cast_nonneg _)
              dsimp only [X_raw] at hX0; linarith
        rw [hu_eq] at *; dsimp only [X_raw, δfull, errB] at *; linarith
      have hres := L_psi_Vmid_nonfan_bonus_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
        (Z_val := Z v) (δf := δfull v) (u := u v) (E_c := (E_card_of v : ℝ)) (B_z := B_z)
        hb3000 hc1_le hδ0 hδ2 hu0 hu_xc (Nat.cast_nonneg _) (by exact_mod_cast hE3) hBz0 hBz4 hbonus
        (by rwa [hMeq_nat]) (by rwa [hMeq_nat])
      rw [hMeq_nat] at hres; dsimp only [L]; rw [hψv]; exact hres
    · -- `2 ≤ k_wide_of v ≤ 3`: `u v = 0`, use `hZ_multiW` + `L_psi_nonfan_general_lb` with `E_c = 0, E_z = 29 / 10`!
      have hu0 : u v = 0 := by dsimp only [u]; rw [ite_eq_right (fun h => hW1 h.2)]
      have hz := hZ_multiW v hvA
      rw [ite_eq_right hvNot1, add_zero] at hz
      have hc1_term : 2 * (c1_of v : ℝ) - 1 ≤ eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) := by
        have h1 : (2 * (b : ℝ) + 1) / ((b : ℝ) + 1) = 2 - 1 / ((b : ℝ) + 1) := by field_simp [hb1pos.ne']; ring
        have h2 : eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) = (2 - 1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) := by
          dsimp only [eps]; rw [← h1]; ring
        have h3 : (1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hb1pos]; exact_mod_cast (by omega : c1_of v ≤ b + 1)
        rw [sub_mul] at h2; linarith
      have hW_term : 39 / 10 ≤ αw * eps * ((k_wide_of v : ℝ) * (2 * (b : ℝ) - 10)) := by
        have hk2 : (2 : ℝ) ≤ (k_wide_of v : ℝ) := by exact_mod_cast (by omega : 2 ≤ k_wide_of v)
        have h1 : 39 / 10 ≤ αw * eps * (2 * (2 * (b : ℝ) - 10)) := by
          dsimp only [αw, eps]
          rw [show (1 - 13 / (b : ℝ)) * (1 / ((b : ℝ) + 1)) * (2 * (2 * (b : ℝ) - 10)) =
            2 * ((b : ℝ) - 13) * (2 * (b : ℝ) - 10) / ((b : ℝ) * ((b : ℝ) + 1)) by field_simp [hbpos.ne', hb1pos.ne']]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have h2 : 2 * (2 * (b : ℝ) - 10) ≤ (k_wide_of v : ℝ) * (2 * (b : ℝ) - 10) := by nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hαw_nn heps_pos.le)
        linarith
      have hP_0 : M - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (E_card_of v)]
      have hZ_0 : M + (c1_of v : ℝ) + 2 * δfull v + 0 + (29 / 10 : ℝ) - 10 / (b : ℝ) ≤ Z v := by
        have : 0 ≤ 10 / (b : ℝ) := by positivity
        linarith
      have hres := L_psi_nonfan_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
        (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 29 / 10)
        hb3000 hc1_le le_rfl (by norm_num) (by norm_num) (by norm_num) hδ0 (by linarith)
        (by rwa [hMeq_nat]) (by rwa [hMeq_nat])
      rw [hMeq_nat] at hres; rw [hu0, mul_zero]; dsimp only [L]; rw [hψv]
      have : 44 / (b : ℝ) ≤ 75 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
      linarith
  have hC12 : ∀ v ∈ Vmid_fan, 2 * δfull v - 1 / 16 - 75 / (b : ℝ) ≤ L v := by
    intro v hv
    have hv1 : v ∈ V1Clean D V q := hVmf_sub hv
    have hvF : v ∈ F_full D V q := V1Clean_subset_F_full D V q hv1
    have hvV : v ∈ V := F_full_subset D V q hvF
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := mem_sdiff.mpr ⟨hvV, fun h => (mem_sdiff.mp h).2 hv1⟩
    have hvNotB : v ∉ Vbig := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1).2
    have hvNotH : v ∉ Vhi := (mem_sdiff.mp (mem_sdiff.mp hv).1).2
    have hvNot0 : v ∉ V0 := (mem_sdiff.mp hv).2
    have hE3 : E_card_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inl (by omega)⟩)
    have hW3 : k_wide_of v ≤ 3 := by
      by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inr (Or.inr (by omega))⟩)
    have hc1_le := (huniv_floor v hvV).1
    have hδ0 : 0 ≤ δfull v := div_nonneg (Nat.cast_nonneg _) hrpos.le
    have hδ2 : δfull v ≤ 2 := by
      dsimp only [δfull]; rw [div_le_iff₀ hrpos]
      have : (bfs D V v b ∩ F_full D V q).card ≤ r + 4 := (card_le_card inter_subset_left).trans (by have := hbfs_cap v hvV; omega)
      have hR : ((bfs D V v b ∩ F_full D V q).card : ℝ) ≤ (r : ℝ) + 4 := by exact_mod_cast this
      linarith
    have hPb_ge := (huniv_floor v hvV).2.1; rw [ite_eq_left hvF] at hPb_ge
    have hPb_eq : (puncture D V v b).card = b * r + (b - 1) - c1_of v + E_card_of v := by
      dsimp only [E_card_of]; rw [ite_eq_left hvF]; omega
    have hP_R : M + ((b : ℝ) - 1) - (c1_of v : ℝ) + (E_card_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
      rw [hPb_eq]; push_cast
      have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
      have h3 := nat_sub_cast_ge_real b 1
      push_cast at h2 h3; dsimp only [M]; push_cast; linarith
    have hψv : ψ v = 1 + eps := by dsimp only [ψ]; rw [ite_eq_left hvF]
    have hMeq_nat : ((b * (2 * b + 3) : ℕ) : ℝ) = M := by dsimp only [M]; rw [hr_eq_nat]
    have hbm1 : 1 - 2 / (b : ℝ) ≤ eps * ((b : ℝ) - 1) := by
      dsimp only [eps]; rw [one_div_mul_eq_div, le_div_iff₀ hb1pos]
      have hid : (1 - 2 / (b : ℝ)) * ((b : ℝ) + 1) = (b : ℝ) - 1 - 2 / (b : ℝ) := by field_simp [hbpos.ne']; ring
      rw [hid]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
    by_cases hW1 : k_wide_of v ≤ 1
    · obtain ⟨h0m, hposm, hZp⟩ := hZ_profile v hvA hE3 hW1
      set u_tmp : ℝ := ((Starts_of v).card : ℝ) / (b : ℝ)
      have hu0 : 0 ≤ u_tmp := div_nonneg (Nat.cast_nonneg _) hbpos.le
      have hu_sc : u_tmp ≤ min (((b : ℝ) - (c1_of v : ℝ)) / (b : ℝ)) ((c1_of v : ℝ) / (b : ℝ)) := by
        dsimp only [u_tmp]
        rcases Nat.eq_zero_or_pos (c1_of v) with hc0 | hcpos
        · rw [h0m hc0, hc0, Nat.cast_zero, zero_div, sub_zero]; exact le_min (div_nonneg hbpos.le hbpos.le) le_rfl
        · obtain ⟨_, hm_le, hm_sum⟩ := hposm hcpos
          have hR : ((Starts_of v).card : ℝ) + (c1_of v : ℝ) ≤ (b : ℝ) := by exact_mod_cast hm_sum
          refine le_min (div_le_div_of_nonneg_right (by linarith only [hR]) hbpos.le)
            (div_le_div_of_nonneg_right (by exact_mod_cast hm_le) hbpos.le)
      have hz := hZp (bfs D V v b ∩ F_full D V q) Subset.rfl
      rw [ite_eq_left hv1] at hz
      have hW_card_eq : (Wide_of v).card = k_wide_of v := by dsimp only [k_wide_of]; rw [ite_eq_right (mem_sdiff.mp hvA).2]
      have hEext_le3 := (hEext_le v hvA).1.trans hE3
      set errB := 2 * ((((Icc 1 b).biUnion (extB v)).card - ((q + 3) * b - shift_of v - c1_of v)) + 2 * (Wide_of v).card)
      have herrB_le10 : (errB : ℝ) ≤ 10 := by exact_mod_cast (show errB ≤ 10 by dsimp only [errB]; omega)
      set X_raw : ℝ := (E_card_of v : ℝ) - (errB : ℝ) / (b : ℝ) +
          αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) +
          (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ)
      have hX_bonus : 2 - 50 / (b : ℝ) ≤ (E_card_of v : ℝ) + X_raw := by
        dsimp only [X_raw]
        by_cases hWne : (Wide_of v).Nonempty
        · rw [ite_eq_left hWne, ite_eq_left hWne]
          have hq10 : ((q - 10 : ℕ) : ℝ) = 2 * (b : ℝ) - 10 := by
            rw [Nat.cast_sub (by omega : 10 ≤ q)]; push_cast; rw [show (q : ℝ) = 2 * (b : ℝ) by exact_mod_cast hb_eq.symm]
          rw [hq10]
          have hαw_lb : 2 - 38 / (b : ℝ) ≤ αw * eps * (2 * (b : ℝ) - 10) := by
            dsimp only [αw, eps]
            rw [show (1 - 13 / (b : ℝ)) * (1 / ((b : ℝ) + 1)) * (2 * (b : ℝ) - 10) =
              ((b : ℝ) - 13) * (2 * (b : ℝ) - 10) / ((b : ℝ) * ((b : ℝ) + 1)) by field_simp [hbpos.ne', hb1pos.ne']]
            rw [show 2 - 38 / (b : ℝ) = (2 * (b : ℝ) - 38) / (b : ℝ) by rw [sub_div, mul_div_cancel_right₀ _ hbpos.ne']]
            rw [div_le_div_iff₀ hbpos (mul_pos hbpos hb1pos)]
            have hid : ((b : ℝ) - 13) * (2 * (b : ℝ) - 10) * (b : ℝ) -
                (2 * (b : ℝ) - 38) * ((b : ℝ) * ((b : ℝ) + 1)) = 168 * (b : ℝ) := by ring
            nlinarith only [hid, hbpos]
          have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
          have hEc_nn : (0 : ℝ) ≤ (E_card_of v : ℝ) := Nat.cast_nonneg _
          have hX2_nn : 0 ≤ (13 / (b : ℝ)) * eps * ((0 : ℕ) : ℝ) := by positivity
          linarith [show 38 / (b : ℝ) + 10 / (b : ℝ) + 2 / (b : ℝ) = 50 / (b : ℝ) by ring,
            div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
        · rw [ite_eq_right hWne, ite_eq_right hWne]
          have hW0 : k_wide_of v = 0 := by rw [← hW_card_eq]; exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hWne)
          have hcomb : αw * eps * (N_nd_of v : ℝ) + (13 / (b : ℝ)) * eps * (N_nd_of v : ℝ) = eps * (N_nd_of v : ℝ) := by
            dsimp only [αw]; ring
          rw [add_assoc ((E_card_of v : ℝ) - (errB : ℝ) / (b : ℝ)), hcomb]
          by_cases hEpos : 1 ≤ E_card_of v
          · have hEc1 : (1 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast hEpos
            have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
            have hN_nn : 0 ≤ eps * (N_nd_of v : ℝ) := mul_nonneg heps_pos.le (Nat.cast_nonneg _)
            linarith [show 10 / (b : ℝ) + 40 / (b : ℝ) = 50 / (b : ℝ) by ring,
              div_nonneg (by norm_num : (0 : ℝ) ≤ 40) hbpos.le]
          · have hE0 : E_card_of v = 0 := by omega
            have hNbig : 2 * b + 1 ≤ N_nd_of v := by
              by_contra hle
              exact hvNot0 (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, hvNotH⟩, hE0, hW0, by omega⟩)
            have hN_lb : 2 - 2 / (b : ℝ) ≤ eps * (N_nd_of v : ℝ) := by
              have hNR : 2 * (b : ℝ) + 1 ≤ (N_nd_of v : ℝ) := by exact_mod_cast hNbig
              dsimp only [eps]
              have h1 := mul_le_mul_of_nonneg_left hNR (by positivity : (0 : ℝ) ≤ 1 / ((b : ℝ) + 1))
              have h2 : 2 - 2 / (b : ℝ) ≤ (1 / ((b : ℝ) + 1)) * (2 * (b : ℝ) + 1) := by
                rw [one_div_mul_eq_div, le_div_iff₀ hb1pos]
                have hid : (2 - 2 / (b : ℝ)) * ((b : ℝ) + 1) = 2 * (b : ℝ) - 2 / (b : ℝ) := by field_simp [hbpos.ne']; ring
                rw [hid]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
              linarith
            have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
            rw [hE0, Nat.cast_zero]
            linarith [show 2 / (b : ℝ) + 10 / (b : ℝ) + 38 / (b : ℝ) = 50 / (b : ℝ) by ring,
              div_nonneg (by norm_num : (0 : ℝ) ≤ 38) hbpos.le]
      set B_z : ℝ := min 4 (max 0 X_raw)
      have hBz0 : 0 ≤ B_z := le_min (by norm_num) (le_max_left _ _)
      have hBz4 : B_z ≤ 4 := min_le_left _ _
      have hbonus : 2 - 50 / (b : ℝ) ≤ (E_card_of v : ℝ) + B_z := by
        dsimp only [B_z]
        by_cases h4 : 4 ≤ max 0 X_raw
        · rw [min_eq_left h4]
          have : (0 : ℝ) ≤ (E_card_of v : ℝ) := Nat.cast_nonneg _
          have : 0 ≤ 50 / (b : ℝ) := by positivity
          linarith
        · rw [min_eq_right (le_of_not_ge h4)]; linarith [le_max_right (0 : ℝ) X_raw]
      have hX_nn : 0 ≤ X_raw := by
        by_cases hE0 : E_card_of v = 0
        · rw [hE0, Nat.cast_zero, zero_add] at hX_bonus
          have : 50 / (b : ℝ) ≤ 1 := by rw [div_le_one hbpos]; linarith
          linarith
        · have hE1 : (1 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast (by omega : 1 ≤ E_card_of v)
          have herr10 : (errB : ℝ) / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right herrB_le10 hbpos.le
          have h10b : 10 / (b : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hbpos]; linarith
          have hX1 : 0 ≤ αw * eps * ((if (Wide_of v).Nonempty then q - 10 else N_nd_of v : ℕ) : ℝ) :=
            mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
          have hX2 : 0 ≤ (13 / (b : ℝ)) * eps * ((if (Wide_of v).Nonempty then 0 else N_nd_of v : ℕ) : ℝ) :=
            mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hbpos.le) heps_pos.le) (Nat.cast_nonneg _)
          dsimp only [X_raw]; linarith
      have hZ_ge : M + (b : ℝ) + (c1_of v : ℝ) + 2 * δfull v - (1 + 13 / (b : ℝ)) * u_tmp + B_z - 2 / (b : ℝ) ≤ Z v := by
        have hBz_le : B_z ≤ X_raw := by dsimp only [B_z]; rw [max_eq_right hX_nn]; exact min_le_right _ _
        dsimp only [X_raw, δfull, errB, u_tmp] at *; linarith
      have hres := L_psi_Vmid_fan_bonus_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
        (Z_val := Z v) (δf := δfull v) (u := u_tmp) (E_c := (E_card_of v : ℝ)) (B_z := B_z)
        hb3000 hc1_le hδ0 hδ2 hu0 hu_sc (Nat.cast_nonneg _) (by exact_mod_cast hE3) hBz0 hBz4 hbonus
        (by rwa [hMeq_nat]) (by rwa [hMeq_nat])
      rw [hMeq_nat] at hres; dsimp only [L]; rw [hψv]; dsimp only [eps]; exact hres
    · -- `2 ≤ k_wide_of v ≤ 3`: use `hZ_multiW` + `L_psi_Ffull_general_lb` with `E_c = 0, E_z = 29 / 10`!
      have hz := hZ_multiW v hvA
      rw [ite_eq_left hv1] at hz
      have hc1_term : 2 * (c1_of v : ℝ) - 1 ≤ eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) := by
        have h1 : (2 * (b : ℝ) + 1) / ((b : ℝ) + 1) = 2 - 1 / ((b : ℝ) + 1) := by field_simp [hb1pos.ne']; ring
        have h2 : eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) = (2 - 1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) := by
          dsimp only [eps]; rw [← h1]; ring
        have h3 : (1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hb1pos]; exact_mod_cast (by omega : c1_of v ≤ b + 1)
        rw [sub_mul] at h2; linarith
      have hW_term : 39 / 10 ≤ αw * eps * ((k_wide_of v : ℝ) * (2 * (b : ℝ) - 10)) := by
        have hk2 : (2 : ℝ) ≤ (k_wide_of v : ℝ) := by exact_mod_cast (by omega : 2 ≤ k_wide_of v)
        have h1 : 39 / 10 ≤ αw * eps * (2 * (2 * (b : ℝ) - 10)) := by
          dsimp only [αw, eps]
          rw [show (1 - 13 / (b : ℝ)) * (1 / ((b : ℝ) + 1)) * (2 * (2 * (b : ℝ) - 10)) =
            2 * ((b : ℝ) - 13) * (2 * (b : ℝ) - 10) / ((b : ℝ) * ((b : ℝ) + 1)) by field_simp [hbpos.ne', hb1pos.ne']]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have h2 : 2 * (2 * (b : ℝ) - 10) ≤ (k_wide_of v : ℝ) * (2 * (b : ℝ) - 10) := by nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hαw_nn heps_pos.le))
      have hP_0 : M + ((b : ℝ) - 1) - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (E_card_of v)]
      have hZ_0 : M + (b : ℝ) + (c1_of v : ℝ) + 2 * δfull v + 0 + (29 / 10 : ℝ) - 10 / (b : ℝ) ≤ Z v := by
        have : 2 / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
        linarith
      have hres := L_psi_Ffull_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
        (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 29 / 10)
        hb3000 hc1_le le_rfl (by norm_num) (by norm_num) (by norm_num) hδ0 (by linarith)
        (by rwa [hMeq_nat]) (by rwa [hMeq_nat])
      rw [hMeq_nat] at hres; dsimp only [L]; rw [hψv]; dsimp only [eps]
      have : 44 / (b : ℝ) ≤ 75 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
      linarith
  -- Helper: universal `Z` lower bound via `huniv_floor` + `E_fan_of v` for ANY `v ∈ V`!
  have hZ_from_Efan : ∀ v ∈ V,
      ((puncture D V v b).card : ℝ) + (if v ∈ F_full D V q then 1 - 2 / (b : ℝ) else 0) +
        (2 * (c1_of v : ℝ) - 1) + 2 * δfull v + eps * (E_fan_of v : ℝ) ≤ Z v := by
    intro v hvV
    obtain ⟨hc1_le, _, _, hFf, _⟩ := huniv_floor v hvV
    dsimp only [Z]; rw [Z_eq_card_plus_tilt]
    have hFw_nn : 0 ≤ αw * eps * ((puncture D V v b ∩ F_weak_even D V q).card : ℝ) :=
      mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
    have hc1_term : 2 * (c1_of v : ℝ) - 1 ≤ eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) := by
      have h1 : (2 * (b : ℝ) + 1) / ((b : ℝ) + 1) = 2 - 1 / ((b : ℝ) + 1) := by field_simp [hb1pos.ne']; ring
      have h2 : eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) = (2 - 1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) := by
        dsimp only [eps]; rw [← h1]; ring
      have h3 : (1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hb1pos]; exact_mod_cast (by omega : c1_of v ≤ b + 1)
      rw [sub_mul] at h2; linarith
    have htop_term : 2 * δfull v ≤ eps * ((bfs D V v b ∩ F_full D V q).card : ℝ) := by
      dsimp only [δfull]
      have h1 : 2 / (r : ℝ) ≤ eps := by dsimp only [eps]; rw [div_le_div_iff₀ hrpos hb1pos, hrR]; linarith
      have := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (bfs D V v b ∩ F_full D V q).card)
      linarith [show (2 / (r : ℝ)) * ((bfs D V v b ∩ F_full D V q).card : ℝ) =
        2 * (((bfs D V v b ∩ F_full D V q).card : ℝ) / (r : ℝ)) by ring]
    have hqR : (q : ℝ) = 2 * (b : ℝ) := by exact_mod_cast hb_eq.symm
    by_cases hvF : v ∈ F_full D V q
    · rw [ite_eq_left hvF] at hFf ⊢
      have hFf_eq : (puncture D V v b ∩ F_full D V q).card =
          (b - 1) + (q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card + E_fan_of v := by
        dsimp only [E_fan_of]; rw [ite_eq_left hvF]; omega
      have hbm1 : 1 - 2 / (b : ℝ) ≤ eps * ((b : ℝ) - 1) := by
        dsimp only [eps]; rw [one_div_mul_eq_div, le_div_iff₀ hb1pos]
        have hid : (1 - 2 / (b : ℝ)) * ((b : ℝ) + 1) = (b : ℝ) - 1 - 2 / (b : ℝ) := by field_simp [hbpos.ne']; ring
        rw [hid]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
      have hFf_R : ((puncture D V v b ∩ F_full D V q).card : ℝ) =
          ((b : ℝ) - 1) + (2 * (b : ℝ) + 1) * (c1_of v : ℝ) + ((bfs D V v b ∩ F_full D V q).card : ℝ) + (E_fan_of v : ℝ) := by
        rw [hFf_eq]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ b), hqR]; push_cast; ring
      rw [hFf_R]; simp only [mul_add]; linarith
    · rw [ite_eq_right hvF] at hFf ⊢
      have hFf_eq : (puncture D V v b ∩ F_full D V q).card =
          (q + 1) * c1_of v + (bfs D V v b ∩ F_full D V q).card + E_fan_of v := by
        dsimp only [E_fan_of]; rw [ite_eq_right hvF]; omega
      have hFf_R : ((puncture D V v b ∩ F_full D V q).card : ℝ) =
          (2 * (b : ℝ) + 1) * (c1_of v : ℝ) + ((bfs D V v b ∩ F_full D V q).card : ℝ) + (E_fan_of v : ℝ) := by
        rw [hFf_eq]; push_cast; rw [hqR]
      rw [hFf_R]; simp only [mul_add]; linarith
  -- Helper: `C13` (`Vhi`), `C14` (`Vbig`), `C15` (`VnV1lo`), `C16` (`δexc ≤ 4 / b`), `C17` (`VnV1lo` stationarity)!
  have hC13 : ∀ v ∈ Vhi, 2 * δfull v + (4 - 12 / (r : ℝ)) ≤ L v := by
    intro v hvH
    have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := hVhi_sub hvH
    have hvV : v ∈ V := (mem_sdiff.mp hvA).1
    have hvNotB : v ∉ Vbig := (mem_sdiff.mp (mem_filter.mp hvH).1).2
    have hvNotW : v ∉ F_weak_even D V q := fun hW => hvNotB (mem_filter.mpr ⟨hvV, Or.inl hW⟩)
    have hE7 : E_card_of v ≤ 7 := by by_contra h; exact hvNotB (mem_filter.mpr ⟨hvV, Or.inr (Or.inl (by omega))⟩)
    have hc1_le := (huniv_floor v hvV).1
    have hδ0 : 0 ≤ δfull v := div_nonneg (Nat.cast_nonneg _) hrpos.le
    have hδ3 : δfull v ≤ 3 := by
      dsimp only [δfull]; rw [div_le_iff₀ hrpos]
      have : (bfs D V v b ∩ F_full D V q).card ≤ r + 8 := (card_le_card inter_subset_left).trans (by have := hbfs_cap v hvV; omega)
      have hR : ((bfs D V v b ∩ F_full D V q).card : ℝ) ≤ (r : ℝ) + 8 := by exact_mod_cast this
      linarith
    have hMeq_nat : ((b * (2 * b + 3) : ℕ) : ℝ) = M := by dsimp only [M]; rw [hr_eq_nat]
    have h44 : 44 / (b : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hbpos]; linarith
    have h10b_nn : 0 ≤ 10 / (b : ℝ) := div_nonneg (by norm_num) hbpos.le
    have h12r : 0 ≤ 12 / (r : ℝ) := by positivity
    -- Dispatch on the 3 disjuncts of `Vhi`:
    rcases (mem_filter.mp hvH).2 with hE4 | hEf8 | hW4
    · -- `4 ≤ E_card_of v ≤ 7`: use `E_c = 4, E_z = -1`!
      have hZ_ef := hZ_from_Efan v hvV
      have hEf_nn : 0 ≤ eps * (E_fan_of v : ℝ) := mul_nonneg heps_pos.le (Nat.cast_nonneg _)
      have h2b : 2 / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
      by_cases hvF : v ∈ F_full D V q
      · rw [ite_eq_left hvF] at hZ_ef
        have hPb := (huniv_floor v hvV).2.1; rw [ite_eq_left hvF] at hPb
        have hP_eq : (puncture D V v b).card = b * r + (b - 1) - c1_of v + E_card_of v := by
          dsimp only [E_card_of]; rw [ite_eq_left hvF]; omega
        have hP4 : M + ((b : ℝ) - 1) - (c1_of v : ℝ) + 4 ≤ ((puncture D V v b).card : ℝ) := by
          rw [hP_eq]; push_cast
          have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
          have h3 := nat_sub_cast_ge_real b 1
          have h4 : (4 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast hE4
          push_cast at h2 h3; dsimp only [M]; push_cast; linarith
        have hres := L_psi_Ffull_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
          (Z_val := Z v) (δf := δfull v) (E_c := 4) (E_z := -1) hb3000 hc1_le (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
        rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 + eps by dsimp only [ψ]; rw [ite_eq_left hvF]]; dsimp only [eps]; linarith
      · rw [ite_eq_right hvF, add_zero] at hZ_ef
        have hPb := (huniv_floor v hvV).2.1; rw [ite_eq_right hvF] at hPb
        have hP_eq : (puncture D V v b).card = b * r - c1_of v + E_card_of v := by
          dsimp only [E_card_of]; rw [ite_eq_right hvF]; omega
        have hP4 : M - (c1_of v : ℝ) + 4 ≤ ((puncture D V v b).card : ℝ) := by
          rw [hP_eq]; push_cast
          have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
          have h4 : (4 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast hE4
          dsimp only [M]; linarith
        have hres := L_psi_nonfan_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
          (Z_val := Z v) (δf := δfull v) (E_c := 4) (E_z := -1) hb3000 hc1_le (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
        rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 by dsimp only [ψ]; rw [ite_eq_right hvF, ite_eq_right hvNotW]]; linarith
    · -- `8 * b ≤ E_fan_of v`: use `E_c = 0, E_z = 69 / 10`!
      have hZ_ef := hZ_from_Efan v hvV
      have hEf_lb : 79 / 10 ≤ eps * (E_fan_of v : ℝ) := by
        have h1 : 8 * (b : ℝ) ≤ (E_fan_of v : ℝ) := by exact_mod_cast hEf8
        have h2 : 79 / 10 ≤ eps * (8 * (b : ℝ)) := by
          dsimp only [eps]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hb1pos]; linarith
        exact h2.trans (mul_le_mul_of_nonneg_left h1 heps_pos.le)
      have h2b : 2 / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
      by_cases hvF : v ∈ F_full D V q
      · rw [ite_eq_left hvF] at hZ_ef
        have hPb := (huniv_floor v hvV).2.1; rw [ite_eq_left hvF] at hPb
        have hP0 : M + ((b : ℝ) - 1) - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by
          have h1 : ((b * r + (b - 1) - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
          have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
          have h3 := nat_sub_cast_ge_real b 1
          push_cast at h2 h3; dsimp only [M]; push_cast; linarith
        have hres := L_psi_Ffull_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
          (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 69 / 10) hb3000 hc1_le le_rfl (by norm_num)
          (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
        rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 + eps by dsimp only [ψ]; rw [ite_eq_left hvF]]; dsimp only [eps]; linarith
      · rw [ite_eq_right hvF, add_zero] at hZ_ef
        have hPb := (huniv_floor v hvV).2.1; rw [ite_eq_right hvF] at hPb
        have hP0 : M - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by
          have h1 : ((b * r - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
          have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
          dsimp only [M]; linarith
        have hres := L_psi_nonfan_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
          (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 69 / 10) hb3000 hc1_le le_rfl (by norm_num)
          (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
        rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 by dsimp only [ψ]; rw [ite_eq_right hvF, ite_eq_right hvNotW]]; linarith
    · -- `4 ≤ k_wide_of v`: use `hZ_multiW` + `E_c = 0, E_z = 69 / 10`!
      have hz := hZ_multiW v hvA
      have hc1_term : 2 * (c1_of v : ℝ) - 1 ≤ eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) := by
        have h1 : (2 * (b : ℝ) + 1) / ((b : ℝ) + 1) = 2 - 1 / ((b : ℝ) + 1) := by field_simp [hb1pos.ne']; ring
        have h2 : eps * ((2 * (b : ℝ) + 1) * (c1_of v : ℝ)) = (2 - 1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) := by
          dsimp only [eps]; rw [← h1]; ring
        have h3 : (1 / ((b : ℝ) + 1)) * (c1_of v : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hb1pos]; exact_mod_cast (by omega : c1_of v ≤ b + 1)
        rw [sub_mul] at h2; linarith
      have hW_term : 79 / 10 ≤ αw * eps * ((k_wide_of v : ℝ) * (2 * (b : ℝ) - 10)) := by
        have hk4 : (4 : ℝ) ≤ (k_wide_of v : ℝ) := by exact_mod_cast hW4
        have h1 : 79 / 10 ≤ αw * eps * (4 * (2 * (b : ℝ) - 10)) := by
          dsimp only [αw, eps]
          rw [show (1 - 13 / (b : ℝ)) * (1 / ((b : ℝ) + 1)) * (4 * (2 * (b : ℝ) - 10)) =
            4 * ((b : ℝ) - 13) * (2 * (b : ℝ) - 10) / ((b : ℝ) * ((b : ℝ) + 1)) by field_simp [hbpos.ne', hb1pos.ne']]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        have h2 : 4 * (2 * (b : ℝ) - 10) ≤ (k_wide_of v : ℝ) * (2 * (b : ℝ) - 10) := by nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hαw_nn heps_pos.le))
      have h2b : 2 / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
      by_cases hv1 : v ∈ V1Clean D V q
      · have hvF : v ∈ F_full D V q := V1Clean_subset_F_full D V q hv1
        rw [ite_eq_left hv1] at hz
        have hbm1 : 1 - 2 / (b : ℝ) ≤ eps * ((b : ℝ) - 1) := by
          dsimp only [eps]; rw [one_div_mul_eq_div, le_div_iff₀ hb1pos]
          have hid : (1 - 2 / (b : ℝ)) * ((b : ℝ) + 1) = (b : ℝ) - 1 - 2 / (b : ℝ) := by field_simp [hbpos.ne']; ring
          rw [hid]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbpos.le]
        have hPb := (huniv_floor v hvV).2.1; rw [ite_eq_left hvF] at hPb
        have hP0 : M + ((b : ℝ) - 1) - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by
          have h1 : ((b * r + (b - 1) - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
          have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
          have h3 := nat_sub_cast_ge_real b 1
          push_cast at h2 h3; dsimp only [M]; push_cast; linarith
        have hres := L_psi_Ffull_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
          (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 69 / 10) hb3000 hc1_le le_rfl (by norm_num)
          (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
        rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 + eps by dsimp only [ψ]; rw [ite_eq_left hvF]]; dsimp only [eps]; linarith
      · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
        rw [ite_eq_right hv1, add_zero] at hz
        have hPb := (huniv_floor v hvV).2.1; rw [ite_eq_right hvNotF] at hPb
        have hP0 : M - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by
          have h1 : ((b * r - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
          have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
          dsimp only [M]; linarith
        have hres := L_psi_nonfan_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
          (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 69 / 10) hb3000 hc1_le le_rfl (by norm_num)
          (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
        rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 by dsimp only [ψ]; rw [ite_eq_right hvNotF, ite_eq_right hvNotW]]; linarith
  have hC14 : ∀ v ∈ Vbig, 2 * δfull v + (1 / 2) * δexc v + (11 - 130 / (b : ℝ)) ≤ L v := by
    intro v hvB
    have hvV : v ∈ V := hVbig_sub hvB
    have h130nn : 0 ≤ 130 / (b : ℝ) := by positivity
    have hMeq_nat : ((b * (2 * b + 3) : ℕ) : ℝ) = M := by dsimp only [M]; rw [hr_eq_nat]
    have hδf_ub : δfull v ≤ 1 + ((E_card_of v : ℝ) + 1) / (2 * (b : ℝ) + 3) := by
      dsimp only [δfull]; rw [hrR, show 1 + ((E_card_of v : ℝ) + 1) / (2 * (b : ℝ) + 3) =
        (2 * (b : ℝ) + 3 + ((E_card_of v : ℝ) + 1)) / (2 * (b : ℝ) + 3) by
          rw [eq_comm, add_div, div_self (by linarith only [hbpos] : (2 * (b : ℝ) + 3) ≠ 0)]]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : (bfs D V v b ∩ F_full D V q).card ≤ r + 1 + E_card_of v := (card_le_card inter_subset_left).trans (hbfs_cap v hvV)
      have hR : ((bfs D V v b ∩ F_full D V q).card : ℝ) ≤ (r : ℝ) + 1 + (E_card_of v : ℝ) := by exact_mod_cast this
      linarith
    have hδe_ub : δexc v ≤ ((E_card_of v : ℝ) + 1) / (2 * (b : ℝ) + 3) := by
      dsimp only [δexc]
      have hdc_ub : δcore v ≤ 1 + ((E_card_of v : ℝ) + 1) / (2 * (b : ℝ) + 3) := by
        dsimp only [δcore]; rw [hrR, show 1 + ((E_card_of v : ℝ) + 1) / (2 * (b : ℝ) + 3) =
          (2 * (b : ℝ) + 3 + ((E_card_of v : ℝ) + 1)) / (2 * (b : ℝ) + 3) by
            rw [eq_comm, add_div, div_self (by linarith only [hbpos] : (2 * (b : ℝ) + 3) ≠ 0)]]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have : (bfs D V v b ∩ F_core).card ≤ r + 1 + E_card_of v := (card_le_card inter_subset_left).trans (hbfs_cap v hvV)
        have hR : ((bfs D V v b ∩ F_core).card : ℝ) ≤ (r : ℝ) + 1 + (E_card_of v : ℝ) := by exact_mod_cast this
        linarith
      by_cases h1 : δcore v ≤ 1
      · rw [min_eq_right h1, sub_self]; positivity
      · rw [min_eq_left (le_of_not_ge h1)]; linarith
    by_cases hvW : v ∈ F_weak_even D V q
    · have hppos : 0 < (puncture D V v b).card := by
        have h1 : q + 3 ≤ (puncture D V v 1).card := by
          rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hvV, reg v hvV]
        exact lt_of_lt_of_le (by omega) (h1.trans (card_le_card (puncture_mono (by omega))))
      have hfw := L_psi_Fweak_even_lb (by omega) hvW hppos
      dsimp only at hfw; dsimp only [L, Z, ψ, M, eps, αw, δfull, δexc, δcore, F_core, b, r]; linarith
    · obtain ⟨hc1_le, hPb, _, _, _⟩ := huniv_floor v hvV
      have hZ_ge_P : ((puncture D V v b).card : ℝ) ≤ Z v := by
        dsimp only [Z]; rw [Z_eq_card_plus_tilt]
        have h1 : 0 ≤ eps * ((puncture D V v b ∩ F_full D V q).card : ℝ) :=
          mul_nonneg heps_pos.le (Nat.cast_nonneg _)
        have h2 : 0 ≤ αw * eps * ((puncture D V v b ∩ F_weak_even D V q).card : ℝ) :=
          mul_nonneg (mul_nonneg hαw_nn heps_pos.le) (Nat.cast_nonneg _)
        linarith
      by_cases hEc_huge : 4 * b < E_card_of v
      · have hP_lb : M - (c1_of v : ℝ) + (E_card_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
          by_cases hvF : v ∈ F_full D V q
          · rw [ite_eq_left hvF] at hPb
            have hP_eq : (puncture D V v b).card = b * r + (b - 1) - c1_of v + E_card_of v := by
              dsimp only [E_card_of]; rw [ite_eq_left hvF]; omega
            rw [hP_eq]; push_cast
            have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
            have h3 := nat_sub_cast_ge_real b 1
            push_cast at h2 h3; dsimp only [M]; push_cast; linarith
          · rw [ite_eq_right hvF] at hPb
            have hP_eq : (puncture D V v b).card = b * r - c1_of v + E_card_of v := by
              dsimp only [E_card_of]; rw [ite_eq_right hvF]; omega
            rw [hP_eq]; push_cast; have := nat_sub_cast_ge_real (b * r) (c1_of v); dsimp only [M]; linarith
        have hres := L_psi_huge_Ecard_lb (b := b) (c1 := c1_of v) (E_c := E_card_of v)
          (P_card := ((puncture D V v b).card : ℝ)) (Z_val := Z v) (ψ_v := ψ v) (δf := δfull v) (δe := δexc v)
          hb3000 hc1_le hEc_huge (hψ_pos v) (hψ_le v) (by rwa [hMeq_nat]) hZ_ge_P hδf_ub hδe_ub
        rw [hMeq_nat] at hres; exact hres
      · have hEc_le4b : E_card_of v ≤ 4 * b := by omega
        have hδ0 : 0 ≤ δfull v := div_nonneg (Nat.cast_nonneg _) hrpos.le
        have hEcR : (E_card_of v : ℝ) ≤ 4 * (b : ℝ) := by exact_mod_cast hEc_le4b
        have hδ3 : δfull v ≤ 3 := by
          have : ((E_card_of v : ℝ) + 1) / (2 * (b : ℝ) + 3) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        have hδe2 : δexc v ≤ 2 := by
          have : ((E_card_of v : ℝ) + 1) / (2 * (b : ℝ) + 3) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        have hZ_ef := hZ_from_Efan v hvV
        have h2b : 2 / (b : ℝ) ≤ 10 / (b : ℝ) := div_le_div_of_nonneg_right (by norm_num) hbpos.le
        have h10b_nn : 0 ≤ 10 / (b : ℝ) := div_nonneg (by norm_num) hbpos.le
        have h44 : 44 / (b : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hbpos]; linarith
        rcases (mem_filter.mp hvB).2 with hW' | hE8 | hEf16
        · exact (hvW hW').elim
        · -- `8 ≤ E_card_of v ≤ 4 * b`: use `E_c = 8, E_z = -1`!
          have hEf_nn : 0 ≤ eps * (E_fan_of v : ℝ) := mul_nonneg heps_pos.le (Nat.cast_nonneg _)
          by_cases hvF : v ∈ F_full D V q
          · rw [ite_eq_left hvF] at hPb hZ_ef
            have hP_eq : (puncture D V v b).card = b * r + (b - 1) - c1_of v + E_card_of v := by
              dsimp only [E_card_of]; rw [ite_eq_left hvF]; omega
            have hP8 : M + ((b : ℝ) - 1) - (c1_of v : ℝ) + 8 ≤ ((puncture D V v b).card : ℝ) := by
              rw [hP_eq]; push_cast
              have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
              have h3 := nat_sub_cast_ge_real b 1
              have h8 : (8 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast hE8
              push_cast at h2 h3; dsimp only [M]; push_cast; linarith
            have hres := L_psi_Ffull_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
              (Z_val := Z v) (δf := δfull v) (E_c := 8) (E_z := -1) hb3000 hc1_le (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
            rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 + eps by dsimp only [ψ]; rw [ite_eq_left hvF]]; dsimp only [eps]; linarith
          · rw [ite_eq_right hvF] at hPb hZ_ef
            have hP_eq : (puncture D V v b).card = b * r - c1_of v + E_card_of v := by
              dsimp only [E_card_of]; rw [ite_eq_right hvF]; omega
            have hP8 : M - (c1_of v : ℝ) + 8 ≤ ((puncture D V v b).card : ℝ) := by
              rw [hP_eq]; push_cast
              have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
              have h8 : (8 : ℝ) ≤ (E_card_of v : ℝ) := by exact_mod_cast hE8
              dsimp only [M]; linarith
            have hres := L_psi_nonfan_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
              (Z_val := Z v) (δf := δfull v) (E_c := 8) (E_z := -1) hb3000 hc1_le (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
            rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 by dsimp only [ψ]; rw [ite_eq_right hvF, ite_eq_right hvW]]; linarith
        · -- `16 * b ≤ E_fan_of v`: use `E_c = 0, E_z = 149 / 10`!
          have hEf_lb : 159 / 10 ≤ eps * (E_fan_of v : ℝ) := by
            have h1 : 16 * (b : ℝ) ≤ (E_fan_of v : ℝ) := by exact_mod_cast hEf16
            have h2 : 159 / 10 ≤ eps * (16 * (b : ℝ)) := by
              dsimp only [eps]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) hb1pos]; linarith
            exact h2.trans (mul_le_mul_of_nonneg_left h1 heps_pos.le)
          by_cases hvF : v ∈ F_full D V q
          · rw [ite_eq_left hvF] at hPb hZ_ef
            have hP0 : M + ((b : ℝ) - 1) - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by
              have h1 : ((b * r + (b - 1) - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
              have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
              have h3 := nat_sub_cast_ge_real b 1
              push_cast at h2 h3; dsimp only [M]; push_cast; linarith
            have hres := L_psi_Ffull_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
              (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 149 / 10) hb3000 hc1_le le_rfl (by norm_num)
              (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
            rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 + eps by dsimp only [ψ]; rw [ite_eq_left hvF]]; dsimp only [eps]; linarith
          · rw [ite_eq_right hvF] at hPb hZ_ef
            have hP0 : M - (c1_of v : ℝ) + 0 ≤ ((puncture D V v b).card : ℝ) := by
              have h1 : ((b * r - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
              have h2 := nat_sub_cast_ge_real (b * r) (c1_of v)
              dsimp only [M]; linarith
            have hres := L_psi_nonfan_general_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
              (Z_val := Z v) (δf := δfull v) (E_c := 0) (E_z := 149 / 10) hb3000 hc1_le le_rfl (by norm_num)
              (by norm_num) (by norm_num) hδ0 hδ3 (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
            rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 by dsimp only [ψ]; rw [ite_eq_right hvF, ite_eq_right hvW]]; linarith
  have hC15 : ∀ v ∈ VnV1lo, 2 * δfull v - 3 - 8 / (b : ℝ) ≤ L v := by
    intro v hv
    have hvF : v ∈ F_full D V q := (mem_sdiff.mp (mem_sdiff.mp hv).1).1
    have hvV : v ∈ V := F_full_subset D V q hvF
    have hvNotB : v ∉ Vbig := (mem_sdiff.mp hv).2
    have hE7 : E_card_of v ≤ 7 := by by_contra h; exact hvNotB (mem_filter.mpr ⟨hvV, Or.inr (Or.inl (by omega))⟩)
    obtain ⟨hc1_le, hPb, _, _, _⟩ := huniv_floor v hvV
    rw [ite_eq_left hvF] at hPb
    have hδ0 : 0 ≤ δfull v := div_nonneg (Nat.cast_nonneg _) hrpos.le
    have hδ32 : δfull v ≤ 3 / 2 := by
      dsimp only [δfull]; rw [div_le_iff₀ hrpos]
      have : (bfs D V v b ∩ F_full D V q).card ≤ r + 8 := (card_le_card inter_subset_left).trans (by have := hbfs_cap v hvV; omega)
      have hR : ((bfs D V v b ∩ F_full D V q).card : ℝ) ≤ (r : ℝ) + 8 := by exact_mod_cast this
      linarith
    have hP_R : M + ((b : ℝ) - 1) - (c1_of v : ℝ) ≤ ((puncture D V v b).card : ℝ) := by
      have h1 : ((b * r + (b - 1) - c1_of v : ℕ) : ℝ) ≤ ((puncture D V v b).card : ℝ) := by exact_mod_cast hPb
      have h2 := nat_sub_cast_ge_real (b * r + (b - 1)) (c1_of v)
      have h3 := nat_sub_cast_ge_real b 1
      push_cast at h2 h3; dsimp only [M]; push_cast; linarith
    have hZ_ef := hZ_from_Efan v hvV; rw [ite_eq_left hvF] at hZ_ef
    have hEf_nn : 0 ≤ eps * (E_fan_of v : ℝ) := mul_nonneg heps_pos.le (Nat.cast_nonneg _)
    have hMeq_nat : ((b * (2 * b + 3) : ℕ) : ℝ) = M := by dsimp only [M]; rw [hr_eq_nat]
    have hres := L_psi_VnV1lo_lb (b := b) (c1 := c1_of v) (P_card := ((puncture D V v b).card : ℝ))
      (Z_val := Z v) (δf := δfull v) hb3000 hc1_le hδ0 hδ32
      (by rwa [hMeq_nat]) (by rw [hMeq_nat]; linarith)
    rw [hMeq_nat] at hres; dsimp only [L]; rw [show ψ v = 1 + eps by dsimp only [ψ]; rw [ite_eq_left hvF]]; dsimp only [eps]; exact hres
  have hC16 : ∀ v ∈ V \ Vbig, δexc v ≤ 4 / (b : ℝ) := by
    intro v hv
    have hvV : v ∈ V := (mem_sdiff.mp hv).1
    have hvNotB : v ∉ Vbig := (mem_sdiff.mp hv).2
    have hE7 : E_card_of v ≤ 7 := by by_contra h; exact hvNotB (mem_filter.mpr ⟨hvV, Or.inr (Or.inl (by omega))⟩)
    have hdc_ub : δcore v ≤ 1 + 8 / (r : ℝ) := by
      dsimp only [δcore]; rw [show 1 + 8 / (r : ℝ) = ((r : ℝ) + 8) / (r : ℝ) by rw [add_div, div_self hrpos.ne']]
      refine div_le_div_of_nonneg_right ?_ hrpos.le
      have : (bfs D V v b ∩ F_core).card ≤ r + 8 := (card_le_card inter_subset_left).trans (by have := hbfs_cap v hvV; omega)
      exact_mod_cast this
    have h8r : 8 / (r : ℝ) ≤ 4 / (b : ℝ) := by rw [div_le_div_iff₀ hrpos hbpos, hrR]; linarith
    dsimp only [δexc]
    by_cases h1 : δcore v ≤ 1
    · rw [min_eq_right h1, sub_self]; positivity
    · rw [min_eq_left (le_of_not_ge h1)]; linarith
  have hC17 : ∑ v ∈ VnV1lo, μ v ≤ 111 / (10 * (b : ℝ)) + ∑ v ∈ Vbig, μ v := by
    have hstat_sum : ∑ w ∈ VnV1lo, μ w = ∑ u' ∈ V, μ u' * (∑ w ∈ VnV1lo, K u' w) := by
      have h1 : ∀ w ∈ VnV1lo, μ w = ∑ u' ∈ V, μ u' * K u' w := fun w hw =>
        (hμ_stat w (F_full_subset D V q (mem_sdiff.mp (mem_sdiff.mp hw).1).1)).symm
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun u' _ => (mul_sum VnV1lo _ _).symm
    rw [hstat_sum]
    have hsplit : V = (V \ Vbig) ∪ Vbig := (sdiff_union_of_subset hVbig_sub).symm
    rw [hsplit, sum_union disjoint_sdiff_self_left]
    have hVnV1_sub_V : VnV1lo ⊆ V := fun w hw => F_full_subset D V q (mem_sdiff.mp (mem_sdiff.mp hw).1).1
    have hbig_part : ∑ u' ∈ Vbig, μ u' * (∑ w ∈ VnV1lo, K u' w) ≤ ∑ u' ∈ Vbig, μ u' :=
      sum_le_sum fun u' hu' => by
        have hK1 : ∑ w ∈ VnV1lo, K u' w ≤ 1 := by
          have := sum_le_sum_of_subset_of_nonneg hVnV1_sub_V fun w _ _ => hK_nn u' (hVbig_sub hu') w
          linarith [hK_sum_V u' (hVbig_sub hu')]
        have hnn := hμ_nn u' (hVbig_sub hu')
        nlinarith
    have hclean_part : ∑ u' ∈ V \ Vbig, μ u' * (∑ w ∈ VnV1lo, K u' w) ≤ 111 / (10 * (b : ℝ)) := by
      have hpt : ∀ u' ∈ V \ Vbig, ∑ w ∈ VnV1lo, K u' w ≤ 111 / (10 * (b : ℝ)) := by
        intro u' hu'
        have hu'V : u' ∈ V := (mem_sdiff.mp hu').1
        have hu'NotB : u' ∉ Vbig := (mem_sdiff.mp hu').2
        have hE7 : E_card_of u' ≤ 7 := by by_contra h; exact hu'NotB (mem_filter.mpr ⟨hu'V, Or.inr (Or.inl (by omega))⟩)
        have hEf16 : E_fan_of u' < 16 * b := by by_contra h; exact hu'NotB (mem_filter.mpr ⟨hu'V, Or.inr (Or.inr (by omega))⟩)
        obtain ⟨hc1_le, _, _, _, hV1_ge⟩ := huniv_floor u' hu'V
        have hK_le : ∑ w ∈ VnV1lo, K u' w ≤ (1 + eps) * ((puncture D V u' b ∩ (F_full D V q \ F_core)).card : ℝ) / M := by
          have hsub : VnV1lo ⊆ F_full D V q \ F_core := sdiff_subset
          have h1 : ∑ w ∈ VnV1lo, K u' w ≤ ∑ w ∈ F_full D V q \ F_core, K u' w :=
            sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hK_nn u' hu'V w
          have h2 : ∑ w ∈ F_full D V q \ F_core, K u' w =
              (1 + eps) * ((puncture D V u' b ∩ (F_full D V q \ F_core)).card : ℝ) / Z u' := by
            dsimp only [K]; rw [← sum_filter]
            have hflt : (F_full D V q \ F_core).filter (fun w => w ∈ puncture D V u' b) =
                puncture D V u' b ∩ (F_full D V q \ F_core) := by ext w; simp [mem_filter, mem_inter, and_comm]
            have hrew : ∀ w ∈ puncture D V u' b ∩ (F_full D V q \ F_core), ψ w / Z u' = (1 + eps) / Z u' := fun w hw => by
              dsimp only [ψ]; rw [ite_eq_left (mem_sdiff.mp (mem_inter.mp hw).2).1]
            rw [hflt, sum_congr rfl hrew, sum_const, nsmul_eq_mul]; ring
          exact h1.trans (h2.le.trans (div_le_div_of_nonneg_left (mul_nonneg h1eps_pos.le (Nat.cast_nonneg _)) hMpos (hZ_ge_M_all u' hu'V)))
        have hcard_diff : (puncture D V u' b ∩ (F_full D V q \ F_core)).card ≤ 22 * b + 11 := by
          have hFf_ub : (puncture D V u' b ∩ F_full D V q).card ≤ (b - 1) + (q + 1) * c1_of u' + (r + 8) + 16 * b := by
            have hbfs_ub : (bfs D V u' b ∩ F_full D V q).card ≤ r + 8 :=
              (card_le_card inter_subset_left).trans (by have := hbfs_cap u' hu'V; omega)
            dsimp only [E_fan_of] at hEf16; split_ifs at hEf16 <;> omega
          have heq_sub : puncture D V u' b ∩ (F_full D V q \ F_core) =
              (puncture D V u' b ∩ F_full D V q) \ (puncture D V u' b ∩ F_core) := by
            ext w; simp only [mem_inter, mem_sdiff]; tauto
          have hsub_V1 : puncture D V u' b ∩ F_core ⊆ puncture D V u' b ∩ F_full D V q :=
            inter_subset_inter Subset.rfl (V1Clean_subset_F_full D V q)
          have hsd := card_sdiff_add_card_eq_card hsub_V1
          rw [heq_sub]
          have hmul : (q + 1) * c1_of u' = (q - 2) * c1_of u' + 3 * c1_of u' := by
            have : q + 1 = (q - 2) + 3 := by omega
            rw [this, Nat.add_mul]
          dsimp only [r, F_core] at *; omega
        have hcardR : ((puncture D V u' b ∩ (F_full D V q \ F_core)).card : ℝ) ≤ 22 * (b : ℝ) + 11 := by
          exact_mod_cast hcard_diff
        have hnum : (1 + eps) * (22 * (b : ℝ) + 11) / M ≤ 111 / (10 * (b : ℝ)) := by
          rw [hMeq]; dsimp only [eps]
          rw [show (1 + 1 / ((b : ℝ) + 1)) * (22 * (b : ℝ) + 11) / ((b : ℝ) * (2 * (b : ℝ) + 3)) =
            ((b : ℝ) + 2) * (22 * (b : ℝ) + 11) / ((b : ℝ) * ((b : ℝ) + 1) * (2 * (b : ℝ) + 3)) by
              field_simp [hbpos.ne', hb1pos.ne']; ring]
          rw [div_le_div_iff₀ (mul_pos (mul_pos hbpos hb1pos) (by linarith only [hbpos])) (by linarith only [hbpos])]
          have hid : 111 * ((b : ℝ) * ((b : ℝ) + 1) * (2 * (b : ℝ) + 3)) -
              ((b : ℝ) + 2) * (22 * (b : ℝ) + 11) * (10 * (b : ℝ)) =
              (b : ℝ) * (2 * (b : ℝ) ^ 2 + 5 * (b : ℝ) + 113) := by ring
          nlinarith only [hid, hbpos, sq_nonneg (b : ℝ)]
        exact hK_le.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcardR h1eps_pos.le) hMpos.le).trans hnum)
      have h1 : ∑ u' ∈ V \ Vbig, μ u' * (∑ w ∈ VnV1lo, K u' w) ≤ ∑ u' ∈ V \ Vbig, μ u' * (111 / (10 * (b : ℝ))) :=
        sum_le_sum fun u' hu' => mul_le_mul_of_nonneg_left (hpt u' hu') (hμ_nn u' (mem_sdiff.mp hu').1)
      rw [← sum_mul] at h1
      have hsum_le1 : ∑ u' ∈ V \ Vbig, μ u' ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun u' hu' _ => hμ_nn u' hu').trans hμ_sum.le
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 111) (by positivity : (0 : ℝ) ≤ 10 * (b : ℝ))]
    linarith
  -- Helper: `C18` (`Universal Monotone Rank` via `universal_monotone_rank_pointwise_even` + `half_sq_jensen` + `GQuarter_jensen`)!
  have hC18 :
      let q_var := ∑ v ∈ F0, μ v * yF v
      let S_cut := ∑ v ∈ F0, μ v * (∑ w ∈ V \ F_full D V q, K v w)
      q_var ^ 2 / 2 - 10 / (b : ℝ) - (1 / 2) * (∑ v ∈ Vhi ∪ Vbig ∪ VnV1lo, μ v) ≤ S_cut ∧
      GQuarter q_var - 18 / (b : ℝ) - (11 / 48) * (∑ v ∈ Vhi ∪ Vbig ∪ VnV1lo, μ v) ≤
        ∑ v ∈ F0, μ v * gQuarter (∑ w ∈ V \ F_full D V q, K v w) := by
    intro q_var S_cut
    set V_good := V0 ∪ Vmid_fan ∪ Vmid_nonfan
    set V_bad := Vhi ∪ Vbig ∪ VnV1lo
    have hVg_sub : V_good ⊆ V := union_subset (union_subset (hV0_sub.trans sdiff_subset)
      (hVmf_sub.trans ((V1Clean_subset_F_full D V q).trans (F_full_subset D V q)))) (hVmn_sub.trans sdiff_subset)
    have hVb_sub : V_bad ⊆ V := union_subset (union_subset (hVhi_sub.trans sdiff_subset) hVbig_sub)
      (fun v hv => F_full_subset D V q (mem_sdiff.mp (mem_sdiff.mp hv).1).1)
    have hV_disj : Disjoint V_good V_bad := by
      refine disjoint_left.mpr fun v hvg hvb => ?_
      rcases mem_union.mp hvg with h0m | hmn
      · rcases mem_union.mp h0m with hv0 | hmf
        · rcases mem_union.mp hvb with hhb | hnv
          · exact disjoint_left.mp hpart_disj.1 hv0 ((mem_union.mp hhb).elim (fun h => mem_union_left _ (mem_union_right _ h)) (fun h => mem_union_right _ h))
          · exact (mem_sdiff.mp (hV0_sub hv0)).2 (mem_sdiff.mp hnv).1
        · rcases mem_union.mp hvb with hhb | hnv
          · exact disjoint_left.mp hpart_disj.2.1 hmf ((mem_union.mp hhb).elim (fun h => mem_union_left _ (mem_union_right _ h)) (fun h => mem_union_right _ h))
          · exact (mem_sdiff.mp (mem_sdiff.mp hnv).1).2 (hVmf_sub hmf)
      · rcases mem_union.mp hvb with hhb | hnv
        · exact disjoint_left.mp hpart_disj.2.2.1 hmn hhb
        · exact (mem_sdiff.mp (hVmn_sub hmn)).2 (mem_sdiff.mp (mem_sdiff.mp hnv).1).1
    have hV_eq : V = V_good ∪ V_bad := Subset.antisymm
      (fun v hv => by
        have h := hpart_cover hv
        simp only [V_good, V_bad, VnV1lo, F_core, mem_union] at h ⊢; tauto)
      (union_subset hVg_sub hVb_sub)
    let q_pt : ℕ → ℝ := fun v => ∑ u' ∈ F0, K v u' * yF u'
    have hF0_sub_V : F0 ⊆ V := inter_subset_left.trans (hV0_sub.trans sdiff_subset)
    have hyF_01 : ∀ u' ∈ F0, 0 ≤ yF u' ∧ yF u' ≤ 1 := fun u' hu' => by
      dsimp only [yF]
      have hcard : (extB u' b ∩ F_full D V q).card ≤ r :=
        (card_le_card inter_subset_left).trans (hext_Bhi u' (mem_inter.mp hu').1 b (by omega) le_rfl)
      exact ⟨by rw [sub_nonneg, div_le_one hrpos]; exact_mod_cast hcard,
        by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (extB u' b ∩ F_full D V q).card) hrpos.le]⟩
    have hqpt_01 : ∀ v ∈ V, 0 ≤ q_pt v ∧ q_pt v ≤ 1 := fun v hv => by
      refine ⟨sum_nonneg fun u' hu' => mul_nonneg (hK_nn v hv u') (hyF_01 u' hu').1, ?_⟩
      calc q_pt v ≤ ∑ u' ∈ F0, K v u' * 1 := sum_le_sum fun u' hu' => mul_le_mul_of_nonneg_left (hyF_01 u' hu').2 (hK_nn v hv u')
        _ = ∑ u' ∈ F0, K v u' := by simp
        _ ≤ ∑ u' ∈ V, K v u' := sum_le_sum_of_subset_of_nonneg hF0_sub_V fun u' _ _ => hK_nn v hv u'
        _ = 1 := hK_sum_V v hv
    have hqvar_eq : q_var = ∑ v ∈ V, μ v * q_pt v := by
      dsimp only [q_var, q_pt]
      have h1 : ∀ u' ∈ F0, μ u' * yF u' = ∑ v ∈ V, μ v * (K v u' * yF u') := fun u' hu' => by
        rw [← hμ_stat u' (hF0_sub_V hu'), sum_mul]
        exact sum_congr rfl fun v _ => by ring
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun v _ => (mul_sum F0 _ _).symm
    -- Pointwise `universal_monotone_rank_pointwise_even` on EVERY `v ∈ V_good`:
    have hpt_good : ∀ v ∈ V_good,
        (q_pt v ^ 2 / 2 - 10 / (b : ℝ) ≤ ∑ u' ∈ F0, K v u' * (∑ w ∈ V \ F_full D V q, K u' w)) ∧
        (GQuarter (q_pt v) - 18 / (b : ℝ) ≤ ∑ u' ∈ F0, K v u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w)) := by
      intro v hvg
      have hvV : v ∈ V := hVg_sub hvg
      have hvA : v ∈ V \ (F_full D V q \ V1Clean D V q) := by
        rcases mem_union.mp hvg with h0m | hmn
        · rcases mem_union.mp h0m with hv0 | hmf
          · exact hV0_sub hv0
          · exact mem_sdiff.mpr ⟨hvV, fun h => (mem_sdiff.mp h).2 (hVmf_sub hmf)⟩
        · exact mem_sdiff.mpr ⟨hvV, fun h => (mem_sdiff.mp (hVmn_sub hmn)).2 (mem_sdiff.mp h).1⟩
      have hvNotB : v ∉ Vbig := fun hB => disjoint_left.mp hV_disj hvg (mem_union_left _ (mem_union_right _ hB))
      have hvNotH : v ∉ Vhi := fun hH => disjoint_left.mp hV_disj hvg (mem_union_left _ (mem_union_left _ hH))
      have hE3 : E_card_of v ≤ 3 := by
        by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inl (by omega)⟩)
      have hEf8 : E_fan_of v < 8 * b := by
        by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inr (Or.inl (by omega))⟩)
      have hW3 : k_wide_of v ≤ 3 := by
        by_contra h; exact hvNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvA, hvNotB⟩, Or.inr (Or.inr (by omega))⟩)
      obtain ⟨hsub, hdisj, hstep, hpar, hL1, ⟨hdj_ep, hpunc_eq⟩, _⟩ := hlayer_axioms v hvA
      have hc1_eq : c1_of v = layerFanDeltaCount D V q 3 (extB v) b := by
        dsimp only [c1_of]
        by_cases hv1 : v ∈ V1Clean D V q
        · rw [ite_eq_left hv1]
        · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
          rw [ite_eq_right hv1, dite_eq_right hvNotF]
      have hNnd_le : (((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q).card ≤ 8 * b := by
        -- Disjointly inside `puncture D V v b ∩ F_full`: `P_int_{b-1}` (if V1Clean), `F_of v`, `N_nd`, `bfs b ∩ F_full`!
        have hF_Ff_ge : (q + 1) * c1_of v ≤ ((F_of v).biUnion (fun i => extB v i ∩ F_full D V q)).card := by
          have hdjF : Set.PairwiseDisjoint (F_of v : Set ℕ) (fun i => extB v i ∩ F_full D V q) := fun i hi j hj hne =>
            (hdisj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
              (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
              inter_subset_left inter_subset_left
          rw [card_biUnion hdjF, hc1_eq]
          calc (q + 1) * (F_of v).card = ∑ _i ∈ F_of v, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ ∑ i ∈ F_of v, (extB v i ∩ F_full D V q).card := sum_le_sum fun i hi => by
                obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
                exact hN'fan.2.2.2.1.trans (card_le_card fun x hx =>
                  mem_inter.mpr ⟨hN'L hx, fanN3_subset_F_full D V q (mem_fanN3 hN'fan hx)⟩)
        set A_F := (F_of v).biUnion (fun i => extB v i ∩ F_full D V q)
        set A_nd := ((Icc 1 (b - 1)) \ F_of v).biUnion (extB v) ∩ F_full D V q
        set A_top := bfs D V v b ∩ F_full D V q
        have hdj_F_nd : Disjoint A_F A_nd := disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx1
          obtain ⟨j, hjS, hxj⟩ := mem_biUnion.mp (mem_inter.mp hx2).1
          have hne : i ≠ j := fun he => (mem_sdiff.mp hjS).2 (he ▸ hiF)
          exact disjoint_left.mp (hdisj i j (mem_Icc.mp (mem_filter.mp hiF).1).1 (by have := (mem_Icc.mp (mem_filter.mp hiF).1).2; omega)
            (mem_Icc.mp (mem_sdiff.mp hjS).1).1 (by have := (mem_Icc.mp (mem_sdiff.mp hjS).1).2; omega) hne)
            (mem_inter.mp hxi).1 hxj
        have hSlim_AF : A_F ⊆ (Icc 1 (b - 1)).biUnion (extB v) := fun x hx => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨i, (mem_filter.mp hi).1, (mem_inter.mp hxi).1⟩
        have hSlim_And : A_nd ⊆ (Icc 1 (b - 1)).biUnion (extB v) :=
          inter_subset_left.trans (biUnion_subset_biUnion_of_subset_left _ sdiff_subset)
        have hA_F_sub : A_F ⊆ puncture D V v b ∩ F_full D V q := fun x hx => by
          obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
          exact mem_inter.mpr ⟨by rw [hpunc_eq]; exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1, by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega⟩, (mem_inter.mp hxi).1⟩), (mem_inter.mp hxi).2⟩
        have hA_nd_sub : A_nd ⊆ puncture D V v b ∩ F_full D V q := fun x hx =>
          mem_inter.mpr ⟨by rw [hpunc_eq]; exact mem_union_left _ (biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right (by omega)) (hSlim_And hx)), (mem_inter.mp hx).2⟩
        have hA_top_sub : A_top ⊆ puncture D V v b ∩ F_full D V q :=
          inter_subset_inter (fun x hx => mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩) Subset.rfl
        by_cases hv1 : v ∈ V1Clean D V q
        · have hvF : v ∈ F_full D V q := V1Clean_subset_F_full D V q hv1
          obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
          set A_int := puncture D (V1_N v) v (b - 1)
          have hPint_eq : P_int v = puncture D (V1_N v) v b := by dsimp only [P_int]; rw [ite_eq_left hv1]
          have hA_int_sub : A_int ⊆ puncture D V v b ∩ F_full D V q := fun x hx =>
            mem_inter.mpr ⟨by rw [hpunc_eq, hPint_eq]; exact mem_union_right _ (puncture_mono (by omega) hx),
              fanN3_subset_F_full D V q (mem_fanN3 hfan (puncture_sub hvN hx))⟩
          have hA_int_ge : b - 1 ≤ A_int.card := by
            have := minFan3_internal_puncture_ge (by omega) free hfan hvN (b - 1) (by omega) (by dsimp only [b]; omega)
            dsimp only [A_int]; omega
          have hbfs_eq := (V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (by omega) le_rfl).2
          have hdj_S_top : Disjoint ((Icc 1 (b - 1)).biUnion (extB v)) A_top := disjoint_left.mpr fun x hx1 hx2 => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
            have hxB := (mem_inter.mp hx2).1; rw [hbfs_eq] at hxB
            rcases mem_union.mp hxB with hxN | hxT
            · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hxi⟩)
                (by rw [hPint_eq]; exact mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, hxN⟩)
            · exact disjoint_left.mp (hdisj i b (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega))
                hxi (by dsimp only [extB]; rwa [ite_eq_left hv1])
          have hdj_int_S : Disjoint A_int ((Icc 1 (b - 1)).biUnion (extB v)) :=
            hdj_ep.symm.mono (by rw [hPint_eq]; exact puncture_mono (by omega))
              (biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right (by omega)))
          have hdj_int_top : Disjoint A_int A_top := disjoint_left.mpr fun x hx1 hx2 => by
            have hxB := (mem_inter.mp hx2).1; rw [hbfs_eq] at hxB
            rcases mem_union.mp hxB with hxN | hxT
            · obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx1
              exact disjoint_left.mp (bfs_disj j b (by have := (mem_Icc.mp hj).2; omega)) hxj hxN
            · exact disjoint_left.mp hdj_ep (mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨by omega, le_rfl⟩, by dsimp only [extB]; rwa [ite_eq_left hv1]⟩)
                (by rw [hPint_eq]; exact puncture_mono (by omega) hx1)
          have hc := card_le_card (union_subset (union_subset (union_subset hA_int_sub hA_F_sub) hA_nd_sub) hA_top_sub)
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdj_int_top, hdj_S_top.mono_left hSlim_AF⟩, hdj_S_top.mono_left hSlim_And⟩),
            card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_int_S.mono_right hSlim_And, hdj_F_nd⟩),
            card_union_of_disjoint (hdj_int_S.mono_right hSlim_AF)] at hc
          have hAnd_le : A_nd.card ≤ 8 * b := by
            dsimp only [E_fan_of] at hEf8; rw [ite_eq_left hvF] at hEf8
            dsimp only [A_top] at hc; omega
          exact hAnd_le
        · have hvNotF : v ∉ F_full D V q := fun hF => (mem_sdiff.mp hvA).2 (mem_sdiff.mpr ⟨hF, hv1⟩)
          have hext_eq : extB v = bfs D V v := by dsimp only [extB]; rw [ite_eq_right hv1]
          have hdj_S_top : Disjoint ((Icc 1 (b - 1)).biUnion (extB v)) A_top := disjoint_left.mpr fun x hx1 hx2 => by
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx1
            exact disjoint_left.mp (hdisj i b (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega))
              hxi (by rw [hext_eq]; exact (mem_inter.mp hx2).1)
          have hc := card_le_card (union_subset (union_subset hA_F_sub hA_nd_sub) hA_top_sub)
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdj_S_top.mono_left hSlim_AF, hdj_S_top.mono_left hSlim_And⟩),
            card_union_of_disjoint hdj_F_nd] at hc
          have hAnd_le : A_nd.card ≤ 8 * b := by
            dsimp only [E_fan_of] at hEf8; rw [ite_eq_right hvNotF] at hEf8
            dsimp only [A_top] at hc; omega
          exact hAnd_le
      have hPint_le : (P_int v).card ≤ b + 3 := by
        by_cases hv1 : v ∈ V1Clean D V q
        · exact ((hEext_le v hvA).2 hv1).trans (by omega)
        · dsimp only [P_int]; rw [ite_eq_right hv1, card_empty]; omega
      exact universal_monotone_rank_pointwise_even
        (F0 := F0) (P_int_v := P_int v) (B := extB v) (extB := extB) (P_int := P_int)
        (q := q) (shift := shift_of v) (v := v)
        hq6000 heven free reg (by dsimp only [shift_of]; split_ifs <;> omega) inter_subset_right
        (fun u' hu' N' T' hfan' hu'N hu'd1 => by
          have hu'1 : u' ∈ V1Clean D V q := (mem_inter.mp hu').2
          obtain ⟨hfan_u, hu_N, hu_d1⟩ := hV1_spec u' hu'1
          have hTeq : V1_T u' = T' := minFan3_V1_target_unique (by omega) free reg hfan_u hu_N hu_d1 hfan' hu'N hu'd1
          dsimp only [extB]; rw [ite_eq_left hu'1, hTeq])
        (fun u' hu' s hs1 hsb => by
          have hlo := hext_Blo u' (mem_inter.mp hu').1 s hs1 hsb
          have hhi := hext_Bhi u' (mem_inter.mp hu').1 s hs1 hsb; omega)
        (fun u' hu' s hs1 hsb h3 => by
          have := hext_nondrop u' (mem_inter.mp hu').1 s hs1 hsb h3
          rwa [hfanDelta_eq] at this)
        (fun u' hu' => by
          have hu'0 := (mem_inter.mp hu').1; have hu'1 := (mem_inter.mp hu').2
          have hE0 : E_card_of u' = 0 := (mem_filter.mp hu'0).2.1
          have hc1u : c1_of u' = layerFanDeltaCount D V q 3 (extB u') b := by dsimp only [c1_of]; rw [ite_eq_left hu'1]
          have hsh1 : shift_of u' = 1 := by dsimp only [shift_of]; rw [ite_eq_left hu'1]
          have h := (hEext_le u' (hV0_sub hu'0)).1
          rw [hsh1, hc1u, hE0] at h; exact Nat.le_zero.mp h)
        (fun u' hu' => by
          have hu'0 := (mem_inter.mp hu').1
          have hW0 : k_wide_of u' = 0 := (mem_filter.mp hu'0).2.2.1
          dsimp only [k_wide_of] at hW0; rw [ite_eq_right (mem_sdiff.mp (hV0_sub hu'0)).2] at hW0; exact hW0)
        (fun u' hu' => by
          have hu'0 := (mem_inter.mp hu').1; have hu'1 := (mem_inter.mp hu').2
          obtain ⟨hfan_u, hu_N, _⟩ := hV1_spec u' hu'1
          have hE0 : E_card_of u' = 0 := (mem_filter.mp hu'0).2.1
          have hPint_le_b : (P_int u').card ≤ b := by have := (hEext_le u' (hV0_sub hu'0)).2 hu'1; omega
          have hPint_ge_b : b ≤ (P_int u').card := by
            dsimp only [P_int]; rw [ite_eq_left hu'1]
            have := minFan3_internal_puncture_ge (by omega) free hfan_u hu_N b (by omega) (by dsimp only [b]; omega); omega
          refine ⟨(hlayer_axioms u' (hV0_sub hu'0)).2.2.2.2.2.1.1, (hlayer_axioms u' (hV0_sub hu'0)).2.2.2.2.2.1.2, ?_, by omega⟩
          intro x hx; dsimp only [P_int] at hx; rw [ite_eq_left hu'1] at hx
          exact fanN3_subset_F_full D V q (mem_fanN3 hfan_u (puncture_sub hu_N hx)))
        (fun u' hu' => ⟨hC1 u' (mem_inter.mp hu').1, hZ_le_F0 u' hu'⟩)
        hsub hdisj hstep hpar hL1
        (by have h := (hEext_le v hvA).1; rw [hc1_eq] at h; exact h.trans hE3)
        (by dsimp only [k_wide_of] at hW3; rw [ite_eq_right (mem_sdiff.mp hvA).2] at hW3; exact hW3)
        hNnd_le hpunc_eq hPint_le (hZ_ge_M_all v hvV)
    -- Aggregate over `V = V_good ∪ V_bad` via Jensen (`half_sq_jensen`, `GQuarter_jensen`) + stationarity!
    have hS_cut_eq : S_cut = ∑ v ∈ V, μ v * (∑ u' ∈ F0, K v u' * (∑ w ∈ V \ F_full D V q, K u' w)) := by
      dsimp only [S_cut]
      have h1 : ∀ u' ∈ F0, μ u' * (∑ w ∈ V \ F_full D V q, K u' w) =
          ∑ v ∈ V, μ v * (K v u' * (∑ w ∈ V \ F_full D V q, K u' w)) := fun u' hu' => by
        rw [← hμ_stat u' (hF0_sub_V hu'), sum_mul]
        exact sum_congr rfl fun v _ => by ring
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun v _ => (mul_sum F0 _ _).symm
    have hG_cut_eq : ∑ u' ∈ F0, μ u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w) =
        ∑ v ∈ V, μ v * (∑ u' ∈ F0, K v u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w)) := by
      have h1 : ∀ u' ∈ F0, μ u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w) =
          ∑ v ∈ V, μ v * (K v u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w)) := fun u' hu' => by
        rw [← hμ_stat u' (hF0_sub_V hu'), sum_mul]
        exact sum_congr rfl fun v _ => by ring
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun v _ => (mul_sum F0 _ _).symm
    have hVg_sum_le1 : ∑ v ∈ V_good, μ v ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hVg_sub fun v hv _ => hμ_nn v hv).trans hμ_sum.le
    constructor
    · have hj := half_sq_jensen hμ_nn hμ_sum (q := q_pt)
      rw [← hqvar_eq, hV_eq, sum_union hV_disj] at hj
      have hbad : ∑ v ∈ V_bad, μ v * (q_pt v ^ 2 / 2) ≤ (1 / 2) * (∑ v ∈ V_bad, μ v) := by
        rw [mul_sum]
        refine sum_le_sum fun v hv => ?_
        have h1 := (hqpt_01 v (hVb_sub hv)).1; have h2 := (hqpt_01 v (hVb_sub hv)).2
        have hsq : q_pt v ^ 2 / 2 ≤ 1 / 2 := by nlinarith
        have hnn := hμ_nn v (hVb_sub hv); nlinarith
      have hgood : ∑ v ∈ V_good, μ v * (q_pt v ^ 2 / 2 - 10 / (b : ℝ)) ≤ S_cut := by
        have hsplit : S_cut =
            (∑ v ∈ V_good, μ v * (∑ u' ∈ F0, K v u' * (∑ w ∈ V \ F_full D V q, K u' w))) +
            (∑ v ∈ V_bad, μ v * (∑ u' ∈ F0, K v u' * (∑ w ∈ V \ F_full D V q, K u' w))) := by
          rw [hS_cut_eq, ← sum_union hV_disj, ← hV_eq]
        have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt_good v hv).1 (hμ_nn v (hVg_sub hv))
        have h2 : 0 ≤ ∑ v ∈ V_bad, μ v * (∑ u' ∈ F0, K v u' * (∑ w ∈ V \ F_full D V q, K u' w)) :=
          sum_nonneg fun v hv => mul_nonneg (hμ_nn v (hVb_sub hv))
            (sum_nonneg fun u' hu' => mul_nonneg (hK_nn v (hVb_sub hv) u') (sum_nonneg fun w _ => hK_nn u' (hF0_sub_V hu') w))
        linarith
      have hrew : ∑ v ∈ V_good, μ v * (q_pt v ^ 2 / 2 - 10 / (b : ℝ)) =
          (∑ v ∈ V_good, μ v * (q_pt v ^ 2 / 2)) - (∑ v ∈ V_good, μ v) * (10 / (b : ℝ)) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      have herr : (∑ v ∈ V_good, μ v) * (10 / (b : ℝ)) ≤ 10 / (b : ℝ) := by
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 10) hbpos.le]
      linarith
    · have hj := GQuarter_jensen hμ_nn hμ_sum (fun v hv => (hqpt_01 v hv).1) (fun v hv => (hqpt_01 v hv).2)
      rw [← hqvar_eq, hV_eq, sum_union hV_disj] at hj
      have hbad : ∑ v ∈ V_bad, μ v * GQuarter (q_pt v) ≤ (11 / 48) * (∑ v ∈ V_bad, μ v) := by
        rw [mul_sum]
        refine sum_le_sum fun v hv => ?_
        have h1 := (hqpt_01 v (hVb_sub hv)).1; have h2 := (hqpt_01 v (hVb_sub hv)).2
        have hGQ_le : GQuarter (q_pt v) ≤ 11 / 48 := by
          have hGQ1 : GQuarter 1 = 11 / 48 := by unfold GQuarter; rw [ite_eq_right (by norm_num)]; norm_num
          have ht := GQuarter_tangent zero_le_one le_rfl h1 h2
          have hgnn : 0 ≤ gQuarter (q_pt v) := gQuarter_nonneg h1 h2
          nlinarith
        have hnn := hμ_nn v (hVb_sub hv); nlinarith
      have hgood : ∑ v ∈ V_good, μ v * (GQuarter (q_pt v) - 18 / (b : ℝ)) ≤
          ∑ u' ∈ F0, μ u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w) := by
        have hsplit : ∑ u' ∈ F0, μ u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w) =
            (∑ v ∈ V_good, μ v * (∑ u' ∈ F0, K v u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w))) +
            (∑ v ∈ V_bad, μ v * (∑ u' ∈ F0, K v u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w))) := by
          rw [hG_cut_eq, ← sum_union hV_disj, ← hV_eq]
        have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt_good v hv).2 (hμ_nn v (hVg_sub hv))
        have h2 : 0 ≤ ∑ v ∈ V_bad, μ v * (∑ u' ∈ F0, K v u' * gQuarter (∑ w ∈ V \ F_full D V q, K u' w)) :=
          sum_nonneg fun v hv => mul_nonneg (hμ_nn v (hVb_sub hv))
            (sum_nonneg fun u' hu' => mul_nonneg (hK_nn v (hVb_sub hv) u') (gQuarter_nonneg
              (sum_nonneg fun w _ => hK_nn u' (hF0_sub_V hu') w)
              (by
                have hle : ∑ w ∈ V \ F_full D V q, K u' w ≤ ∑ w ∈ V, K u' w :=
                  sum_le_sum_of_subset_of_nonneg sdiff_subset fun w _ _ => hK_nn u' (hF0_sub_V hu') w
                linarith [hK_sum_V u' (hF0_sub_V hu')])))
        linarith
      have hrew : ∑ v ∈ V_good, μ v * (GQuarter (q_pt v) - 18 / (b : ℝ)) =
          (∑ v ∈ V_good, μ v * GQuarter (q_pt v)) - (∑ v ∈ V_good, μ v) * (18 / (b : ℝ)) := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      have herr : (∑ v ∈ V_good, μ v) * (18 / (b : ℝ)) ≤ 18 / (b : ℝ) := by
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 18) hbpos.le]
      linarith
  -- Helper: `C19` (`∑ v ∈ F0, μ v * δcore v ≤ ∑ v ∈ F0, μ v * (1 - yF v) + 1 / (2 * b)`):
  have hC19 : ∑ v ∈ F0, μ v * δcore v ≤ (∑ v ∈ F0, μ v * (1 - yF v)) + 1 / (2 * (b : ℝ)) := by
    have hpt : ∀ v ∈ F0, δcore v ≤ (1 - yF v) + 1 / (2 * (b : ℝ)) := by
      intro v hvF0
      have hv0 := (mem_inter.mp hvF0).1; have hv1 := (mem_inter.mp hvF0).2
      obtain ⟨hfan, hvN, hvd1⟩ := hV1_spec v hv1
      have hE0 : E_card_of v = 0 := (mem_filter.mp hv0).2.1
      have hPint_b : (puncture D (V1_N v) v b).card ≤ b := by
        have := (hEext_le v (hV0_sub hv0)).2 hv1; dsimp only [P_int] at this; rw [ite_eq_left hv1] at this; omega
      have hPint_b1 : b - 1 ≤ (puncture D (V1_N v) v (b - 1)).card := by
        have := minFan3_internal_puncture_ge (by omega) free hfan hvN (b - 1) (by omega) (by dsimp only [b]; omega); omega
      have hbfs_int : (bfs D (V1_N v) v b).card ≤ 1 := by
        have hnext := puncture_next_card D (V1_N v) v (b - 1)
        rw [show b - 1 + 1 = b by omega] at hnext; omega
      have hbfs_eq := (V1Clean_bfs_eq_int_union_ext (by omega) free reg hfan hvN hvd1 (by omega) le_rfl).2
      have hsub : bfs D V v b ∩ F_core ⊆ bfs D (V1_N v) v b ∪ (extB v b ∩ F_full D V q) := fun x hx => by
        obtain ⟨hxB, hxFc⟩ := mem_inter.mp hx; rw [hbfs_eq] at hxB
        rcases mem_union.mp hxB with hxN | hxT
        · exact mem_union_left _ hxN
        · exact mem_union_right _ (mem_inter.mpr ⟨by dsimp only [extB]; rwa [ite_eq_left hv1], V1Clean_subset_F_full D V q hxFc⟩)
      have hc : (bfs D V v b ∩ F_core).card ≤ 1 + (extB v b ∩ F_full D V q).card :=
        ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)
      have hR : ((bfs D V v b ∩ F_core).card : ℝ) ≤ 1 + ((extB v b ∩ F_full D V q).card : ℝ) := by exact_mod_cast hc
      have h1r : 1 / (r : ℝ) ≤ 1 / (2 * (b : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have hdiv := div_le_div_of_nonneg_right hR hrpos.le
      rw [add_div] at hdiv
      dsimp only [δcore, yF]; linarith
    have hF0_sub_V : F0 ⊆ V := inter_subset_left.trans (hV0_sub.trans sdiff_subset)
    have h1 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt v hv) (hμ_nn v (hF0_sub_V hv))
    simp_rw [mul_add, sum_add_distrib, ← sum_mul] at h1
    have hsumF0 : ∑ v ∈ F0, μ v ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hF0_sub_V fun v hv _ => hμ_nn v hv).trans hμ_sum.le
    nlinarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 2 * (b : ℝ))]
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC78.1, hC78.2, hC9, hC10, hC11, hC12, hC13, hC14, hC15, hC16, hC17, hC18, hC19⟩

/-- **100% UNCONDITIONAL EVEN-`q` THIRD SUBDIAGONAL THEOREM (`6000 ≤ q` Even):**
For EVERY even `q ≥ 6000`, every `q`-free digraph with minimum out-degree `≥ q + 3` has `> q * (q + 3)` vertices! -/
theorem chdegAt_subdiag3_even_ge_6000 {q : ℕ} (hq6000 : 6000 ≤ q) (heven : Even q) :
    CHdegAt q (q + 3) :=
  chdegAt_subdiag3_even_ge_6000_of_bundle hq6000 heven fun _ _ _ free reg =>
    evenQ3DischargingBundle_ge_6000 hq6000 (Nat.even_iff.mp heven) free reg

/-- **100% UNCONDITIONAL ALL-`q` THIRD SUBDIAGONAL THEOREM (`6000 ≤ q`, BOTH ODD AND EVEN `q`!):**
Combines Wave 3 (`TiltedBallWalkQ3Odd.chdegAt_subdiag3_odd_ge_77`) with Wave 4A+4B
(`evenQ3DischargingBundle_ge_6000` + `ballWalk_tilted_q3_even_ge_6000`) to close the third subdiagonal
`r = q + 3` unconditionally for EVERY `q ≥ 6000` regardless of parity! -/
theorem chdegAt_subdiag3_ge_6000 {q : ℕ} (hq6000 : 6000 ≤ q) :
    CHdegAt q (q + 3) :=
  chdegAt_subdiag3_ge_6000_of_bundle hq6000 fun heven _ _ _ free reg =>
    evenQ3DischargingBundle_ge_6000 hq6000 (Nat.even_iff.mp heven) free reg

/-- info: 'LeanCH.Subdiagonal.evenQ3DischargingBundle_ge_6000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evenQ3DischargingBundle_ge_6000

/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag3_even_ge_6000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chdegAt_subdiag3_even_ge_6000

/-- info: 'LeanCH.Subdiagonal.chdegAt_subdiag3_ge_6000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chdegAt_subdiag3_ge_6000

end LeanCH.Subdiagonal
