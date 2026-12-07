import checkpoints.subdiagonal.CompleteFanDichotomy

/-!
# Minimal `Δ = 2` Collar Fans (`MinFan2`) & `loss = 0` Greedy Peeling (`r = q + 2`)
(`checkpoints/subdiagonal/MinFan2.lean`)

Provides the self-contained structural foundation for the unconditional non-bi-regular
second-subdiagonal theorem `CHdegAt q (q + 2)` (`q ≥ 395`):

1. **`setBall2` / `setLayer2`:** `T₀`-rooted BFS balls and disjoint layers (named cleanly to avoid
   namespace clashes with `FanBudgetRelV.setBall`).
2. **`IsMinFan2` / `HasMinFan2` & `exists_minFan2_of_closed_sinkFree`:**
   A minimal `Δ = 2` fan `(N', T)` is a strongly connected `q`-free subset `N' ⊆ V` of size
   `q + 1 ≤ |N'| ≤ q + 2`, disjoint from `T ⊆ V` (`|T| = q + 1`), with `outN D V z ⊆ N' ∪ T`.
   Any closed sink-free `q`-free subset `M` of size `≤ q + 2` facing `T` of size `≤ q + 1`
   contains such a sink SCC `N' ⊆ M`.
3. **`sc_qfree_outdeg_le_delta` & `sc_qfree_outdeg_le_two`:**
   4-line BFS proof that every vertex of a strongly connected `q`-free digraph on `≤ q + Δ`
   vertices has internal out-degree `≤ Δ` (hence `≤ 2` on `IsMinFan2`).
4. **`minFan2_V1_card_ge`, `minFan2_dist_V1_le`, `minFan2_ball_disj`:**
   From `CH(q, 2)` (`above_diagonal_all`), `|N' \ V₁| ≤ 3`, so every `x ∈ N'` reaches a
   `T`-complete vertex `v₁ ∈ V₁` in `≤ 3` steps, forcing `Disjoint (setBall2 D V T₀ (s - 1)) N'`
   for all `8 ≤ q`, `T₀ ⊆ T`, and `1 ≤ s ≤ q / 2 + 1`.
5. **`minFan2_internal_puncture_ge`:**
   Every `w ∈ N'` with internal out-degree `k_w = (outN D N' w).card ∈ {1, 2}` satisfies
   `k_w + s - 1 ≤ (puncture D N' w s).card` whenever `k_w + s - 1 ≤ q`, giving exact
   `-k_w / +k_w` cancellation against `|outN D T w| = q + 2 - k_w`.
6. **`closed_shell_retained_budget_of_no_minFan2`:**
   5-line greedy peeling at `loss = 0` (`|N| ≤ q + 2`, `¬ HasMinFan2 D V q N T`) with total
   cross-arc cost `≤ q + 2`, unified seamlessly with `closed_shell_retained_budget_le_sq` for
   all safe `loss ≥ 1` steps.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. `T₀`-Rooted Balls & Disjoint Layer System (`setBall2` / `setLayer2`) -/

/-- Iterative ball from a seed set `T₀` inside `(D, V)`. -/
noncomputable def setBall2 (D : CH.Digraph) (V T₀ : Finset ℕ) : ℕ → Finset ℕ
  | 0 => T₀
  | m + 1 => by
      classical exact setBall2 D V T₀ m ∪ V.filter (fun y => ∃ x ∈ setBall2 D V T₀ m, D x y = true)

theorem setBall2_mono (D : CH.Digraph) (V T₀ : Finset ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    setBall2 D V T₀ m₁ ⊆ setBall2 D V T₀ m₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx; unfold setBall2; exact mem_union_left _ (ih hx)

theorem setBall2_sub {D : CH.Digraph} {V T₀ : Finset ℕ} (hT₀ : T₀ ⊆ V) :
    ∀ m, setBall2 D V T₀ m ⊆ V
  | 0 => hT₀
  | m + 1 => by
      classical exact union_subset (setBall2_sub hT₀ m) (filter_subset _ V)

theorem setBall2_walk {D : CH.Digraph} {V T₀ : Finset ℕ} (hT₀ : T₀ ⊆ V) :
    ∀ m x, x ∈ setBall2 D V T₀ m → ∃ t ∈ T₀, ∃ l ≤ m, Walk D V t x l
  | 0, x, hx => ⟨x, hx, 0, le_rfl, .refl x⟩
  | m + 1, x, hx => by
      classical
      unfold setBall2 at hx
      rcases mem_union.mp hx with hprev | hnew
      · obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hT₀ m x hprev
        exact ⟨t, ht, l, by omega, wk⟩
      · obtain ⟨hxV, y, hy, hyx⟩ := mem_filter.mp hnew
        obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hT₀ m y hy
        exact ⟨t, ht, l + 1, by omega, wk.snoc hxV hyx⟩

/-- Disjoint BFS layers starting at `L 1 = T₀`, `L (m + 2) = setBall2 (m + 1) \ setBall2 m`. -/
noncomputable def setLayer2 (D : CH.Digraph) (V T₀ : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => T₀
  | m + 2 => by classical exact setBall2 D V T₀ (m + 1) \ setBall2 D V T₀ m

theorem biUnion_setLayer2 (D : CH.Digraph) (V T₀ : Finset ℕ) :
    ∀ s, 1 ≤ s → (Icc 1 s).biUnion (setLayer2 D V T₀) = setBall2 D V T₀ (s - 1) := by
  classical
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => simp [setLayer2, setBall2]
  | succ s hs ih =>
    have heq : Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [heq, biUnion_insert, ih]
    have hlayer : setLayer2 D V T₀ (s + 1) = setBall2 D V T₀ s \ setBall2 D V T₀ (s - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      rfl
    rw [hlayer, Nat.add_sub_cancel, sdiff_union_of_subset (setBall2_mono D V T₀ (by omega))]

theorem setLayer2_disj (D : CH.Digraph) (V T₀ : Finset ℕ) :
    ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (setLayer2 D V T₀ i) (setLayer2 D V T₀ j) := by
  classical
  intro i j hi hj hne
  wlog hlt : i < j generalizing i j
  · exact (this j i hj hi hne.symm (by omega)).symm
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have hsub_i : setLayer2 D V T₀ i ⊆ setBall2 D V T₀ m := by
    have h1 : setLayer2 D V T₀ i ⊆ (Icc 1 i).biUnion (setLayer2 D V T₀) :=
      subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi, le_rfl⟩)
    rw [biUnion_setLayer2 D V T₀ i hi] at h1
    exact h1.trans (setBall2_mono D V T₀ (by omega))
  exact disjoint_left.mpr fun x hxi hxj => (mem_sdiff.mp hxj).2 (hsub_i hxi)

theorem setLayer2_step (D : CH.Digraph) (V T₀ : Finset ℕ) :
    ∀ i, 1 ≤ i → ∀ v ∈ setLayer2 D V T₀ i,
      outN D V v ⊆ (Icc 1 (i + 1)).biUnion (setLayer2 D V T₀) := by
  classical
  intro i hi v hv y hy
  rw [biUnion_setLayer2 D V T₀ (i + 1) (by omega), Nat.add_sub_cancel]
  have hv_ball : v ∈ setBall2 D V T₀ (i - 1) := by
    rw [← biUnion_setLayer2 D V T₀ i hi]
    exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi, le_rfl⟩, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hv_ball
  unfold setBall2
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hy).1, v, hv_ball, (mem_outN.mp hy).2⟩)

/-! ### 2. Minimal `Δ = 2` Fan Definition & Sink-SCC Extraction -/

/-- A minimal `Δ = 2` fan `(N', T)` inside `(D, V)`: a strongly connected `q`-free subset `N' ⊆ V`
of size `q + 1 ≤ |N'| ≤ q + 2`, disjoint from `T ⊆ V` (`|T| = q + 1`), with `outN D V z ⊆ N' ∪ T`. -/
def IsMinFan2 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (N' T : Finset ℕ) : Prop :=
  N' ⊆ V ∧ T ⊆ V ∧ Disjoint N' T ∧
  q + 1 ≤ N'.card ∧ N'.card ≤ q + 2 ∧ T.card = q + 1 ∧
  (∀ x ∈ N', ∀ y ∈ N', ∃ m, Walk D N' x y m) ∧
  (∀ z ∈ N', outN D V z ⊆ N' ∪ T)

/-- Layer pair `(N, T)` contains a minimal `Δ = 2` fan `N' ⊆ N`. -/
def HasMinFan2 (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (N T : Finset ℕ) : Prop :=
  ∃ N' ⊆ N, IsMinFan2 D V q N' T

/-- Every strongly connected set of size `≥ 2` is sink-free. -/
theorem minFan2_sinkFree {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (hfan : IsMinFan2 D V q N' T) :
    ∀ z ∈ N', 1 ≤ (outN D N' z).card := by
  classical
  intro z hz
  have hne : (N'.erase z).Nonempty := card_pos.mp (by rw [card_erase_of_mem hz]; have := hfan.2.2.2.1; omega)
  obtain ⟨y, hy⟩ := hne
  have hyne : y ≠ z := (mem_erase.mp hy).1
  have hyN' : y ∈ N' := mem_of_mem_erase hy
  obtain ⟨m, wk⟩ := hfan.2.2.2.2.2.2.1 z hz y hyN'
  cases wk with
  | refl => exact absurd rfl hyne
  | @step _ b _ _ hb hzb _ =>
    exact card_pos.mpr ⟨b, mem_outN.mpr ⟨hb, hzb⟩⟩

/-- Any nonempty closed sink-free subset `M ⊆ V` of size `≤ q + 2` facing `T ⊆ V` of size `≤ q + 1`
in a `q`-free `(q + 2)`-min-out-degree host contains a minimal `Δ = 2` fan `N' ⊆ M`. -/
theorem exists_minFan2_of_closed_sinkFree {D : CH.Digraph} {V M T : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (hMV : M ⊆ V) (hTV : T ⊆ V) (hMT : Disjoint M T)
    (hMne : M.Nonempty) (hMle : M.card ≤ q + 2) (hTle : T.card ≤ q + 1)
    (hnosink : ∀ z ∈ M, 1 ≤ (outN D M z).card)
    (hclosed : ∀ z ∈ M, outN D V z ⊆ M ∪ T)
    (hdeg : ∀ z ∈ M, q + 2 ≤ (outN D V z).card) :
    HasMinFan2 D V q M T := by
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
  have hN'le : N'.card ≤ q + 2 := (card_le_card hN'sub).trans hMle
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
  have hTcard : T.card = q + 1 := by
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

/-! ### 3. Strongly Connected Degree Cap (`sc_qfree_outdeg_le_delta` & `sc_qfree_outdeg_le_two`) -/

private theorem bfs_nonempty_of_le {D : CH.Digraph} {W : Finset ℕ} {u : ℕ} (hu : u ∈ W) :
    ∀ {L i}, i ≤ L → (bfs D W u L).Nonempty → (bfs D W u i).Nonempty
  | 0, i, hi, hne => by rw [Nat.le_zero.mp hi]; exact hne
  | L + 1, i, hi, hne => by
      by_cases heq : i = L + 1
      · rw [heq]; exact hne
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨p, hp, _⟩ := bfs_parent hu (by omega : 1 ≤ L + 1) hz
        rw [Nat.add_sub_cancel] at hp
        exact bfs_nonempty_of_le hu (by omega) ⟨p, hp⟩

/-- **4-Line Strongly Connected Degree Cap:** In any strongly connected `q`-free digraph on
`2 ≤ |N'| ≤ q + Δ` vertices, every vertex `w ∈ N'` has internal out-degree `≤ Δ`. -/
theorem sc_qfree_outdeg_le_delta {D : CH.Digraph} {N' : Finset ℕ} {q Δ w : ℕ}
    (hq : 1 ≤ q) (free : QFree D N' q)
    (hmin2 : 2 ≤ N'.card) (hcard : N'.card ≤ q + Δ)
    (hsc : ∀ x ∈ N', ∀ y ∈ N', ∃ m, Walk D N' x y m) (hw : w ∈ N') :
    (outN D N' w).card ≤ Δ := by
  classical
  have hne : (N'.erase w).Nonempty := card_pos.mp (by rw [card_erase_of_mem hw]; omega)
  obtain ⟨u, hu⟩ := hne
  have hune : u ≠ w := (mem_erase.mp hu).1
  have huN' : u ∈ N' := mem_of_mem_erase hu
  obtain ⟨m, wk_uw⟩ := hsc u huN' w hw
  have hpred : ∃ p ∈ N', D p w = true := by
    cases m with
    | zero => cases wk_uw; exact absurd rfl hune
    | succ m' =>
      obtain ⟨p, wy, _, hpw⟩ := wk_uw.unsnoc
      have hpN' : p ∈ N' := by
        rcases wy.end_mem_or with rfl | hp
        · exact huN'
        · exact hp
      exact ⟨p, hpN', hpw⟩
  obtain ⟨p, hpN', hpw⟩ := hpred
  have hex : ∃ l, p ∈ ball D N' w l := by
    obtain ⟨l, wk⟩ := hsc w hw p hpN'
    exact ⟨l, mem_ball.mpr ⟨hpN', l, le_rfl, wk⟩⟩
  let L := Nat.find hex
  have hpB : p ∈ ball D N' w L := Nat.find_spec hex
  have hL1 : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0] at hpB
    obtain ⟨_, j, hj, wk⟩ := mem_ball.mp hpB
    have hj0 : j = 0 := by omega
    subst hj0
    cases wk
    exact loopfree free hq hw hpw
  have hpNotPrev : p ∉ ball D N' w (L - 1) := Nat.find_min hex (by omega)
  have hpLayer : p ∈ bfs D N' w L := by
    rw [bfs_pos (by omega)]
    exact mem_sdiff.mpr ⟨hpB, hpNotPrev⟩
  have hqL : q ≤ L := by
    by_contra hlt
    exact free w (L + 1) (by omega) (by omega) ((bfs_depth L p hpLayer).snoc hw hpw)
  have hsub : (Icc 0 L).biUnion (bfs D N' w) ⊆ N' :=
    biUnion_subset.mpr fun i _ => bfs_sub hw i
  have hle := card_le_card hsub
  rw [card_biUnion (fun i _ j _ hne => bfs_disj i j hne)] at hle
  have h1mem : 1 ∈ Icc 0 L := mem_Icc.mpr ⟨by omega, hL1⟩
  rw [← add_sum_erase _ _ h1mem, bfs_one_eq_outN free hq hw] at hle
  have hrest : ((Icc 0 L).erase 1).card ≤ ∑ i ∈ (Icc 0 L).erase 1, (bfs D N' w i).card := by
    calc ((Icc 0 L).erase 1).card
        = ∑ _i ∈ (Icc 0 L).erase 1, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ (Icc 0 L).erase 1, (bfs D N' w i).card :=
          sum_le_sum fun i hi =>
            card_pos.mpr (bfs_nonempty_of_le hw (mem_Icc.mp (mem_of_mem_erase hi)).2 ⟨p, hpLayer⟩)
  have herase_card : ((Icc 0 L).erase 1).card = L := by
    rw [card_erase_of_mem h1mem, Nat.card_Icc]; omega
  omega

/-- Every vertex of a minimal `Δ = 2` fan `N'` has internal out-degree `≤ 2`. -/
theorem sc_qfree_outdeg_le_two {D : CH.Digraph} {V N' T : Finset ℕ} {q w : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (hfan : IsMinFan2 D V q N' T) (hw : w ∈ N') :
    (outN D N' w).card ≤ 2 :=
  sc_qfree_outdeg_le_delta hq (free.mono_set hfan.1) (by have := hfan.2.2.2.1; omega)
    hfan.2.2.2.2.1 hfan.2.2.2.2.2.2.1 hw

/-! ### 4. `V₁`-Core Distance, `T`-Ball Disjointness, & Internal Puncture Growth -/

/-- In any minimal `Δ = 2` fan `N'`, `CH(q, 2)` forces at least `q - 1` vertices of internal
out-degree `1` (hence at most `3` vertices in `H = N' \ V₁`). -/
theorem minFan2_V1_card_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFan2 D V q N' T) :
    let V1 := N'.filter (fun w => (outN D N' w).card = 1)
    q - 1 ≤ V1.card ∧ (N' \ V1).card ≤ 3 := by
  intro V1
  have hmin1 := minFan2_sinkFree (by omega) hfan
  have hN'ne : N'.Nonempty := card_pos.mp (by have := hfan.2.2.2.1; omega)
  have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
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

/-- Every vertex `x ∈ N'` reaches a `V₁` vertex (internal out-degree `1`) within `≤ 3` steps inside `N'`. -/
theorem minFan2_dist_V1_le {D : CH.Digraph} {V N' T : Finset ℕ} {q x : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFan2 D V q N' T) (hx : x ∈ N') :
    ∃ v₁ ∈ N', (outN D N' v₁).card = 1 ∧ ∃ m ≤ 3, Walk D N' x v₁ m := by
  let V1 := N'.filter (fun w => (outN D N' w).card = 1)
  obtain ⟨hV1ge, hHle⟩ : q - 1 ≤ V1.card ∧ (N' \ V1).card ≤ 3 :=
    minFan2_V1_card_ge hq2 free hfan
  classical
  obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < V1.card)
  have hex : ∃ l, (ball D N' x l ∩ V1).Nonempty := by
    obtain ⟨l, wk⟩ := hfan.2.2.2.2.2.2.1 x hx v0 (mem_filter.mp hv0).1
    exact ⟨l, v0, mem_inter.mpr ⟨mem_ball.mpr ⟨(mem_filter.mp hv0).1, l, le_rfl, wk⟩, hv0⟩⟩
  let d := Nat.find hex
  obtain ⟨v₁, hv₁⟩ := Nat.find_spec hex
  obtain ⟨hv₁B, hv₁V1⟩ := mem_inter.mp hv₁
  have hd_le3 : d ≤ 3 := by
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
                card_pos.mpr (bfs_nonempty_of_le hx (by have := mem_range.mp hi; omega) ⟨v₁, hv₁Layer⟩)
      omega
  obtain ⟨_, m, hmd, wk⟩ := mem_ball.mp hv₁B
  exact ⟨v₁, (mem_filter.mp hv₁V1).1, (mem_filter.mp hv₁V1).2, m, by omega, wk⟩

/-- Every `v₁ ∈ V₁(N')` is complete to `T`. -/
theorem minFan2_V1_complete_T {D : CH.Digraph} {V N' T : Finset ℕ} {q v₁ : ℕ}
    (hfan : IsMinFan2 D V q N' T) (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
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
  have hTeq : outN D T v₁ = T := eq_of_subset_of_card_le outN_subset (by rw [hfan.2.2.2.2.2.1]; omega)
  intro t ht
  rw [← hTeq] at ht
  exact mem_outN.mpr ⟨hfan.2.1 (mem_outN.mp ht).1, (mem_outN.mp ht).2⟩

/-- No walk of length `m ≤ q - 4` in `(D, V)` leads from `T` back into `N'`. -/
theorem minFan2_no_short_walk_T_to_N' {D : CH.Digraph} {V N' T : Finset ℕ} {q t x m : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hfan : IsMinFan2 D V q N' T) (ht : t ∈ T) (hx : x ∈ N') (hm : m + 4 ≤ q) :
    ¬ Walk D V t x m := by
  intro wk1
  obtain ⟨v₁, hv₁N', hd1, j, hj3, wk2⟩ := minFan2_dist_V1_le hq2 free hfan hx
  have hv₁t : D v₁ t = true := (mem_outN.mp (minFan2_V1_complete_T hfan reg hv₁N' hd1 ht)).2
  exact free v₁ (m + j + 1) (by omega) (by omega)
    (.step (hfan.2.1 ht) hv₁t (wk1.append (wk2.mono hfan.1)))

/-- For all `8 ≤ q`, `T₀ ⊆ T`, and `1 ≤ s ≤ q / 2 + 1`, `setBall2 D V T₀ (s - 1)` is disjoint from `N'`. -/
theorem minFan2_ball_disj {D : CH.Digraph} {V N' T T₀ : Finset ℕ} {q s : ℕ}
    (hq8 : 8 ≤ q) (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hfan : IsMinFan2 D V q N' T) (hT₀ : T₀ ⊆ T) (hs1 : 1 ≤ s) (hsq : s ≤ q / 2 + 1) :
    Disjoint (setBall2 D V T₀ (s - 1)) N' := by
  refine disjoint_left.mpr fun x hxb hxN' => ?_
  obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk (hT₀.trans hfan.2.1) (s - 1) x hxb
  exact minFan2_no_short_walk_T_to_N' (by omega) free reg hfan (hT₀ ht) hxN' (by omega) wk

/-- **4-Line Internal Ball Growth:** Every `w ∈ N'` with `k_w = (outN D N' w).card` satisfies
`k_w + s - 1 ≤ (puncture D N' w s).card` whenever `1 ≤ s` and `k_w + s - 1 ≤ q`. -/
theorem minFan2_internal_puncture_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q w : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFan2 D V q N' T) (hw : w ∈ N') :
    ∀ s, 1 ≤ s → (outN D N' w).card + s - 1 ≤ q →
      (outN D N' w).card + s - 1 ≤ (puncture D N' w s).card := by
  classical
  have hfreeN' : QFree D N' q := free.mono_set hfan.1
  have hmin1 := minFan2_sinkFree (by omega) hfan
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
    · exact hbig.trans (card_le_card (puncture_mono (by omega)))
    · have hBcard : (ball D N' w s).card ≤ q := by
        rw [ball_card_puncture hw s]; omega
      obtain ⟨u, huB, hsink⟩ := exists_sink (hfreeN'.mono_set ball_subset)
        ⟨w, self_mem_ball hw⟩ hBcard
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
      have hsub : insert y (puncture D N' w s) ⊆ puncture D N' w (s + 1) :=
        insert_subset (mem_sdiff.mp hyNew).1 (puncture_mono (by omega))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (mem_sdiff.mp hyNew).2] at hc
      omega

/-- Internal puncture `puncture D N' w s` embeds into `puncture D V w s ∩ N'`. -/
theorem minFan2_internal_puncture_sub {D : CH.Digraph} {V N' : Finset ℕ} {w s : ℕ}
    (hN'V : N' ⊆ V) (hw : w ∈ N') :
    puncture D N' w s ⊆ puncture D V w s ∩ N' := by
  intro x hx
  have hxN' : x ∈ N' := puncture_sub hw hx
  have hxNe : x ≠ w := fun he => root_not_mem_puncture (he ▸ hx)
  obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
  have hballV : x ∈ ball D V w s :=
    mem_ball.mpr ⟨hN'V hxN', m, (mem_Icc.mp hm).2, (bfs_depth m x hxm).mono hN'V⟩
  rw [ball_eq_insert_puncture (hN'V hw) s, mem_insert] at hballV
  exact mem_inter.mpr ⟨hballV.resolve_left hxNe, hxN'⟩

/-! ### 5. Greedy `loss = 0` Peeling (`closed_shell_retained_budget_of_no_minFan2`) -/

/-- `r = q + 2` greedy-peeling retained-budget theorem:
uses `closed_shell_retained_budget_le_sq` when `(N.card - 1) / q ≤ loss`, and greedy peeling
with total cross-arc cost `≤ q + 2` when `loss = 0 ∧ q < N.card ∧ N.card ≤ q + 2` under
`¬ HasMinFan2 D V q N T`! -/
theorem closed_shell_retained_budget_of_no_minFan2
    {D : CH.Digraph} {V U N T : Finset ℕ} {q d h loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V)
    (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 2 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 2 ≤ (outN D V z).card)
    (noMinFan2 : ¬ HasMinFan2 D V q N T)
    (nq : N.card ≤ q * q)
    (hsize : h ≤ N.card)
    (width : N.card + d ≤ (q + 2) + h) (d1 : 1 ≤ d)
    (short : T.card + loss < q + 2)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card ≤ q + 2)) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) +
          (if loss = 0 ∧ q < N.card then q + 2 else peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  have hsafe_branch : (N.card - 1) / q ≤ loss →
      ∃ S ⊆ N, S.card = h ∧
        (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
        (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
          U.card + h + h * (d - (loss + 1)) +
            (if loss = 0 ∧ q < N.card then q + 2 else peelCap q N.card - peelCap q (N.card - h)) := by
    intro hsafe
    have hnot0 : ¬ (loss = 0 ∧ q < N.card) := by
      rintro ⟨hl0, hqN⟩
      have hdiv : 1 ≤ (N.card - 1) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    rw [ite_eq_right hnot0]
    exact closed_shell_retained_budget_le_sq free (by omega) nv un closedU closedN degU degN
      nq hsize width hsafe d1 short
  rcases hsafe_or with hsafe | ⟨hloss0, hNle⟩
  · exact hsafe_branch hsafe
  · by_cases hNq : N.card ≤ q
    · refine hsafe_branch ?_
      rw [Nat.div_eq_of_lt (by omega)]; omega
    · subst hloss0
      have hqN : q < N.card := by omega
      have hTle : T.card ≤ q + 1 := by omega
      -- Inductive greedy construction of `S ⊆ N` of size `i` with `pos` and cross-arc sum `≤ q + 2`:
      have hgreedy : ∀ i ≤ N.card,
          ∃ S ⊆ N, S.card = i ∧
            (∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card) ∧
            (∑ z ∈ S, (outN D (N \ S) z).card) ≤
              (if N.card - i ≤ q + 1 ∧ N.card = q + 2 then q + 1 else 0) +
              (if N.card - i ≤ q then 1 else 0) := by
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
          have hMcard : M.card = N.card - i := by
            have := card_sdiff_add_card_eq_card hSN; dsimp only [M]; omega
          have hMne : M.Nonempty := card_pos.mp (by omega)
          -- Pick next vertex `w ∈ M` with `1 ≤ |outN D (U ∪ S) w|` and controlled cross-arcs:
          have hstep : ∃ w ∈ M, 1 ≤ (outN D (U ∪ S) w).card ∧
              (outN D (M.erase w) w).card ≤
                (if N.card - (i + 1) ≤ q + 1 ∧ N.card = q + 2 then q + 1 else 0) +
                (if N.card - (i + 1) ≤ q then 1 else 0) -
                ((if N.card - i ≤ q + 1 ∧ N.card = q + 2 then q + 1 else 0) +
                 (if N.card - i ≤ q then 1 else 0)) := by
            by_cases hsink : ∃ w ∈ M, (outN D M w).card = 0
            · obtain ⟨w, hwM, hw0⟩ := hsink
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
            · have hnosink : ∀ z ∈ M, 1 ≤ (outN D M z).card := fun z hz => by
                by_contra h0; exact hsink ⟨z, hz, by omega⟩
              have hMgtq : q < M.card := by
                by_contra hle
                obtain ⟨s, hs, hsk⟩ := exists_sink (free.mono_set (hMsub.trans nv)) hMne (by omega : M.card ≤ q)
                obtain ⟨y, hy⟩ := card_pos.mp (hnosink s hs)
                exact hsk y (mem_outN.mp hy).1 (mem_outN.mp hy).2
              have htoUS : ∃ w ∈ M, 1 ≤ (outN D (U ∪ S) w).card := by
                by_contra! hall0
                have hclM : ∀ z ∈ M, outN D V z ⊆ M ∪ T := by
                  intro z hz y hy
                  rcases mem_union.mp (closedN z (hMsub hz) hy) with hun | hyT
                  · rcases mem_union.mp hun with hyU | hyN
                    · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩
                      have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                    · by_cases hyS : y ∈ S
                      · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩
                        have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                      · exact mem_union_left _ (mem_sdiff.mpr ⟨hyN, hyS⟩)
                  · exact mem_union_right _ hyT
                obtain ⟨N', hN'M, hN'fan⟩ := exists_minFan2_of_closed_sinkFree hq2 free
                  (hMsub.trans nv) tv (nt.mono_left hMsub) hMne (by omega) hTle
                  hnosink hclM (fun z hz => degN z (hMsub hz))
                exact noMinFan2 ⟨N', hN'M.trans hMsub, hN'fan⟩
              obtain ⟨w, hwM, hwUS⟩ := htoUS
              refine ⟨w, hwM, hwUS, ?_⟩
              by_cases hM2 : M.card = q + 2
              · have hrem : (outN D (M.erase w) w).card ≤ q + 1 := by
                  have := card_le_card (outN_subset (D := D) (W := M.erase w) (y := w))
                  rw [card_erase_of_mem hwM] at this; omega
                split_ifs <;> omega
              · have hM1 : M.card = q + 1 := by omega
                have hdeg1 := qfree_card_succ_outdeg_one (by omega) (free.mono_set (hMsub.trans nv)) hM1 hnosink
                have hrem : (outN D (M.erase w) w).card ≤ 1 := by
                  have hsub : outN D (M.erase w) w ⊆ outN D M w := fun y hy =>
                    mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
                  exact (card_le_card hsub).trans (hdeg1 w hwM).le
                split_ifs <;> omega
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
              (if N.card - (i + 1) ≤ q + 1 ∧ N.card = q + 2 then q + 1 else 0) +
              (if N.card - (i + 1) ≤ q then 1 else 0) := by
            change (∑ z ∈ insert w S, (outN D (N \ S') z).card) ≤ _
            rw [sum_insert hwNotS, hrem_eq]
            have hmono_S : ∑ z ∈ S, (outN D (M.erase w) z).card ≤ ∑ z ∈ S, (outN D (N \ S) z).card :=
              sum_le_sum fun z _ => card_le_card fun y hy =>
                mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            have hstep_mono :
                (if N.card - i ≤ q + 1 ∧ N.card = q + 2 then q + 1 else 0) +
                (if N.card - i ≤ q then 1 else 0) ≤
                (if N.card - (i + 1) ≤ q + 1 ∧ N.card = q + 2 then q + 1 else 0) +
                (if N.card - (i + 1) ≤ q then 1 else 0) := by split_ifs <;> omega
            omega
          exact ⟨S', hS'N, hS'card, hS'pos, hS'cross⟩
      obtain ⟨S, hSN, hScard, hSpos, hScross⟩ := hgreedy h hsize
      have htotal : (∑ z ∈ S, (outN D (N \ S) z).card) ≤ q + 2 := by
        have : (if N.card - h ≤ q + 1 ∧ N.card = q + 2 then q + 1 else 0) +
            (if N.card - h ≤ q then 1 else 0) ≤ q + 2 := by split_ifs <;> omega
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
        have := degU v vu; omega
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
      have costs : (∑ z ∈ S, (d - (outN D (U ∪ S) z).card)) ≤ h * (d - 1) + (q + 2) := by
        calc _ ≤ ∑ z ∈ S, (d - 1 + (outN D (N \ S) z).card) :=
              sum_le_sum fun z hz => by have := keep z hz; omega
          _ = h * (d - 1) + ∑ z ∈ S, (outN D (N \ S) z).card := by
              rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), hScard]
          _ ≤ h * (d - 1) + (q + 2) := Nat.add_le_add_left htotal _
      refine ⟨S, hSN, hScard, pos, ?_⟩
      rw [ite_eq_left ⟨rfl, hqN⟩, card_union_of_disjoint ds, sum_union ds, zero, zero_add, hScard,
          zero_add]
      omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.sc_qfree_outdeg_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.sc_qfree_outdeg_le_two
/-- info: 'LeanCH.Subdiagonal.minFan2_ball_disj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.minFan2_ball_disj
/-- info: 'LeanCH.Subdiagonal.minFan2_internal_puncture_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.minFan2_internal_puncture_ge
/-- info: 'LeanCH.Subdiagonal.closed_shell_retained_budget_of_no_minFan2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_shell_retained_budget_of_no_minFan2
