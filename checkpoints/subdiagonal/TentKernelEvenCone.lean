import checkpoints.subdiagonal.TentKernelParabolic

/-!
# Unconditional Even-`q` Tent-Kernel Parabolic Cone (`checkpoints/subdiagonal/TentKernelEvenCone.lean`)

Bridges the side agent's log-free reach-`(b + 1)` even kernel (`TentKernelRedistWalk`) with our
parity-free Antitone-Abel dip-kill (`TentKernelParabolic`) and backward-jumping minimal-fan
collision engine (`ParabolicBackwardJump`), proving unconditionally (NO `Route1BConservation`,
NO `Real.log`, NO Padé bounds, NO `q`-by-`q` tables):

  `chdegAt_parabolic_tent_even_23`:
    `Even q → 304 ≤ q → 3 ≤ Δ → (24 * Δ - 4) * (Δ - 1) < q + Δ - 1 → CHdegAt q (q + Δ)`

Closes all even `Δ = 3` and `Δ = 4` from `q ≥ 304`, even `Δ = 5` from `q ≥ 462`, and the entire
infinite even parabolic cone `Δ ≲ 0.204 √q`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Shared Layer, Sink-SCC, and Internal Puncture Primitives -/

private theorem tke_low_pLinC_70 {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔq : Δ ≤ q) (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ) :
    ∀ v ∈ V, ∀ s, s ≤ q / 2 → pLinC (q + Δ) 1 s ≤ (puncture D V v s).card := by
  have hraw := subdiag_pLin_collar_floor_70 (by omega) (by omega) hwedge free reg
  intro v hv s hs
  cases s with
  | zero => simp [pLinC_zero]
  | succ s' =>
    have h := hraw (s' + 1) (by omega) (by omega) v hv
    unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h

private theorem tke_clean_card_bounds {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ} (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    {i : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ b₁ + 1) :
    (L i).card ≤ q + Δ ∧ (2 ≤ i → q + Δ - 1 ≤ (L i).card) := by
  by_cases hi2 : 2 ≤ i
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hd := hC.hDrop m (by omega) (by omega)
    by_cases hf : HasMinFanDelta D V q Δ (L m) (L (m + 1))
    · have := hd.1 hf; exact ⟨by omega, fun _ => by omega⟩
    · have := hd.2 hf; exact ⟨by omega, fun _ => by omega⟩
  · have hi_eq : i = 1 := by omega
    subst hi_eq; exact ⟨by rw [hC.hL1]; omega, fun h => absurd h (by omega)⟩

private theorem tke_clean_parent_walk {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ} (hC : IsCleanLayerSystem D V q Δ b₁ shift L) :
    ∀ {m i x}, 1 ≤ m → m ≤ i → i ≤ b₁ + 1 → x ∈ L i →
      ∃ u ∈ L m, Walk D ((Icc m i).biUnion L) u x (i - m) := by
  intro m i x hm1 hmi hib hx
  obtain ⟨k, rfl⟩ : ∃ k, i = m + k := ⟨i - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear hmi
  induction k generalizing x with
  | zero => exact ⟨x, hx, .refl x⟩
  | succ k ih =>
    obtain ⟨p, hp, hpx⟩ := hC.parentL (m + k + 1) (by omega) hib x hx
    rw [show m + k + 1 - 1 = m + k by omega] at hp
    obtain ⟨u, hu, wk⟩ := ih (by omega) hp
    have hsub : (Icc m (m + k)).biUnion L ⊆ (Icc m (m + k + 1)).biUnion L :=
      biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right (by omega))
    have hx_mem : x ∈ (Icc m (m + k + 1)).biUnion L :=
      mem_biUnion.mpr ⟨m + k + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩
    exact ⟨u, hu, (wk.mono hsub).snoc hx_mem hpx⟩

open Classical in
private theorem tke_layer_Icc_card_eq_sub_drops {D : CH.Digraph} {V : Finset ℕ}
    {q Δ b₁ shift a b : ℕ} {L : ℕ → Finset ℕ}
    (hr1 : 1 ≤ q + Δ) (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hbb : b ≤ b₁ + 1) :
    let c_drop := ((Icc (a - 1) (b - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card
    ((Icc a b).biUnion L).card = (b - a + 1) * (q + Δ) - c_drop ∧ c_drop ≤ b - a + 1 := by
  classical
  intro c_drop
  have hdj : Set.PairwiseDisjoint (Icc a b : Set ℕ) L := fun i hi j hj hne =>
    hC.disj i j (by have := (mem_Icc.mp hi).1; omega) (by have := (mem_Icc.mp hi).2; omega)
      (by have := (mem_Icc.mp hj).1; omega) (by have := (mem_Icc.mp hj).2; omega) hne
  rw [card_biUnion hdj]
  have hpt : ∀ i ∈ Icc a b, (L i).card +
      (if HasMinFanDelta D V q Δ (L (i - 1)) (L i) then 1 else 0) = q + Δ := by
    intro i hi
    obtain ⟨hia, hib⟩ := mem_Icc.mp hi
    have hd := hC.hDrop (i - 1) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at hd
    by_cases hf : HasMinFanDelta D V q Δ (L (i - 1)) (L i)
    · rw [ite_eq_left hf, hd.1 hf]; omega
    · rw [ite_eq_right hf, hd.2 hf]; omega
  have hsum := sum_congr rfl hpt
  rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul] at hsum
  have hbij : ∑ i ∈ Icc a b, (if HasMinFanDelta D V q Δ (L (i - 1)) (L i) then 1 else 0) = c_drop := by
    have h1 : ∑ i ∈ Icc a b, (if HasMinFanDelta D V q Δ (L (i - 1)) (L i) then 1 else 0) =
        ∑ j ∈ Icc (a - 1) (b - 1), (if HasMinFanDelta D V q Δ (L j) (L (j + 1)) then 1 else 0) :=
      sum_bij (fun i _ => i - 1)
        (fun i hi => mem_Icc.mpr (by have := mem_Icc.mp hi; omega))
        (fun i1 h1 i2 h2 h => by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)
        (fun j hj => ⟨j + 1, mem_Icc.mpr (by have := mem_Icc.mp hj; omega), by omega⟩)
        (fun i hi => by have := (mem_Icc.mp hi).1; rw [show i - 1 + 1 = i by omega])
    rw [h1, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hc_le : c_drop ≤ b - a + 1 := by
    dsimp only [c_drop]
    calc _ ≤ (Icc (a - 1) (b - 1)).card := card_le_card (filter_subset _ _)
      _ = b - a + 1 := by rw [Nat.card_Icc]; omega
  rw [hbij] at hsum
  have hIcc_eq : b + 1 - a = b - a + 1 := by omega
  rw [hIcc_eq] at hsum
  exact ⟨by omega, hc_le⟩

open Classical in
private theorem tke_layer_biUnion_fan_card_ge {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ}
    {L : ℕ → Finset ℕ} {s : ℕ}
    (hdisj : ∀ i j, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ s → i ≠ j → Disjoint (L i) (L j))
    (a b : ℕ) (ha1 : 1 ≤ a) (hba : b ≤ s) :
    let F := (Icc a b).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))
    (q + 1) * F.card ≤ ((Icc a b).biUnion L ∩ parabolicFanN D V q Δ).card := by
  classical
  intro F
  have hsub : F.biUnion (fun i => L i ∩ parabolicFanN D V q Δ) ⊆
      (Icc a b).biUnion L ∩ parabolicFanN D V q Δ := by
    intro x hx
    obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, (mem_inter.mp hxi).1⟩,
      (mem_inter.mp hxi).2⟩
  have hdj : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ parabolicFanN D V q Δ) :=
    fun i hi j hj hne =>
      (hdisj i j (by have := (mem_Icc.mp (mem_filter.mp hi).1).1; omega)
        (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
        (by have := (mem_Icc.mp (mem_filter.mp hj).1).1; omega)
        (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
        inter_subset_left inter_subset_left
  calc (q + 1) * F.card
      = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ i ∈ F, (L i ∩ parabolicFanN D V q Δ).card := sum_le_sum fun i hi => by
        obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
        have hN'sub : N' ⊆ L i ∩ parabolicFanN D V q Δ := fun w hw =>
          mem_inter.mpr ⟨hN'L hw, mem_parabolicFanN hN'fan hw⟩
        exact hN'fan.2.2.2.1.trans (card_le_card hN'sub)
    _ = (F.biUnion (fun i => L i ∩ parabolicFanN D V q Δ)).card := (card_biUnion hdj).symm
    _ ≤ ((Icc a b).biUnion L ∩ parabolicFanN D V q Δ).card := card_le_card hsub

private theorem tke_layerBackInv_ystar_reaches_T0 {D : CH.Digraph} {q Δ i y x : ℕ}
    {L : ℕ → Finset ℕ}
    (hΔq : 2 * Δ + 2 < q)
    (hbi : ∃ (len : ℕ) (p : ℕ → ℕ) (dirty : Finset ℕ),
      q ≤ len ∧ len ≤ q + Δ ∧ p len = y ∧
      (∀ a < len, p a ∈ L (i - 1)) ∧
      (∀ a b, a ≤ len → b ≤ len → p a = p b → a = b) ∧
      (∀ a < len, D (p a) (p (a + 1)) = true) ∧
      D y (p 0) = true ∧
      dirty.card ≤ 2 * Δ ∧
      (∀ a < len - 1, a ∉ dirty → ∀ z ∈ L i, z ≠ y → D (p a) z = true))
    (hxL : x ∈ L i) (hxne : x ≠ y) :
    ∃ m ≤ 2 * Δ + 2, Walk D (L (i - 1) ∪ L i) y x m := by
  obtain ⟨len, p, dirty, hqL, _, _, hpL, _, hparc, hyp0, hdcard, hclean⟩ := hbi
  obtain ⟨d, _, hd_le, hd_not⟩ := exists_clean_within (L := len) (a := 0) (K := 2 * Δ)
    hdcard (by omega)
  have hmemU : ∀ j, 1 ≤ j → j ≤ d → p j ∈ L (i - 1) ∪ L i := fun j _ hjd =>
    mem_union_left _ (hpL j (by omega))
  have w0d : Walk D (L (i - 1) ∪ L i) (p 0) (p d) d := by
    simpa using walk_of_path_fun hmemU (fun j hj => hparc j (by omega)) 0 d (Nat.zero_le d) le_rfl
  have hpdx : D (p d) x = true := hclean d (by omega) hd_not x hxL hxne
  have wtot : Walk D (L (i - 1) ∪ L i) y x (d + 2) :=
    (Walk.step (mem_union_left _ (hpL 0 (by omega))) hyp0 w0d).snoc (mem_union_right _ hxL) hpdx
  exact ⟨d + 2, by omega, wtot⟩

private theorem tke_shift_drop_le_mul {r shift c s : ℕ}
    (hsh : shift + 2 ≤ r) (hcs : c ≤ s + 1) (hr : 3 ≤ r) (hs : 1 ≤ s) :
    shift + c ≤ r * s := by
  have h1 : (shift : ℤ) + 2 ≤ (r : ℤ) := by exact_mod_cast hsh
  have h2 : (c : ℤ) ≤ (s : ℤ) + 1 := by exact_mod_cast hcs
  have h3 : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have h4 : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hz : (shift : ℤ) + (c : ℤ) ≤ (r : ℤ) * (s : ℤ) := by nlinarith only [h1, h2, h3, h4]
  exact_mod_cast hz

private theorem tke_top_elements_card {S : Finset ℕ} {m_kill : ℕ}
    (hm1 : 1 ≤ m_kill) (hS : m_kill ≤ S.card) :
    m_kill - 1 ≤ (S.filter (fun t => (S.filter (fun s => t ≤ s)).card < m_kill)).card := by
  classical
  set TopD := S.filter (fun t => (S.filter (fun s => t < s)).card < m_kill)
  have hTopD_card : TopD.card = m_kill := by
    set m := S.card
    let e : Fin m ↪o ℕ := S.orderEmbOfFin rfl
    have he_mem : ∀ k : Fin m, e k ∈ S := fun k => orderEmbOfFin_mem S rfl k
    have hgt_eq : ∀ k : Fin m, (S.filter (fun s => e k < s)).card = m - 1 - k.1 := by
      intro k
      have hbij : (S.filter (fun s => e k < s)).card = (Ico (k.1 + 1) m).card := by
        refine card_bij (fun s hs => (Classical.choose (show ∃ j : Fin m, e j = s by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hs).1)).1) ?_ ?_ ?_
        · intro s hs
          set j := Classical.choose (show ∃ j : Fin m, e j = s by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hs).1)
          have hj : e j = s := Classical.choose_spec (show ∃ j : Fin m, e j = s by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp hs).1)
          have hlt : e k < e j := hj ▸ (mem_filter.mp hs).2
          have hkj : k < j := e.strictMono.lt_iff_lt.mp hlt
          exact mem_Ico.mpr ⟨hkj, j.2⟩
        · intro s1 h1 s2 h2 heq
          have hs1 := Classical.choose_spec (show ∃ j : Fin m, e j = s1 by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp h1).1)
          have hs2 := Classical.choose_spec (show ∃ j : Fin m, e j = s2 by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact (mem_filter.mp h2).1)
          rw [← hs1, ← hs2]; congr 1; exact Fin.ext heq
        · intro idx hidx
          obtain ⟨hlo, hhi⟩ := mem_Ico.mp hidx
          have hs_in : e ⟨idx, hhi⟩ ∈ S.filter (fun s => e k < s) :=
            mem_filter.mpr ⟨he_mem ⟨idx, hhi⟩, e.strictMono (Fin.mk_lt_mk.mpr hlo)⟩
          refine ⟨e ⟨idx, hhi⟩, hs_in, ?_⟩
          have hsp := Classical.choose_spec (show ∃ j : Fin m, e j = e ⟨idx, hhi⟩ by
            rw [← Set.mem_range, range_orderEmbOfFin]; exact he_mem ⟨idx, hhi⟩)
          exact congrArg Fin.val (e.injective hsp)
      rw [hbij, Nat.card_Ico]; omega
    have hTopD_eq : TopD = (Ico (m - m_kill) m).image (fun idx => if h : idx < m then e ⟨idx, h⟩ else 0) := by
      ext s; simp only [TopD, mem_filter, mem_image, mem_Ico]
      constructor
      · rintro ⟨hsD, hlt⟩
        have : s ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hsD
        obtain ⟨k, rfl⟩ := this
        rw [hgt_eq k] at hlt
        exact ⟨k.1, ⟨by omega, k.2⟩, by rw [dite_eq_left k.2]⟩
      · rintro ⟨idx, ⟨hlo, hhi⟩, rfl⟩
        rw [dite_eq_left hhi]
        refine ⟨he_mem ⟨idx, hhi⟩, ?_⟩
        rw [hgt_eq ⟨idx, hhi⟩]; dsimp only; omega
    rw [hTopD_eq, card_image_of_injOn, Nat.card_Ico]; omega
    intro i1 h1 i2 h2 heq
    have hi1 : i1 < m := (mem_Ico.mp h1).2
    have hi2 : i2 < m := (mem_Ico.mp h2).2
    dsimp only at heq
    rw [dite_eq_left hi1, dite_eq_left hi2] at heq
    exact congrArg Fin.val (e.injective heq)
  have hne_top : TopD.Nonempty := card_pos.mp (by omega)
  set t_min := TopD.min' hne_top
  have hsub : TopD.erase t_min ⊆ S.filter (fun t => (S.filter (fun s => t ≤ s)).card < m_kill) := fun t ht => by
    obtain ⟨hne, htTop⟩ := mem_erase.mp ht
    obtain ⟨htD, _⟩ := mem_filter.mp htTop
    have hgt_min : t_min < t := lt_of_le_of_ne (min'_le TopD t htTop) (Ne.symm hne)
    have hsub_s : insert t (S.filter (fun s => t < s)) ⊆ S.filter (fun s => t_min < s) := by
      intro s hs
      rcases mem_insert.mp hs with rfl | hs'
      · exact mem_filter.mpr ⟨htD, hgt_min⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hs').1, lt_trans hgt_min (mem_filter.mp hs').2⟩
    have hc := card_le_card hsub_s
    rw [card_insert_of_notMem (fun h => lt_irrefl t (mem_filter.mp h).2)] at hc
    have hmin_lt : (S.filter (fun s => t_min < s)).card < m_kill :=
      (mem_filter.mp (min'_mem TopD hne_top)).2
    have heq_le : S.filter (fun s => t ≤ s) = insert t (S.filter (fun s => t < s)) := by
      ext s; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hsD, hle⟩; by_cases he : s = t; exact Or.inl he; exact Or.inr ⟨hsD, by omega⟩
      · rintro (rfl | ⟨hsD, hlt'⟩); exact ⟨htD, le_rfl⟩; exact ⟨hsD, by omega⟩
    refine mem_filter.mpr ⟨htD, ?_⟩
    rw [heq_le, card_insert_of_notMem (fun h => lt_irrefl t (mem_filter.mp h).2)]
    omega
  have hc := card_le_card hsub
  rw [card_erase_of_mem (min'_mem TopD hne_top), hTopD_card] at hc
  exact hc

/-- Internal ball growth inside any sink-free `q`-free subset `K ⊆ V`:
`s ≤ (puncture D K w s).card` for all `1 ≤ s ≤ q`. -/
private theorem tke_sinkFree_internal_puncture_ge {D : CH.Digraph} {V K : Finset ℕ} {q w : ℕ}
    (_hq2 : 2 ≤ q) (free : QFree D V q) (hKV : K ⊆ V)
    (hmin1 : ∀ z ∈ K, 1 ≤ (outN D K z).card) (hw : w ∈ K) :
    ∀ s, 1 ≤ s → s ≤ q → s ≤ (puncture D K w s).card := by
  classical
  have hfreeK : QFree D K q := free.mono_set hKV
  intro s hs1
  induction s, hs1 using Nat.le_induction with
  | base =>
    intro _
    rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hfreeK (by omega) hw]
    exact hmin1 w hw
  | succ s hs1 ih =>
    intro hcap
    have hprev := ih (by omega)
    by_cases hbig : s + 1 ≤ (puncture D K w s).card
    · exact hbig.trans (card_le_card (puncture_mono (by omega)))
    · have hBcard : (ball D K w s).card ≤ q := by
        rw [ball_card_puncture hw s]; omega
      obtain ⟨u, huB, hsink⟩ := exists_sink (hfreeK.mono_set ball_subset)
        ⟨w, self_mem_ball hw⟩ hBcard
      have huK : u ∈ K := ball_subset huB
      obtain ⟨y, hy⟩ := card_pos.mp (hmin1 u huK)
      obtain ⟨hyK, huy⟩ := mem_outN.mp hy
      have hyNotB : y ∉ ball D K w s := fun hm => hsink y hm huy
      have hyNext : y ∈ ball D K w (s + 1) := by
        obtain ⟨_, l, hl, wk⟩ := mem_ball.mp huB
        exact mem_ball.mpr ⟨hyK, l + 1, by omega, wk.snoc hyK huy⟩
      have hyNotW : y ≠ w := fun he => by subst he; exact hyNotB (self_mem_ball hw)
      rw [ball_eq_insert_puncture hw (s + 1), mem_insert] at hyNext
      have hyNotPs : y ∉ puncture D K w s := fun hm =>
        hyNotB (by rw [ball_eq_insert_puncture hw s]; exact mem_insert_of_mem hm)
      have hsub : insert y (puncture D K w s) ⊆ puncture D K w (s + 1) :=
        insert_subset (hyNext.resolve_left hyNotW) (puncture_mono (by omega))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hyNotPs] at hc
      omega

/-- **Zero Deep-Dip Lemma (`|L (t + 1)| ≥ r - 1`):** Any closed sink SCC `K ⊆ N` with `|N| ≤ 2 * q`
facing `T` forces `q + Δ - 1 ≤ T.card` by `above_diagonal_all (r = 2)`. -/
private theorem tke_no_deep_dip_of_SCC {D : CH.Digraph} {V N T : Finset ℕ} {q Δ : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hNV : N ⊆ V) (hN2q : N.card ≤ 2 * q)
    (hSCC : TentHasClosedSinkSCC D V N T) : q + Δ - 1 ≤ T.card := by
  by_contra hlt
  obtain ⟨K, hKN, hKne, hKcl⟩ := hSCC
  have hKV : K ⊆ V := hKN.trans hNV
  have hmin2 : ∀ z ∈ K, 2 ≤ (outN D K z).card := by
    intro z hz
    have hsplit : outN D V z ⊆ outN D K z ∪ T := fun y hy => by
      rcases mem_union.mp (hKcl z hz hy) with hyK | hyT
      · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ hyT
    have hc := (reg z (hKV hz)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  have hgt := above_diagonal_all (q := q) (r := 2) hq2 D K hKne hmin2 (free.mono_set hKV)
  have hKle : K.card ≤ N.card := card_le_card hKN
  omega

/-- Minimal closed sink SCC extraction: under `TentHasClosedSinkSCC D V N T` with `T.card = q + Δ - 1`,
extracts a strongly connected closed `K ⊆ N` with `q + 1 ≤ K.card`. If `¬ HasMinFanDelta D V q Δ N T`,
then `q + Δ + 1 ≤ K.card`. -/
private theorem tke_extract_minimal_SCC {D : CH.Digraph} {V N T : Finset ℕ} {q Δ : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hNV : N ⊆ V) (hTV : T ⊆ V) (hNT : Disjoint N T) (hTcard : T.card = q + Δ - 1)
    (hSCC : TentHasClosedSinkSCC D V N T) :
    ∃ K ⊆ N, K.Nonempty ∧ q + 1 ≤ K.card ∧
      (∀ x ∈ K, ∀ y ∈ K, ∃ m, Walk D K x y m) ∧
      (∀ z ∈ K, outN D V z ⊆ K ∪ T) ∧
      (¬ HasMinFanDelta D V q Δ N T → q + Δ + 1 ≤ K.card) := by
  classical
  obtain ⟨K0, hK0N, hK0ne, hK0cl⟩ := hSCC
  let fam := N.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, outN D V z ⊆ A ∪ T)
  have hK0fam : K0 ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr hK0N, hK0ne, hK0cl⟩
  obtain ⟨K, hKfam, hKmin⟩ := exists_min_image fam Finset.card ⟨K0, hK0fam⟩
  obtain ⟨hKpow, hKne, hKcl⟩ := mem_filter.mp hKfam
  have hKN : K ⊆ N := mem_powerset.mp hKpow
  have hKV : K ⊆ V := hKN.trans hNV
  have hmin1 : ∀ z ∈ K, 1 ≤ (outN D K z).card := by
    intro z hz
    have hsplit : outN D V z ⊆ outN D K z ∪ T := fun y hy => by
      rcases mem_union.mp (hKcl z hz hy) with hyK | hyT
      · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ hyT
    have hc := (reg z (hKV hz)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  have hKge : q + 1 ≤ K.card := by
    by_contra hle
    obtain ⟨w, hwK, hwsink⟩ := exists_sink (free.mono_set hKV) hKne (by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (hmin1 w hwK)
    exact hwsink y (mem_outN.mp hy).1 (mem_outN.mp hy).2
  have hKsc : ∀ x ∈ K, ∀ y ∈ K, ∃ m, Walk D K x y m := by
    intro x hx
    let R := K.filter (fun y => ∃ m, Walk D K x y m)
    have hRsub : R ⊆ K := filter_subset _ _
    have hRne : R.Nonempty := ⟨x, mem_filter.mpr ⟨hx, 0, .refl x⟩⟩
    have hRcl : ∀ z ∈ R, outN D V z ⊆ R ∪ T := by
      intro z hz y hy
      obtain ⟨hzK, m, wk⟩ := mem_filter.mp hz
      rcases mem_union.mp (hKcl z hzK hy) with hyK | hyT
      · exact mem_union_left _ (mem_filter.mpr ⟨hyK, m + 1, wk.snoc hyK (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ hyT
    have hRfam : R ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr (hRsub.trans hKN), hRne, hRcl⟩
    have hReq : R = K := eq_of_subset_of_card_le hRsub (hKmin R hRfam)
    intro y hy; rw [← hReq] at hy; exact (mem_filter.mp hy).2
  refine ⟨K, hKN, hKne, hKge, hKsc, hKcl, fun hnoFan => ?_⟩
  by_contra hle
  exact hnoFan ⟨K, hKN, hKV, hTV, hNT.mono_left hKN, hKge, by omega, hTcard, hKsc, hKcl⟩

/-- **Generalized Closed Sink SCC Structural Package (`|K| ≤ q + 3 * Δ`):**
Applies uniformly to BOTH `TypeD` closed sink SCCs AND `TypeSF'` superfans (`IsSuperFanPlus`)!
Gives:
1. `V₁(K) := K.filter (fun w => (outN D K w).card = 1)` has `2 * q + 1 - K.card ≤ V₁(K).card`
   (and `(K \ V₁(K)).card ≤ 6 * Δ - 1`),
2. Every `v₁ ∈ V₁(K)` is complete to `T`,
3. Every `x ∈ K` reaches `V₁(K)` inside `K` in `≤ 6 * Δ - 1` steps,
4. `Disjoint K (setBall2 D V T (s - 1))` for all `1 ≤ s ≤ q / 2 + 1` (under `12 * Δ ≤ q`). -/
private theorem tke_closedSinkSCC_struct {D : CH.Digraph} {V K T : Finset ℕ} {q Δ : ℕ}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (h12Δ : 12 * Δ ≤ q)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hKV : K ⊆ V) (hTV : T ⊆ V) (hKT : Disjoint K T)
    (hKge : q + 1 ≤ K.card) (hKle : K.card ≤ q + 3 * Δ) (hTcard : T.card = q + Δ - 1)
    (hKsc : ∀ x ∈ K, ∀ y ∈ K, ∃ m, Walk D K x y m)
    (hKcl : ∀ z ∈ K, outN D V z ⊆ K ∪ T) :
    let V1 := K.filter (fun w => (outN D K w).card = 1)
    (∀ z ∈ K, 1 ≤ (outN D K z).card) ∧
    (2 * q + 1 - K.card ≤ V1.card) ∧
    (∀ v₁ ∈ V1, T ⊆ outN D V v₁) ∧
    (∀ s, 1 ≤ s → s ≤ q / 2 + 1 → Disjoint K (setBall2 D V T (s - 1))) := by
  classical
  intro V1
  have hmin1 : ∀ z ∈ K, 1 ≤ (outN D K z).card := by
    intro z hz
    have hsplit : outN D V z ⊆ outN D K z ∪ T := fun y hy => by
      rcases mem_union.mp (hKcl z hz hy) with hyK | hyT
      · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ hyT
    have hc := (reg z (hKV hz)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  have hKne : K.Nonempty := card_pos.mp (by omega)
  have hV1_ge : 2 * q + 1 - K.card ≤ V1.card := by
    have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
      (free.mono_set hKV) hmin1 hKne
    have hsum_eq : ∑ x ∈ K, (2 - (outN D K x).card) = V1.card := by
      have hpt : ∀ x ∈ K, 2 - (outN D K x).card = if (outN D K x).card = 1 then 1 else 0 := by
        intro x hx; have := hmin1 x hx; split_ifs <;> omega
      rw [sum_congr rfl hpt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum_eq] at hdef
    omega
  have hV1_ne : V1.Nonempty := card_pos.mp (by omega)
  have hcomp : ∀ v₁ ∈ V1, T ⊆ outN D V v₁ := by
    intro v₁ hv₁
    obtain ⟨hv₁K, hdeg1⟩ := mem_filter.mp hv₁
    have hsub : outN D V v₁ ⊆ outN D K v₁ ∪ T := fun y hy => by
      rcases mem_union.mp (hKcl v₁ hv₁K hy) with hyK | hyT
      · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
      · exact mem_union_right _ hyT
    have hdj : Disjoint (outN D K v₁) T := hKT.mono_left outN_subset
    have hcard_eq : (outN D V v₁).card = (outN D K v₁ ∪ T).card := by
      rw [card_union_of_disjoint hdj, reg v₁ (hKV hv₁K), hdeg1, hTcard]; omega
    have heq : outN D V v₁ = outN D K v₁ ∪ T := eq_of_subset_of_card_le hsub hcard_eq.ge
    rw [heq]; exact subset_union_right
  have hdist : ∀ x ∈ K, ∃ v₁ ∈ V1, ∃ d ≤ 6 * Δ - 1, Walk D K x v₁ d := by
    intro x hx
    have hex : ∃ d, ∃ v₁ ∈ V1, Walk D K x v₁ d := by
      obtain ⟨v₁, hv₁⟩ := hV1_ne
      obtain ⟨d, wk⟩ := hKsc x hx v₁ (mem_filter.mp hv₁).1
      exact ⟨d, v₁, hv₁, wk⟩
    let d0 := Nat.find hex
    obtain ⟨v₁, hv₁, wk0⟩ := Nat.find_spec hex
    have hd0_le : d0 ≤ (K \ V1).card := by
      obtain ⟨f, hf0, hfm, hfstep⟩ := wk0.toFun
      have hfNotV1 : ∀ j < d0, f j ∈ K \ V1 := by
        intro j hj
        have hfK : f j ∈ K := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · rw [hf0]; exact hx
          · have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this
        refine mem_sdiff.mpr ⟨hfK, fun hfV1 => ?_⟩
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [hf0] at hfV1; exact Nat.find_min hex hj ⟨x, hfV1, .refl x⟩
        · have wpref : Walk D K x (f j) j := by
            rw [← hf0]
            simpa using walk_of_path_fun (fun a _ ha => by
              have := (hfstep (a - 1) (by omega)).1; rwa [show a - 1 + 1 = a by omega] at this)
              (fun a ha => (hfstep a (by omega)).2) 0 j (Nat.zero_le j) le_rfl
          exact Nat.find_min hex hj ⟨f j, hfV1, wpref⟩
      have hfinj : Set.InjOn f (range d0 : Set ℕ) := by
        have hlt_c : ∀ a < d0, ∀ b < d0, a < b → f a = f b → False := by
          intro a ha b hb hlt heq
          have w1 : Walk D K x (f a) a := by
            rw [← hf0]
            simpa using walk_of_path_fun (fun j _ hj => by
              have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
              (fun j hj => (hfstep j (by omega)).2) 0 a (Nat.zero_le a) le_rfl
          have w2 : Walk D K (f b) v₁ (d0 - b) := by
            rw [← hfm]
            exact walk_of_path_fun (fun j _ hj => by
              have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
              (fun j hj => (hfstep j (by omega)).2) b d0 (by omega) le_rfl
          rw [← heq] at w2
          exact Nat.find_min hex (by omega : a + (d0 - b) < d0) ⟨v₁, hv₁, w1.append w2⟩
        intro a ha b hb heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hlt_c a (mem_range.mp ha) b (mem_range.mp hb) hlt heq
        · exact hlt_c b (mem_range.mp hb) a (mem_range.mp ha) hgt heq.symm
      have hsub : (range d0).image f ⊆ K \ V1 := fun z hz => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hz; exact hfNotV1 j (mem_range.mp hj)
      have hc := card_le_card hsub
      rw [card_image_of_injOn hfinj, card_range] at hc
      exact hc
    have hKV1_card : (K \ V1).card ≤ 6 * Δ - 1 := by
      have h := card_sdiff_add_card_eq_card (filter_subset (fun w => (outN D K w).card = 1) K)
      dsimp only [V1] at hV1_ge ⊢
      omega
    exact ⟨v₁, hv₁, d0, hd0_le.trans hKV1_card, wk0⟩
  have hdisj : ∀ s, 1 ≤ s → s ≤ q / 2 + 1 → Disjoint K (setBall2 D V T (s - 1)) := by
    intro s hs1 hsq
    refine disjoint_left.mpr fun x hxK hxB => ?_
    obtain ⟨t, htT, l, hl, wk_tx⟩ := setBall2_walk hTV (s - 1) x hxB
    obtain ⟨v₁, hv₁, d, hd_le, wk_xv1⟩ := hdist x hxK
    have hv₁t : D v₁ t = true := (mem_outN.mp (hcomp v₁ hv₁ htT)).2
    have wcyc : Walk D V t t (l + d + 1) :=
      (wk_tx.append (wk_xv1.mono hKV)).snoc (hTV htT) hv₁t
    exact free t (l + d + 1) (by omega) (by omega) wcyc
  exact ⟨hmin1, hV1_ge, hcomp, hdisj⟩

/-! ### 2. Log-Free Even `(2/3, 1/3)` Redistribution `tentEvenG` & All 3 Donor Bounds -/

/-- Scaled tent denominator `SZ(v) = 2 ∑_{P_a(v)} ψ + ∑_{P_{a+1}(v)} ψ` (`q = 2a + 2`). -/
noncomputable def tentEvenSZ (D : CH.Digraph) (V : Finset ℕ) (q Δ a v : ℕ) : ℝ :=
  let rR : ℝ := ((q + Δ : ℕ) : ℝ)
  let F := parabolicFanN D V q Δ
  2 * ∑ u ∈ puncture D V v a, tentTilt rR F u +
    ∑ u ∈ puncture D V v (a + 1), tentTilt rR F u

/-- Scaled tent margin `SM(v) = SZ(v) - ψ(v) * (3 * (q * r - 1) - 2 * |P_{a+2}(v)| - |P_{a+1}(v)|)`. -/
noncomputable def tentEvenSM (D : CH.Digraph) (V : Finset ℕ) (q Δ a v : ℕ) : ℝ :=
  let r := q + Δ
  let rR : ℝ := (r : ℝ)
  let F := parabolicFanN D V q Δ
  tentEvenSZ D V q Δ a v -
    tentTilt rR F v * (3 * (((q * r : ℕ) : ℝ) - 1) -
      2 * ((puncture D V v (a + 2)).card : ℝ) - ((puncture D V v (a + 1)).card : ℝ))

/-- Log-free bounded non-negative redistribution `g(z)` supported on `V \ F_full`,
capped at `ε = 2 / (r - 1)` with a `+6` scaled buffer on `SM(z)`. -/
noncomputable def tentEvenG (D : CH.Digraph) (V : Finset ℕ) (q Δ a z : ℕ) : ℝ := by
  classical
  exact if z ∈ parabolicFanN D V q Δ then 0
    else min (2 / (((q + Δ : ℕ) : ℝ) - 1))
      (max 0 ((tentEvenSM D V q Δ a z - 6) / tentEvenSZ D V q Δ a z))

private theorem tentEvenSZ_pos {D : CH.Digraph} {V : Finset ℕ} {q Δ a v : ℕ}
    (hr2 : 2 ≤ q + Δ) (hne : (puncture D V v (a + 1)).Nonempty) :
    0 < tentEvenSZ D V q Δ a v := by
  have hrR : (1 : ℝ) < ((q + Δ : ℕ) : ℝ) := by exact_mod_cast (show 1 < q + Δ by omega)
  unfold tentEvenSZ
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg zero_le_two (sum_nonneg fun u _ => (tentTilt_pos hrR u).le))
    (sum_pos (fun u _ => tentTilt_pos hrR u) hne)

private theorem tentEvenG_nonneg {D : CH.Digraph} {V : Finset ℕ} {q Δ a z : ℕ}
    (hr2 : 2 ≤ q + Δ) : 0 ≤ tentEvenG D V q Δ a z := by
  classical
  have hr1 : (0 : ℝ) < ((q + Δ : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((q + Δ : ℕ) : ℝ) := by exact_mod_cast (show 1 < q + Δ by omega)
    linarith only [this]
  unfold tentEvenG
  split_ifs
  · exact le_rfl
  · exact le_min (by positivity) (le_max_left 0 _)

private theorem tentEvenG_le_eps {D : CH.Digraph} {V : Finset ℕ} {q Δ a z : ℕ}
    (hr2 : 2 ≤ q + Δ) : tentEvenG D V q Δ a z ≤ 2 / (((q + Δ : ℕ) : ℝ) - 1) := by
  classical
  have hr1 : (0 : ℝ) < ((q + Δ : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((q + Δ : ℕ) : ℝ) := by exact_mod_cast (show 1 < q + Δ by omega)
    linarith only [this]
  unfold tentEvenG
  split_ifs
  · positivity
  · exact min_le_left _ _

private theorem tentEvenG_eq_zero_of_le {D : CH.Digraph} {V : Finset ℕ} {q Δ a z : ℕ}
    (hr2 : 2 ≤ q + Δ) (hZ : 0 < tentEvenSZ D V q Δ a z)
    (hle : z ∈ parabolicFanN D V q Δ ∨ tentEvenSM D V q Δ a z ≤ 6) :
    tentEvenG D V q Δ a z = 0 := by
  classical
  have hr1 : (0 : ℝ) < ((q + Δ : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < ((q + Δ : ℕ) : ℝ) := by exact_mod_cast (show 1 < q + Δ by omega)
    linarith only [this]
  unfold tentEvenG
  rcases hle with hzF | hSM
  · rw [ite_eq_left hzF]
  · by_cases hzF : z ∈ parabolicFanN D V q Δ
    · rw [ite_eq_left hzF]
    · rw [ite_eq_right hzF]
      have hdiv : (tentEvenSM D V q Δ a z - 6) / tentEvenSZ D V q Δ a z ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith only [hSM]) hZ.le
      rw [max_eq_left hdiv, min_eq_right (by positivity)]

private theorem tentEven_donor_auto {D : CH.Digraph} {V : Finset ℕ} {q Δ a v : ℕ}
    (_hr2 : 2 ≤ q + Δ) (hvNotF : v ∉ parabolicFanN D V q Δ)
    (hZ : 0 < tentEvenSZ D V q Δ a v) (hSM : 6 < tentEvenSM D V q Δ a v) :
    tentEvenSZ D V q Δ a v * tentEvenG D V q Δ a v < tentEvenSM D V q Δ a v := by
  classical
  have hg_le : tentEvenG D V q Δ a v ≤ (tentEvenSM D V q Δ a v - 6) / tentEvenSZ D V q Δ a v := by
    unfold tentEvenG
    rw [ite_eq_right hvNotF]
    have hpos : 0 ≤ (tentEvenSM D V q Δ a v - 6) / tentEvenSZ D V q Δ a v :=
      div_nonneg (by linarith only [hSM]) hZ.le
    exact (min_le_right _ _).trans (by rw [max_eq_right hpos])
  have hmul := mul_le_mul_of_nonneg_left hg_le hZ.le
  rw [mul_div_cancel₀ _ hZ.ne'] at hmul
  linarith only [hmul]

/-- **Log-Free Monotone-Ratio Donor Gap Lemma:**
For `q = 2 * (a + 1)` (`b = a + 1`), `r = q + Δ`, `z ∉ F_full`, ANY 3-piece lower bounds
`P0, P1, P2, F0, F1` with `0 < SZ0 ≤ 3 * b * (r + 1)` and `6 * b - G ≤ SZ0 - B0` yield
`2 / (r - 1) - tentEvenG z ≤ (G + 6) / (3 * b * (r - 1))` with ZERO logarithms and ZERO Padé! -/
private theorem tentEvenG_gap_of_3piece_lb {D : CH.Digraph} {V : Finset ℕ} {q Δ a z : ℕ}
    {P0 P1 P2 F0 F1 G : ℝ}
    (hq : q = 2 * a + 2) (hΔ3 : 3 ≤ Δ) (ha1 : 1 ≤ a)
    (hzNotF : z ∉ parabolicFanN D V q Δ)
    (hP0 : P0 ≤ ((puncture D V z a).card : ℝ))
    (hP1 : P1 ≤ ((puncture D V z (a + 1)).card : ℝ))
    (hP2 : P2 ≤ ((puncture D V z (a + 2)).card : ℝ))
    (hF0 : F0 ≤ ((puncture D V z a ∩ parabolicFanN D V q Δ).card : ℝ))
    (hF1 : F1 ≤ ((puncture D V z (a + 1) ∩ parabolicFanN D V q Δ).card : ℝ))
    (hG0 : 0 ≤ G)
    (hSZ0_pos : 0 < 2 * (P0 + 2 / (((q + Δ : ℕ) : ℝ) - 1) * F0) +
      (P1 + 2 / (((q + Δ : ℕ) : ℝ) - 1) * F1))
    (hSZ0_ub : 2 * (P0 + 2 / (((q + Δ : ℕ) : ℝ) - 1) * F0) +
      (P1 + 2 / (((q + Δ : ℕ) : ℝ) - 1) * F1) ≤
      3 * (((a + 1 : ℕ) : ℝ)) * (((q + Δ : ℕ) : ℝ) + 1))
    (hmargin : 6 * (((a + 1 : ℕ) : ℝ)) - G ≤
      (2 * (P0 + 2 / (((q + Δ : ℕ) : ℝ) - 1) * F0) +
        (P1 + 2 / (((q + Δ : ℕ) : ℝ) - 1) * F1)) -
      (6 * (((a + 1 : ℕ) : ℝ)) * ((q + Δ : ℕ) : ℝ) + 3 - 2 * P2 - P1)) :
    2 / (((q + Δ : ℕ) : ℝ) - 1) - tentEvenG D V q Δ a z ≤
      (G + 6) / (3 * (((a + 1 : ℕ) : ℝ)) * (((q + Δ : ℕ) : ℝ) - 1)) := by
  classical
  set r := q + Δ
  set rR : ℝ := (r : ℝ)
  set bR : ℝ := ((a + 1 : ℕ) : ℝ)
  set eps : ℝ := 2 / (rR - 1)
  set SZ0 : ℝ := 2 * (P0 + eps * F0) + (P1 + eps * F1)
  set B0 : ℝ := 6 * bR * rR + 3 - 2 * P2 - P1
  set SZ : ℝ := tentEvenSZ D V q Δ a z
  set B : ℝ := 3 * (((q * r : ℕ) : ℝ) - 1) + 6 -
    2 * ((puncture D V z (a + 2)).card : ℝ) - ((puncture D V z (a + 1)).card : ℝ)
  have hbR_pos : 0 < bR := by dsimp only [bR]; positivity
  have hrR_ge : 7 ≤ rR := by
    dsimp only [rR, r]; exact_mod_cast (show 7 ≤ q + Δ by omega)
  have hr1_pos : 0 < rR - 1 := by linarith only [hrR_ge]
  have hrp1_pos : 0 < rR + 1 := by linarith only [hrR_ge]
  have heps_pos : 0 < eps := div_pos (by norm_num) hr1_pos
  have heps_le1 : eps ≤ 1 := by
    dsimp only [eps]; rw [div_le_one hr1_pos]; linarith only [hrR_ge]
  have h2b_le_r : 2 * bR ≤ rR := by
    dsimp only [bR, rR, r]; exact_mod_cast (show 2 * (a + 1) ≤ q + Δ by omega)
  have hqr_eq : 3 * (((q * r : ℕ) : ℝ) - 1) + 6 = 6 * bR * rR + 3 := by
    have hqR : (q : ℝ) = 2 * bR := by dsimp only [bR]; rw [hq]; push_cast; ring
    rw [Nat.cast_mul, hqR]; ring
  have hSZ_eq : SZ = 2 * (((puncture D V z a).card : ℝ) +
        eps * ((puncture D V z a ∩ parabolicFanN D V q Δ).card : ℝ)) +
      (((puncture D V z (a + 1)).card : ℝ) +
        eps * ((puncture D V z (a + 1) ∩ parabolicFanN D V q Δ).card : ℝ)) := by
    dsimp only [SZ, tentEvenSZ, rR, r, eps]
    rw [tentTilt_sum, tentTilt_sum]
  have hSZ0_le : SZ0 ≤ SZ := by
    rw [hSZ_eq]; dsimp only [SZ0]
    have h1 := mul_le_mul_of_nonneg_left hF0 heps_pos.le
    have h2 := mul_le_mul_of_nonneg_left hF1 heps_pos.le
    linarith only [hP0, hP1, h1, h2]
  have hSZ_pos : 0 < SZ := lt_of_lt_of_le hSZ0_pos hSZ0_le
  have hB_le : B ≤ B0 := by
    dsimp only [B, B0]; rw [hqr_eq]; linarith only [hP1, hP2]
  have hSM_eq : tentEvenSM D V q Δ a z - 6 = SZ - B := by
    unfold tentEvenSM
    have hψ1 : tentTilt rR (parabolicFanN D V q Δ) z = 1 := by
      unfold tentTilt; rw [ite_eq_right hzNotF]
    change SZ - tentTilt rR (parabolicFanN D V q Δ) z *
      (3 * (((q * r : ℕ) : ℝ) - 1) - 2 * ((puncture D V z (a + 2)).card : ℝ) -
        ((puncture D V z (a + 1)).card : ℝ)) - 6 = SZ - B
    rw [hψ1, one_mul]; dsimp only [B]; ring
  have hg_unfold : tentEvenG D V q Δ a z = min eps (max 0 ((SZ - B) / SZ)) := by
    unfold tentEvenG; rw [ite_eq_right hzNotF, hSM_eq]
  rw [hg_unfold]
  have hgoal_nn : 0 ≤ (G + 6) / (3 * bR * (rR - 1)) := by positivity
  by_cases hB0 : B ≤ 0
  · have hge1 : 1 ≤ (SZ - B) / SZ := by
      rw [le_div_iff₀ hSZ_pos]; linarith only [hB0]
    have hge_eps : eps ≤ max 0 ((SZ - B) / SZ) := le_trans heps_le1 (hge1.trans (le_max_right 0 _))
    rw [min_eq_left hge_eps, sub_self]; exact hgoal_nn
  · have hB_pos : 0 < B := lt_of_not_ge hB0
    have hB0_pos : 0 < B0 := lt_of_lt_of_le hB_pos hB_le
    have hrat_mono : (SZ0 - B0) / SZ0 ≤ (SZ - B) / SZ := by
      have h1 : B / SZ ≤ B0 / SZ0 := by
        calc B / SZ ≤ B0 / SZ := div_le_div_of_nonneg_right hB_le hSZ_pos.le
          _ ≤ B0 / SZ0 := div_le_div_of_nonneg_left hB0_pos.le hSZ0_pos hSZ0_le
      have h2 : (SZ0 - B0) / SZ0 = 1 - B0 / SZ0 := by field_simp [hSZ0_pos.ne']
      have h3 : (SZ - B) / SZ = 1 - B / SZ := by field_simp [hSZ_pos.ne']
      rw [h2, h3]; linarith only [h1]
    by_cases h6b : 6 * bR - G ≤ 0
    · have hmin_nn : 0 ≤ min eps (max 0 ((SZ - B) / SZ)) := le_min heps_pos.le (le_max_left 0 _)
      have h1 : eps = (6 * bR) / (3 * bR * (rR - 1)) := by
        dsimp only [eps]; field_simp [hbR_pos.ne', hr1_pos.ne']; ring
      have h2 : (6 * bR) / (3 * bR * (rR - 1)) ≤ (G + 6) / (3 * bR * (rR - 1)) :=
        div_le_div_of_nonneg_right (by linarith only [h6b]) (by positivity)
      linarith only [hmin_nn, h1, h2]
    · have h6b_pos : 0 < 6 * bR - G := lt_of_not_ge h6b
      have hlb_frac : (6 * bR - G) / (3 * bR * (rR + 1)) ≤ (SZ - B) / SZ := by
        calc (6 * bR - G) / (3 * bR * (rR + 1))
            ≤ (6 * bR - G) / SZ0 := div_le_div_of_nonneg_left h6b_pos.le hSZ0_pos hSZ0_ub
          _ ≤ (SZ0 - B0) / SZ0 := div_le_div_of_nonneg_right hmargin hSZ0_pos.le
          _ ≤ (SZ - B) / SZ := hrat_mono
      by_cases hcap : eps ≤ max 0 ((SZ - B) / SZ)
      · rw [min_eq_left hcap, sub_self]; exact hgoal_nn
      · rw [min_eq_right (le_of_not_ge hcap)]
        have hge : (6 * bR - G) / (3 * bR * (rR + 1)) ≤ max 0 ((SZ - B) / SZ) :=
          hlb_frac.trans (le_max_right 0 _)
        have halg : eps - (6 * bR - G) / (3 * bR * (rR + 1)) ≤
            (G + 6) / (3 * bR * (rR - 1)) := by
          have hdiff : (G + 6) / (3 * bR * (rR - 1)) -
                (eps - (6 * bR - G) / (3 * bR * (rR + 1))) =
              (2 * G + 6 * (rR - 2 * bR) + 6) / (3 * bR * (rR - 1) * (rR + 1)) := by
            dsimp only [eps]
            field_simp [hbR_pos.ne', hr1_pos.ne', hrp1_pos.ne']
            ring
          have hnum_nn : 0 ≤ 2 * G + 6 * (rR - 2 * bR) + 6 := by linarith only [hG0, h2b_le_r]
          have hdiv_nn : 0 ≤ (2 * G + 6 * (rR - 2 * bR) + 6) / (3 * bR * (rR - 1) * (rR + 1)) :=
            div_nonneg hnum_nn (by positivity)
          linarith only [hdiff, hdiv_nn]
        linarith only [hge, halg]

/-- **Donor Bound 1 — Closed Sink SCC (`TypeD` & `TypeSF'`):**
For ANY closed strongly connected `K ⊆ V` (`q + 1 ≤ |K| ≤ q + 3 * Δ`) facing `T` (`|T| = r - 1`),
every `w ∈ V₁(K) \ F_full` has `(19 / 20) * (2 / (r - 1)) ≤ tentEvenG w`! -/
private theorem tentEven_closedSinkSCC_V1_g_ge {D : CH.Digraph} {V K T : Finset ℕ}
    {q Δ a w : ℕ}
    (hq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hKV : K ⊆ V) (hTV : T ⊆ V) (hKT : Disjoint K T)
    (hKge : q + 1 ≤ K.card) (hKle : K.card ≤ q + 3 * Δ) (hTcard : T.card = q + Δ - 1)
    (hKsc : ∀ x ∈ K, ∀ y ∈ K, ∃ m, Walk D K x y m)
    (hKcl : ∀ z ∈ K, outN D V z ⊆ K ∪ T)
    (hwK : w ∈ K) (hwdeg1 : (outN D K w).card = 1) (hwNotF : w ∉ parabolicFanN D V q Δ) :
    (19 / 20 : ℝ) * (2 / (((q + Δ : ℕ) : ℝ) - 1)) ≤ tentEvenG D V q Δ a w := by
  classical
  obtain ⟨hΔ3, hq304, h50Δ, hq65, hlin, h25Δ, hwedge⟩ := dipKillRegime_basic hreg
  set r := q + Δ
  set b := a + 1
  set F_full := parabolicFanN D V q Δ
  have hb_ge : 152 ≤ b := by omega
  have h25Δb : 25 * Δ ≤ b := by omega
  have hwV : w ∈ V := hKV hwK
  obtain ⟨hmin1, _, hcomp, hdisj⟩ := tke_closedSinkSCC_struct (by omega) (by omega) (by omega)
    free reg hKV hTV hKT hKge hKle hTcard hKsc hKcl
  have hw_comp : T ⊆ outN D V w := hcomp w (mem_filter.mpr ⟨hwK, hwdeg1⟩)
  have hlow := tke_low_pLinC_70 (by omega) (by omega) hwedge free reg
  set L_tail := setLayer2 D V T
  have htail_hL12 := setLayer2_hL12 (q := q) (Δ := Δ) (shift := 1) (by omega) (by omega) (by omega)
    (by omega) free reg hTV hTcard
  have htail_floor := rootStratDelta_floor (D := D) (V := V) (L := L_tail) (q := q) (Δ := Δ) (shift := 1)
    (by omega) hq65 hlin free reg (by omega) hlow
    (fun i hi1 _ => by
      have h1 : L_tail i ⊆ (Icc 1 i).biUnion L_tail := subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi1, le_rfl⟩)
      rw [biUnion_setLayer2 D V T i hi1] at h1
      exact h1.trans (setBall2_sub hTV (i - 1)))
    (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T i j hi1 hj1 hne)
    (fun i hi1 _ => setLayer2_step D V T i hi1)
    (by dsimp only [L_tail, setLayer2]; omega) htail_hL12
  -- Two disjoint pieces inside `puncture D V w s` for `s ∈ {a, a + 1, a + 2}`:
  -- `P1 s = puncture D K w s` (`|P1 s| ≥ s`) and `P3 s = setBall2 D V T (s - 1)` (`|P3 s| ≥ r * s - 1 - c s`).
  have h2pieces : ∀ s, a ≤ s → s ≤ a + 2 →
      puncture D K w s ⊆ puncture D V w s ∧
      setBall2 D V T (s - 1) ⊆ puncture D V w s ∧
      Disjoint (puncture D K w s) (setBall2 D V T (s - 1)) := by
    intro s hs1 hs2
    have h1 : puncture D K w s ⊆ puncture D V w s :=
      (minFanDelta_internal_puncture_sub hKV hwK).trans inter_subset_left
    have hdjK : Disjoint K (setBall2 D V T (s - 1)) := hdisj s (by omega) (by omega)
    have h2 : setBall2 D V T (s - 1) ⊆ puncture D V w s := by
      intro x hx
      obtain ⟨t, htT, l, hl, wk_tx⟩ := setBall2_walk hTV (s - 1) x hx
      have hwt : D w t = true := (mem_outN.mp (hw_comp htT)).2
      have hne : x ≠ w := fun h => disjoint_left.mp hdjK hwK (h ▸ hx)
      have hxB : x ∈ ball D V w s :=
        mem_ball.mpr ⟨setBall2_sub hTV _ hx, l + 1, by omega, .step (hTV htT) hwt wk_tx⟩
      rw [ball_eq_insert_puncture hwV s, mem_insert] at hxB
      exact hxB.resolve_left hne
    have h3 : Disjoint (puncture D K w s) (setBall2 D V T (s - 1)) :=
      hdjK.mono_left ((minFanDelta_internal_puncture_sub hKV hwK).trans inter_subset_right)
    exact ⟨h1, h2, h3⟩
  set c0 := layerFanDeltaCount D V q Δ L_tail a
  set c1 := layerFanDeltaCount D V q Δ L_tail (a + 1)
  set c2 := layerFanDeltaCount D V q Δ L_tail (a + 2)
  set d0 := c1 - c0
  set d1 := c2 - c1
  have hc0_le_c1 : c0 ≤ c1 := layerFanDeltaCount_mono D V q Δ L_tail (by omega)
  have hc1_le_c2 : c1 ≤ c2 := layerFanDeltaCount_mono D V q Δ L_tail (by omega)
  have hd0_le1 : d0 ≤ 1 := by
    have := layerFanDeltaCount_succ_le D V q Δ L_tail a; dsimp only [d0, c0, c1]; omega
  have hd1_le1 : d1 ≤ 1 := by
    have := layerFanDeltaCount_succ_le D V q Δ L_tail (a + 1)
    change layerFanDeltaCount D V q Δ L_tail (a + 2) ≤ _ at this
    dsimp only [d1, c1, c2]; omega
  have hc0_ub : c0 ≤ a - 1 := by
    have := layerFanDeltaCount_le_pred D V q Δ L_tail a; dsimp only [c0]; omega
  have hP_lb : ∀ s, a ≤ s → s ≤ a + 2 →
      r * s + s - 1 - layerFanDeltaCount D V q Δ L_tail s ≤ (puncture D V w s).card := by
    intro s hs1 hs2
    obtain ⟨h1, h2, h3⟩ := h2pieces s hs1 hs2
    have hsub := card_le_card (union_subset h1 h2)
    rw [card_union_of_disjoint h3] at hsub
    have hp1 := tke_sinkFree_internal_puncture_ge (by omega) free hKV hmin1 hwK s (by omega) (by omega)
    have hp3 := htail_floor s (by omega) (by omega)
    rw [biUnion_setLayer2 D V T s (by omega)] at hp3
    have hcle : layerFanDeltaCount D V q Δ L_tail s ≤ s := by
      have := layerFanDeltaCount_le_pred D V q Δ L_tail s; omega
    have hle_rs : 1 + layerFanDeltaCount D V q Δ L_tail s ≤ r * s :=
      tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) (by omega)
    dsimp only [r] at hp3 hle_rs ⊢
    omega
  have hF_lb : ∀ s, a ≤ s → s ≤ a + 1 →
      (q + 1) * layerFanDeltaCount D V q Δ L_tail (s + 1) ≤ (puncture D V w s ∩ F_full).card := by
    intro s hs1 hs2
    obtain ⟨_, h2, _⟩ := h2pieces s hs1 (by omega)
    have hge := tke_layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := L_tail) (s := s)
      (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T i j hi1 hj1 hne) 1 s le_rfl le_rfl
    have hP3_eq : (Icc 1 s).biUnion L_tail = setBall2 D V T (s - 1) := biUnion_setLayer2 D V T s (by omega)
    have hfc_eq : ((Icc 1 s).filter (fun i => HasMinFanDelta D V q Δ (L_tail i) (L_tail (i + 1)))).card =
        layerFanDeltaCount D V q Δ L_tail (s + 1) := by
      unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
    dsimp only at hge
    rw [hP3_eq, hfc_eq] at hge
    exact hge.trans (card_le_card (inter_subset_inter h2 Subset.rfl))
  -- Cast bounds to `ℝ` and invoke `tentEvenG_gap_of_3piece_lb` with `G = 3 * Δ + 9`!
  set bR : ℝ := (b : ℝ)
  set rR : ℝ := (r : ℝ)
  set DR : ℝ := (Δ : ℝ)
  set c0R : ℝ := (c0 : ℝ)
  set d0R : ℝ := (d0 : ℝ)
  set d1R : ℝ := (d1 : ℝ)
  have hr_eq : rR = 2 * bR + DR := by dsimp only [rR, bR, DR, r, b]; rw [hq]; push_cast; ring
  have hbR_ge : (152 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb_ge
  have hDR_ge : (3 : ℝ) ≤ DR := by dsimp only [DR]; exact_mod_cast hΔ3
  have h25DR : 25 * DR ≤ bR := by dsimp only [DR, bR]; exact_mod_cast h25Δb
  have hc0R_nn : 0 ≤ c0R := Nat.cast_nonneg c0
  have hc0R_ub : c0R ≤ bR - 2 := by
    have : (c0 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hc0_ub
    rw [Nat.cast_sub (by omega : 1 ≤ a)] at this
    dsimp only [c0R, bR, b]; push_cast at this ⊢; linarith only [this]
  have hd0R_nn : 0 ≤ d0R := Nat.cast_nonneg d0
  have hd0R_ub : d0R ≤ 1 := by dsimp only [d0R]; exact_mod_cast hd0_le1
  have hd1R_nn : 0 ≤ d1R := Nat.cast_nonneg d1
  have hd1R_ub : d1R ≤ 1 := by dsimp only [d1R]; exact_mod_cast hd1_le1
  have hr1_pos : 0 < rR - 1 := by linarith only [hr_eq, hbR_ge, hDR_ge]
  have hr_ge304 : 304 ≤ r := by dsimp only [r]; omega
  have hP0R : (bR - 1) * rR + (bR - 1) - 1 - c0R ≤ ((puncture D V w a).card : ℝ) := by
    have h1 : ((r * a + a - 1 - c0 : ℕ) : ℝ) ≤ ((puncture D V w a).card : ℝ) := by
      exact_mod_cast hP_lb a le_rfl (by omega)
    have hsub1 : 1 ≤ r * a + a := by omega
    have hsub2 : c0 ≤ r * a + a - 1 := by
      have : 1 + c0 ≤ r * a := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1, Nat.cast_add, Nat.cast_mul] at h1
    dsimp only [bR, rR, c0R, b, r] at h1 ⊢; push_cast at h1 ⊢; linarith only [h1]
  have hP1R : bR * rR + bR - 1 - (c0R + d0R) ≤ ((puncture D V w (a + 1)).card : ℝ) := by
    have h1 : ((r * (a + 1) + (a + 1) - 1 - c1 : ℕ) : ℝ) ≤ ((puncture D V w (a + 1)).card : ℝ) := by
      exact_mod_cast hP_lb (a + 1) (by omega) (by omega)
    have hc1_eq : c1 = c0 + d0 := by dsimp only [d0]; omega
    rw [hc1_eq] at h1
    have hsub1 : 1 ≤ r * (a + 1) + (a + 1) := by omega
    have hsub2 : c0 + d0 ≤ r * (a + 1) + (a + 1) - 1 := by
      have : 1 + (c0 + d0) ≤ r * (a + 1) := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1, Nat.cast_add, Nat.cast_mul, Nat.cast_add] at h1
    dsimp only [bR, rR, c0R, d0R, b, r] at h1 ⊢; push_cast at h1 ⊢; linarith only [h1]
  have hP2R : (bR + 1) * rR + (bR + 1) - 1 - (c0R + d0R + d1R) ≤ ((puncture D V w (a + 2)).card : ℝ) := by
    have h1 : ((r * (a + 2) + (a + 2) - 1 - c2 : ℕ) : ℝ) ≤ ((puncture D V w (a + 2)).card : ℝ) := by
      exact_mod_cast hP_lb (a + 2) (by omega) le_rfl
    have hc2_eq : c2 = c0 + d0 + d1 := by dsimp only [d0, d1]; omega
    rw [hc2_eq] at h1
    have hsub1 : 1 ≤ r * (a + 2) + (a + 2) := by omega
    have hsub2 : c0 + d0 + d1 ≤ r * (a + 2) + (a + 2) - 1 := by
      have : 1 + (c0 + d0 + d1) ≤ r * (a + 2) := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add] at h1
    dsimp only [bR, rR, c0R, d0R, d1R, b, r] at h1 ⊢; push_cast at h1 ⊢; linarith only [h1]
  have hF0R : (rR - DR + 1) * (c0R + d0R) ≤ ((puncture D V w a ∩ F_full).card : ℝ) := by
    have h1 : (((q + 1) * c1 : ℕ) : ℝ) ≤ ((puncture D V w a ∩ F_full).card : ℝ) := by
      exact_mod_cast hF_lb a le_rfl (by omega)
    have hc1_eq : c1 = c0 + d0 := by dsimp only [d0]; omega
    rw [hc1_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_add] at h1
    dsimp only [rR, DR, c0R, d0R, r] at h1 ⊢; push_cast at h1 ⊢; linarith only [h1]
  have hF1R : (rR - DR + 1) * (c0R + d0R + d1R) ≤ ((puncture D V w (a + 1) ∩ F_full).card : ℝ) := by
    have h1 : (((q + 1) * c2 : ℕ) : ℝ) ≤ ((puncture D V w (a + 1) ∩ F_full).card : ℝ) := by
      exact_mod_cast hF_lb (a + 1) (by omega) le_rfl
    have hc2_eq : c2 = c0 + d0 + d1 := by dsimp only [d0, d1]; omega
    rw [hc2_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h1
    dsimp only [rR, DR, c0R, d0R, d1R, r] at h1 ⊢; push_cast at h1 ⊢; linarith only [h1]
  have hSZ0_pos : 0 < 2 * ((bR - 1) * rR + (bR - 1) - 1 - c0R +
        2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R))) +
      (bR * rR + bR - 1 - (c0R + d0R) + 2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R))) := by
    have hF0nn : 0 ≤ 2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R)) := by
      have : 0 ≤ rR - DR + 1 := by linarith only [hr_eq, hbR_ge]
      positivity
    have hF1nn : 0 ≤ 2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R)) := by
      have : 0 ≤ rR - DR + 1 := by linarith only [hr_eq, hbR_ge]
      positivity
    nlinarith only [hr_eq, hbR_ge, hDR_ge, hc0R_ub, hd0R_ub, hF0nn, hF1nn]
  have hSZ0_ub : 2 * ((bR - 1) * rR + (bR - 1) - 1 - c0R +
        2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R))) +
      (bR * rR + bR - 1 - (c0R + d0R) + 2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R))) ≤
      3 * bR * (rR + 1) := by
    have hdiff : (3 * bR * (rR + 1) -
        (2 * ((bR - 1) * rR + (bR - 1) - 1 - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R))) +
          (bR * rR + bR - 1 - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R))))) * (rR - 1) =
        2 * DR ^ 2 + 8 * DR * bR + 3 * DR * c0R + DR * d0R + 3 * DR +
        8 * bR ^ 2 - 6 * bR * c0R - 10 * bR * d0R - 4 * bR * d1R + 6 * bR -
        9 * c0R - 7 * d0R - 2 * d1R - 5 := by
      field_simp [hr1_pos.ne']; rw [hr_eq]; ring
    have hnum_nn : 0 ≤ 2 * DR ^ 2 + 8 * DR * bR + 3 * DR * c0R + DR * d0R + 3 * DR +
        8 * bR ^ 2 - 6 * bR * c0R - 10 * bR * d0R - 4 * bR * d1R + 6 * bR -
        9 * c0R - 7 * d0R - 2 * d1R - 5 := by
      nlinarith only [hbR_ge, hDR_ge, hc0R_nn, hc0R_ub, hd0R_nn, hd0R_ub, hd1R_nn, hd1R_ub]
    have hmul_nn : 0 ≤ (3 * bR * (rR + 1) -
        (2 * ((bR - 1) * rR + (bR - 1) - 1 - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R))) +
          (bR * rR + bR - 1 - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R))))) * (rR - 1) := by
      linarith only [hdiff, hnum_nn]
    have hnn := nonneg_of_mul_nonneg_left hmul_nn hr1_pos
    linarith only [hnn]
  have hmargin : 6 * bR - (3 * DR + 9) ≤
      (2 * ((bR - 1) * rR + (bR - 1) - 1 - c0R +
          2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R))) +
        (bR * rR + bR - 1 - (c0R + d0R) +
          2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R)))) -
      (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 1) - 1 - (c0R + d0R + d1R)) -
        (bR * rR + bR - 1 - (c0R + d0R))) := by
    have hdiff : ((2 * ((bR - 1) * rR + (bR - 1) - 1 - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R))) +
          (bR * rR + bR - 1 - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R)))) -
        (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 1) - 1 - (c0R + d0R + d1R)) -
          (bR * rR + bR - 1 - (c0R + d0R))) - (6 * bR - (3 * DR + 9))) * (rR - 1) =
        3 * DR ^ 2 + 6 * DR * (bR - c0R) + 4 * bR * d0R +
        12 * c0R + 10 * d0R + 4 * d1R - 4 * DR * d0R - 2 * DR * d1R - 3 * DR := by
      field_simp [hr1_pos.ne']; rw [hr_eq]; ring
    have hnum_nn : 0 ≤ 3 * DR ^ 2 + 6 * DR * (bR - c0R) + 4 * bR * d0R +
        12 * c0R + 10 * d0R + 4 * d1R - 4 * DR * d0R - 2 * DR * d1R - 3 * DR := by
      nlinarith only [hbR_ge, hDR_ge, h25DR, hc0R_nn, hc0R_ub, hd0R_nn, hd0R_ub, hd1R_nn, hd1R_ub]
    have hmul_nn : 0 ≤ ((2 * ((bR - 1) * rR + (bR - 1) - 1 - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R))) +
          (bR * rR + bR - 1 - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (c0R + d0R + d1R)))) -
        (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 1) - 1 - (c0R + d0R + d1R)) -
          (bR * rR + bR - 1 - (c0R + d0R))) - (6 * bR - (3 * DR + 9))) * (rR - 1) := by
      linarith only [hdiff, hnum_nn]
    have hnn := nonneg_of_mul_nonneg_left hmul_nn hr1_pos
    linarith only [hnn]
  have hgap := tentEvenG_gap_of_3piece_lb hq hΔ3 (by omega) hwNotF
    hP0R hP1R hP2R hF0R hF1R (by linarith only [hDR_ge]) hSZ0_pos hSZ0_ub hmargin
  have h19 : (3 * DR + 9 + 6) / (3 * bR * (rR - 1)) ≤ (1 / 20 : ℝ) * (2 / (rR - 1)) := by
    have hnum : 3 * DR + 15 ≤ (3 / 10 : ℝ) * bR := by linarith only [hbR_ge, h25DR]
    have h1 : (3 * DR + 9 + 6) / (3 * bR * (rR - 1)) ≤ ((3 / 10 : ℝ) * bR) / (3 * bR * (rR - 1)) :=
      div_le_div_of_nonneg_right (by linarith only [hnum]) (by positivity)
    have h2 : ((3 / 10 : ℝ) * bR) / (3 * bR * (rR - 1)) = (1 / 20 : ℝ) * (2 / (rR - 1)) := by
      field_simp [show bR ≠ 0 by linarith only [hbR_ge], hr1_pos.ne']; ring
    linarith only [h1, h2]
  linarith only [hgap, h19]

set_option maxHeartbeats 1200000 in
/-- **Donor Bound 2 — Type-1 Non-`y*` Pullback Gap (`tentEvenG`):**
For `z* ∈ (R_{j_t} ∩ B_{j_t}) \ F_full` (`z* ≠ y*`) in any clean layer system of length `len ≤ a`,
reaching `m₀ ∈ M_t` in `k` steps with `k + (2 * (M_t.card - (q + 1)) + 1) + (j_c - j_t) ≤ a`, proves
`2 / (r - 1) - tentEvenG z* ≤ (2 * k + Δ + 2) / (b * (r - 1))`! -/
private theorem tentEven_type1_z_gap {D : CH.Digraph} {V M_t M_c : Finset ℕ}
    {q Δ a len shift j_t j_c zStar m₀ k : ℕ} {L B : ℕ → Finset ℕ}
    (hq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (hlen1 : 1 ≤ len) (_hlen_a : len ≤ a)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ len shift L)
    (hjt1 : 1 ≤ j_t) (hjt_lt : j_t < j_c) (hjc_le : j_c ≤ len - (Δ + 1) / 2)
    (hInvs : ∀ i, 1 ≤ i → i ≤ j_c → LayerBackInv D V q Δ L i)
    (hMt_sub : M_t ⊆ L j_t) (hMt_fan : IsMinFanDelta D V q Δ M_t (L (j_t + 1)))
    (hMc_sub : M_c ⊆ L j_c) (hMc_fan : IsMinFanDelta D V q Δ M_c (L (j_c + 1)))
    (hB_sub : ∀ i, j_t ≤ i → i ≤ j_c → B i ⊆ L i)
    (hB_jc : B j_c = M_c.filter (fun w => (outN D M_c w).card = 1))
    (hY_le : ∀ i, j_t ≤ i → i ≤ j_c → (L i \ B i).card ≤ 2 * Δ - 1)
    (hB_step : ∀ i, j_t ≤ i → i < j_c → ∀ u ∈ B i, (outN D V u ∩ B (i + 1)).Nonempty)
    (hzL : zStar ∈ L j_t) (hzNotM : zStar ∉ M_t) (hzB : zStar ∈ B j_t)
    (hzNotF : zStar ∉ parabolicFanN D V q Δ)
    (hm0 : m₀ ∈ M_t) (hk1 : 1 ≤ k) (hkΔ : k ≤ Δ - 1)
    (hwk_zm : Walk D V zStar m₀ k)
    (hreach_a : k + (2 * (M_t.card - (q + 1)) + 1) + (j_c - j_t) ≤ a) :
    2 / (((q + Δ : ℕ) : ℝ) - 1) - tentEvenG D V q Δ a zStar ≤
      ((2 * k + Δ + 2 : ℕ) : ℝ) / ((((a + 1 : ℕ) : ℝ)) * (((q + Δ : ℕ) : ℝ) - 1)) := by
  classical
  obtain ⟨hΔ3, hq304, h50Δ, hq65, hlin, h25Δ, hwedge⟩ := dipKillRegime_basic hreg
  set r := q + Δ
  set b := a + 1
  set F_full := parabolicFanN D V q Δ
  have hb_ge : 152 ≤ b := by omega
  have h25Δb : 25 * Δ ≤ b := by omega
  have hr_ge304 : 304 ≤ r := by dsimp only [r]; omega
  have hlow := tke_low_pLinC_70 (by omega) (by omega) hwedge free reg
  have hzV : zStar ∈ V := hC.sub j_t hjt1 (by omega) hzL
  -- Helper chain from `j_t` to `B j_c = V₁(M_c)`:
  have hB_to_jc : ∀ d i, j_t ≤ i → i + d = j_c → ∀ u ∈ B i,
      ∃ x ∈ B j_c, Walk D V u x d := by
    intro d
    induction d with
    | zero =>
      intro i _ hEq u hu
      have hi : i = j_c := by omega
      subst hi; exact ⟨u, hu, .refl u⟩
    | succ d ih =>
      intro i hi hEq u hu
      obtain ⟨w, hw⟩ := hB_step i hi (by omega) u hu
      obtain ⟨hwout, hwB⟩ := mem_inter.mp hw
      obtain ⟨x, hx, wk⟩ := ih (i + 1) (by omega) (by omega) w hwB
      exact ⟨x, hx, .step (mem_outN.mp hwout).1 (mem_outN.mp hwout).2 wk⟩
  have hBjc_comp : ∀ x ∈ B j_c, L (j_c + 1) ⊆ outN D V x := fun x hx => by
    rw [hB_jc] at hx
    exact minFanDelta_V1_complete_T hMc_fan reg (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hBjt1_ne : (B (j_t + 1)).Nonempty := by
    apply card_pos.mp
    have hL1 : (L (j_t + 1)).card = r - 1 := hMt_fan.2.2.2.2.2.1
    have hsdiff := card_sdiff_add_card_eq_card (hB_sub (j_t + 1) (by omega) (by omega))
    have hY := hY_le (j_t + 1) (by omega) (by omega)
    omega
  have hMt_to_Bjc : ∀ w ∈ M_t, ∃ x ∈ B j_c, ∃ m ≤ 2 * Δ - 1 + (j_c - j_t), Walk D V w x m := by
    intro w hw
    obtain ⟨v₁, hv₁M, hd1, d₁, hd₁_le, wk1⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMt_fan hw
    obtain ⟨b1v, hb1v⟩ := hBjt1_ne
    have hb1vL : b1v ∈ L (j_t + 1) := hB_sub (j_t + 1) (by omega) (by omega) hb1v
    have hv₁b : D v₁ b1v = true := (mem_outN.mp (minFanDelta_V1_complete_T hMt_fan reg hv₁M hd1 hb1vL)).2
    obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - (j_t + 1)) (j_t + 1) (by omega) (by omega) b1v hb1v
    have hMle := hMt_fan.2.2.2.2.1
    exact ⟨x, hx, d₁ + 1 + (j_c - (j_t + 1)), by omega,
      ((wk1.mono hMt_fan.1).snoc (hC.sub (j_t + 1) (by omega) (by omega) hb1vL) hv₁b).append wk2⟩
  have hLi_to_Bjc : ∀ i, j_t + 1 ≤ i → i < j_c → ∀ y ∈ L i,
      ∃ x ∈ B j_c, ∃ m ≤ 2 * Δ + 2 + (j_c - i), Walk D V y x m := by
    intro i hi1 hijc y hyL
    by_cases hyB : y ∈ B i
    · obtain ⟨x, hx, wk⟩ := hB_to_jc (j_c - i) i (by omega) (by omega) y hyB
      exact ⟨x, hx, j_c - i, by omega, wk⟩
    · obtain ⟨yOpt, hySpec, hT0_clean, hT0_ystar⟩ := hInvs i (by omega) (by omega)
      by_cases hyIs : yOpt = some y
      · obtain ⟨_, _, _, hbi⟩ := hT0_ystar y hyIs
        have hBne : ((B i).erase y).Nonempty := by
          apply card_pos.mp
          have hsdiff := card_sdiff_add_card_eq_card (hB_sub i (by omega) (by omega))
          have hY := hY_le i (by omega) (by omega)
          have hLi := (hySpec y hyIs).2
          have her : (B i).card - 1 ≤ ((B i).erase y).card := pred_card_le_card_erase
          omega
        obtain ⟨b', hb'⟩ := hBne
        obtain ⟨m1, hm1_le, wk1⟩ := tke_layerBackInv_ystar_reaches_T0 (by omega) hbi
          (hB_sub i (by omega) (by omega) (mem_of_mem_erase hb')) (mem_erase.mp hb').1
        have hsubV : L (i - 1) ∪ L i ⊆ V :=
          union_subset (hC.sub (i - 1) (by omega) (by omega)) (hC.sub i (by omega) (by omega))
        obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - i) i (by omega) (by omega) b' (mem_of_mem_erase hb')
        exact ⟨x, hx, m1 + (j_c - i), by omega, (wk1.mono hsubV).append wk2⟩
      · have hnotY : ∀ y', yOpt = some y' → y ≠ y' := fun y' hy' heq => hyIs (by rw [hy', heq])
        obtain ⟨hnoBack, _⟩ := hT0_clean y hyL hnotY
        have hex_b : (outN D V y ∩ (B i ∪ B (i + 1))).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : outN D V y ⊆ (L i \ B i) ∪ (L (i + 1) \ B (i + 1)) := by
            intro w hw
            have hst := hC.stepL i (by omega) (by omega) y hyL hw
            obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hst
            obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
            by_cases hjb : j ≤ i - 1
            · exact (disjoint_left.mp hnoBack hw
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, hwj⟩)).elim
            · by_cases hjeq : j = i
              · have hwNotB : w ∉ B i := fun hm => by
                  have : w ∈ outN D V y ∩ (B i ∪ B (i + 1)) := mem_inter.mpr ⟨hw, mem_union_left _ hm⟩
                  rw [hemp] at this; exact notMem_empty w this
                exact mem_union_left _ (mem_sdiff.mpr ⟨hjeq ▸ hwj, hwNotB⟩)
              · have hji1 : j = i + 1 := by omega
                have hwNotB : w ∉ B (i + 1) := fun hm => by
                  have : w ∈ outN D V y ∩ (B i ∪ B (i + 1)) := mem_inter.mpr ⟨hw, mem_union_right _ hm⟩
                  rw [hemp] at this; exact notMem_empty w this
                exact mem_union_right _ (mem_sdiff.mpr ⟨hji1 ▸ hwj, hwNotB⟩)
          have hc := (reg y (hC.sub i (by omega) (by omega) hyL)).ge.trans
            ((card_le_card hsub).trans (card_union_le _ _))
          have hY1 := hY_le i (by omega) (by omega)
          have hY2 := hY_le (i + 1) (by omega) (by omega)
          omega
        obtain ⟨b', hb'⟩ := hex_b
        obtain ⟨hb'out, hb'B⟩ := mem_inter.mp hb'
        rcases mem_union.mp hb'B with hb'i | hb'i1
        · obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - i) i (by omega) (by omega) b' hb'i
          exact ⟨x, hx, 1 + (j_c - i), by omega, by
            have := Walk.step (mem_outN.mp hb'out).1 (mem_outN.mp hb'out).2 wk2
            rwa [Nat.add_comm] at this⟩
        · obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - (i + 1)) (i + 1) (by omega) (by omega) b' hb'i1
          exact ⟨x, hx, 1 + (j_c - (i + 1)), by omega, by
            have := Walk.step (mem_outN.mp hb'out).1 (mem_outN.mp hb'out).2 wk2
            rwa [Nat.add_comm] at this⟩
  have hLjc_to_Bjc : ∀ y ∈ L j_c, ∃ x ∈ B j_c, ∃ m ≤ 3 * Δ, Walk D V y x m := by
    intro y hyL
    by_cases hyM : y ∈ M_c
    · obtain ⟨v₁, hv₁M, hd1, d₁, hd₁_le, wk1⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMc_fan hyM
      have hMle := hMc_fan.2.2.2.2.1
      exact ⟨v₁, by rw [hB_jc]; exact mem_filter.mpr ⟨hv₁M, hd1⟩, d₁, by omega, wk1.mono hMc_fan.1⟩
    · obtain ⟨yOpt, _, hT0_clean, hT0_ystar⟩ := hInvs j_c (by omega) le_rfl
      by_cases hyIs : yOpt = some y
      · obtain ⟨_, _, _, hbi⟩ := hT0_ystar y hyIs
        obtain ⟨hV1ge, _, _⟩ := minFanDelta_V1_card_ge (by omega) free hMc_fan
        have hMle := hMc_fan.2.2.2.2.1
        obtain ⟨v₁, hv₁⟩ := card_pos.mp (by rw [hB_jc]; omega : 0 < (B j_c).card)
        have hv₁M : v₁ ∈ M_c := (mem_filter.mp (hB_jc ▸ hv₁)).1
        have hv₁ne : v₁ ≠ y := fun h => hyM (h ▸ hv₁M)
        obtain ⟨m1, hm1_le, wk1⟩ := tke_layerBackInv_ystar_reaches_T0 (by omega) hbi (hMc_sub hv₁M) hv₁ne
        have hsubV : L (j_c - 1) ∪ L j_c ⊆ V :=
          union_subset (hC.sub (j_c - 1) (by omega) (by omega)) (hC.sub j_c (by omega) (by omega))
        exact ⟨v₁, hv₁, m1, by omega, wk1.mono hsubV⟩
      · set R₀ := (L j_c \ M_c).filter (fun w => ∀ y', yOpt = some y' → w ≠ y')
        have hR0_le : R₀.card ≤ Δ - 1 := by
          have h1 : R₀.card ≤ (L j_c \ M_c).card := card_le_card (filter_subset _ _)
          have h2 := card_sdiff_add_card_eq_card hMc_sub
          have h3 := (tke_clean_card_bounds hC (i := j_c) (by omega) (by omega)).1
          have h4 := hMc_fan.2.2.2.1
          omega
        have hR0_step : ∀ w ∈ R₀, (outN D (R₀ ∪ M_c) w).Nonempty := by
          intro w hw
          obtain ⟨hwSD, hwNotY⟩ := mem_filter.mp hw
          have hwL : w ∈ L j_c := (mem_sdiff.mp hwSD).1
          obtain ⟨hnoBack, hnoY⟩ := hT0_clean w hwL hwNotY
          have hsplit : outN D V w ⊆ outN D (R₀ ∪ M_c) w ∪ L (j_c + 1) := by
            intro u hu
            have hst := hC.stepL j_c (by omega) (by omega) w hwL hu
            obtain ⟨j, hj, huj⟩ := mem_biUnion.mp hst
            obtain ⟨hj1, hjj⟩ := mem_Icc.mp hj
            by_cases hjb : j ≤ j_c - 1
            · exact (disjoint_left.mp hnoBack hu
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, huj⟩)).elim
            · by_cases hjeq : j = j_c
              · have huL : u ∈ L j_c := hjeq ▸ huj
                by_cases huM : u ∈ M_c
                · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ huM, (mem_outN.mp hu).2⟩)
                · refine mem_union_left _ (mem_outN.mpr ⟨mem_union_left _
                    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huL, huM⟩, fun y' hy' => ?_⟩), (mem_outN.mp hu).2⟩)
                  intro huy'; rw [huy'] at hu; exact hnoY y' hy' (mem_outN.mp hu).2
              · have hj1eq : j = j_c + 1 := by omega
                exact mem_union_right _ (hj1eq ▸ huj)
          have hc := (reg w (hC.sub j_c (by omega) (by omega) hwL)).ge.trans
            ((card_le_card hsplit).trans (card_union_le _ _))
          have hTcard := hMc_fan.2.2.2.2.2.1
          exact card_pos.mp (by omega)
        have hR0_reach : ∀ w ∈ R₀, ∃ m ∈ M_c, ∃ l ≤ Δ - 1, Walk D (R₀ ∪ M_c) w m l := by
          have hbad_emp : R₀.filter (fun w => ¬ ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) w m l) = ∅ := by
            by_contra hne
            set Bad := R₀.filter (fun w => ¬ ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) w m l)
            have hBadV : Bad ⊆ V := ((filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)).trans
              (hC.sub j_c (by omega) (by omega))
            obtain ⟨s0, hs0B, hs0sink⟩ := exists_sink (free.mono_set hBadV)
              (nonempty_iff_ne_empty.mpr hne) (by have : Bad.card ≤ R₀.card := card_le_card (filter_subset _ R₀); omega)
            obtain ⟨hs0R0, hs0No⟩ := mem_filter.mp hs0B
            obtain ⟨u, hu⟩ := hR0_step s0 hs0R0
            obtain ⟨huRM, hs0u⟩ := mem_outN.mp hu
            rcases mem_union.mp huRM with huR0 | huM
            · by_cases huB : u ∈ Bad
              · exact hs0sink u huB hs0u
              · have huYes : ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) u m l := by
                  by_contra hno; exact huB (mem_filter.mpr ⟨huR0, hno⟩)
                obtain ⟨m, hmM, l, wk⟩ := huYes
                exact hs0No ⟨m, hmM, l + 1, .step (mem_union_left _ huR0) hs0u wk⟩
            · exact hs0No ⟨u, huM, 1, .step (mem_union_right _ huM) hs0u (.refl u)⟩
          intro w hw
          have hex : ∃ l, ∃ m ∈ M_c, Walk D (R₀ ∪ M_c) w m l := by
            by_contra hno
            have : w ∈ R₀.filter (fun u => ¬ ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) u m l) :=
              mem_filter.mpr ⟨hw, fun ⟨m, hm, l, wk⟩ => hno ⟨l, m, hm, wk⟩⟩
            rw [hbad_emp] at this; exact notMem_empty w this
          let l0 := Nat.find hex
          obtain ⟨m, hmM, wk0⟩ := Nat.find_spec hex
          have hl0_le : l0 ≤ R₀.card := by
            obtain ⟨f, hf0, hfm, hfstep⟩ := wk0.toFun
            have hfR : ∀ t < l0, f t ∈ R₀ := by
              intro t ht
              have hfRM : f t ∈ R₀ ∪ M_c := by
                rcases Nat.eq_zero_or_pos t with rfl | htpos
                · rw [hf0]; exact mem_union_left _ hw
                · have := (hfstep (t - 1) (by omega)).1; rwa [show t - 1 + 1 = t by omega] at this
              rcases mem_union.mp hfRM with hr | hm
              · exact hr
              · exfalso
                rcases Nat.eq_zero_or_pos t with rfl | htpos
                · rw [hf0] at hm; exact (mem_sdiff.mp (mem_filter.mp hw).1).2 hm
                · have wpref : Walk D (R₀ ∪ M_c) w (f t) t := by
                    rw [← hf0]
                    simpa using walk_of_path_fun (fun j _ hj => by
                      have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                      (fun j hj => (hfstep j (by omega)).2) 0 t (Nat.zero_le t) le_rfl
                  exact Nat.find_min hex ht ⟨f t, hm, wpref⟩
            have hfinj : Set.InjOn f (range l0 : Set ℕ) := by
              have hlt_c : ∀ t1 < l0, ∀ t2 < l0, t1 < t2 → f t1 = f t2 → False := by
                intro t1 ht1' t2 ht2' hlt heq
                have w1 : Walk D (R₀ ∪ M_c) w (f t1) t1 := by
                  rw [← hf0]
                  simpa using walk_of_path_fun (fun j _ hj => by
                    have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                    (fun j hj => (hfstep j (by omega)).2) 0 t1 (Nat.zero_le t1) le_rfl
                have w2 : Walk D (R₀ ∪ M_c) (f t2) m (l0 - t2) := by
                  rw [← hfm]
                  exact walk_of_path_fun (fun j _ hj => by
                    have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                    (fun j hj => (hfstep j (by omega)).2) t2 l0 (by omega) le_rfl
                rw [← heq] at w2
                exact Nat.find_min hex (by omega : t1 + (l0 - t2) < l0) ⟨m, hmM, w1.append w2⟩
              intro t1 ht1 t2 ht2 heq
              by_contra hne2
              rcases lt_or_gt_of_ne hne2 with hlt | hgt
              · exact hlt_c t1 (mem_range.mp ht1) t2 (mem_range.mp ht2) hlt heq
              · exact hlt_c t2 (mem_range.mp ht2) t1 (mem_range.mp ht1) hgt heq.symm
            have hsub : (range l0).image f ⊆ R₀ := fun z hz => by
              obtain ⟨t, ht, rfl⟩ := mem_image.mp hz; exact hfR t (mem_range.mp ht)
            have hc := card_le_card hsub
            rw [card_image_of_injOn hfinj, card_range] at hc; exact hc
          exact ⟨m, hmM, l0, hl0_le.trans hR0_le, wk0⟩
        have hyR0 : y ∈ R₀ := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyL, hyM⟩, fun y' hy' heq => hyIs (by rw [hy', heq])⟩
        obtain ⟨m, hmM, l1, hl1_le, wk1⟩ := hR0_reach y hyR0
        obtain ⟨v₁, hv₁M, hd1, d₁, hd₁_le, wk2⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMc_fan hmM
        have hMle := hMc_fan.2.2.2.2.1
        have hRMV : R₀ ∪ M_c ⊆ V := union_subset
          (((filter_subset _ _).trans sdiff_subset).trans (hC.sub j_c (by omega) (by omega))) hMc_fan.1
        exact ⟨v₁, by rw [hB_jc]; exact mem_filter.mpr ⟨hv₁M, hd1⟩, l1 + d₁, by omega,
          (wk1.mono hRMV).append (wk2.mono hMc_fan.1)⟩
  -- 3 pairwise-disjoint pieces for ALL `s ∈ {a, a + 1, a + 2}`!
  set T_c := L (j_c + 1)
  have hTcV : T_c ⊆ V := hC.sub (j_c + 1) (by omega) (by omega)
  have hTc_card : T_c.card = r - 1 := hMc_fan.2.2.2.2.2.1
  set L_tail := setLayer2 D V T_c
  have htail_hL12 := setLayer2_hL12 (q := q) (Δ := Δ) (shift := 1) (by omega) (by omega) (by omega)
    (by omega) free reg hTcV hTc_card
  have htail_floor := rootStratDelta_floor (D := D) (V := V) (L := L_tail) (q := q) (Δ := Δ) (shift := 1)
    (by omega) hq65 hlin free reg (by omega) hlow
    (fun i hi1 _ => by
      have h1 : L_tail i ⊆ (Icc 1 i).biUnion L_tail := subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi1, le_rfl⟩)
      rw [biUnion_setLayer2 D V T_c i hi1] at h1
      exact h1.trans (setBall2_sub hTcV (i - 1)))
    (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T_c i j hi1 hj1 hne)
    (fun i hi1 _ => setLayer2_step D V T_c i hi1)
    (by dsimp only [L_tail, setLayer2]; omega) htail_hL12
  obtain ⟨v₁t, hv₁tM, hd1t, d₁t, hd1t_le, wk_mv1⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMt_fan hm0
  obtain ⟨xc, hxcB, wk_zxc⟩ := hB_to_jc (j_c - j_t) j_t le_rfl (by omega) zStar hzB
  let P1 : ℕ → Finset ℕ := fun s => insert m₀ (puncture D M_t m₀ (s - k))
  let P2 : Finset ℕ := (Icc (j_t + 1) j_c).biUnion L
  let P3 : ℕ → Finset ℕ := fun s => setBall2 D V T_c (s - (j_c - j_t) - 1)
  have h3pieces : ∀ s, a ≤ s → s ≤ a + 2 →
      P1 s ⊆ puncture D V zStar s ∧ P2 ⊆ puncture D V zStar s ∧ P3 s ⊆ puncture D V zStar s ∧
      Disjoint (P1 s) P2 ∧ Disjoint (P1 s) (P3 s) ∧ Disjoint P2 (P3 s) := by
    intro s hs1 hs2
    have hP1_sub_Mt : P1 s ⊆ M_t := insert_subset hm0 (fun _ hx => puncture_sub hm0 hx)
    have hP1_punc : P1 s ⊆ puncture D V zStar s := by
      intro x hx
      have hxM : x ∈ M_t := hP1_sub_Mt hx
      have hxne : x ≠ zStar := fun h => hzNotM (h ▸ hxM)
      have hxB : x ∈ ball D V zStar s := by
        rcases mem_insert.mp hx with rfl | hxp
        · exact mem_ball.mpr ⟨hMt_fan.1 hm0, k, by omega, hwk_zm⟩
        · have hxBM : x ∈ ball D M_t m₀ (s - k) := by
            rw [ball_eq_insert_puncture hm0 (s - k)]; exact mem_insert_of_mem hxp
          obtain ⟨_, l, hl, wkl⟩ := mem_ball.mp hxBM
          exact mem_ball.mpr ⟨hMt_fan.1 hxM, k + l, by omega, hwk_zm.append (wkl.mono hMt_fan.1)⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hxB
      exact hxB.resolve_left hxne
    have hP2_punc : P2 ⊆ puncture D V zStar s := by
      intro x hx
      obtain ⟨i, hiI, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hi1, hijc⟩ := mem_Icc.mp hiI
      have hxne : x ≠ zStar := fun h => disjoint_left.mp
        (hC.disj i j_t (by omega) (by omega) hjt1 (by omega) (by omega)) hxi (h ▸ hzL)
      obtain ⟨u, huL, wk_ux⟩ := tke_clean_parent_walk hC (m := j_t + 1) (by omega) hi1 (by omega) hxi
      have hv₁tu : D v₁t u = true := (mem_outN.mp (minFanDelta_V1_complete_T hMt_fan reg hv₁tM hd1t huL)).2
      have hUsubV : (Icc (j_t + 1) i).biUnion L ⊆ V :=
        biUnion_subset.mpr fun j' hj' => hC.sub j' (by have := (mem_Icc.mp hj').1; omega)
          (by have := (mem_Icc.mp hj').2; omega)
      have wtot : Walk D V zStar x (k + d₁t + 1 + (i - (j_t + 1))) :=
        ((hwk_zm.append (wk_mv1.mono hMt_fan.1)).snoc (hC.sub (j_t + 1) (by omega) (by omega) huL) hv₁tu).append
          (wk_ux.mono hUsubV)
      have hxB : x ∈ ball D V zStar s :=
        mem_ball.mpr ⟨hC.sub i (by omega) (by omega) hxi, k + d₁t + 1 + (i - (j_t + 1)), by omega, wtot⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hxB
      exact hxB.resolve_left hxne
    have hP3_punc : P3 s ⊆ puncture D V zStar s := by
      intro x hx
      obtain ⟨u, huT, l, hl, wk_ux⟩ := setBall2_walk hTcV (s - (j_c - j_t) - 1) x hx
      have hxcu : D xc u = true := (mem_outN.mp (hBjc_comp xc hxcB huT)).2
      have wtot : Walk D V zStar x ((j_c - j_t) + 1 + l) :=
        (wk_zxc.snoc (hTcV huT) hxcu).append wk_ux
      have hxne : x ≠ zStar := by
        intro hxz; rw [hxz] at wtot
        exact free zStar ((j_c - j_t) + 1 + l) (by omega) (by omega) wtot
      have hxB : x ∈ ball D V zStar s :=
        mem_ball.mpr ⟨setBall2_sub hTcV _ hx, (j_c - j_t) + 1 + l, by omega, wtot⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hxB
      exact hxB.resolve_left hxne
    have hdj12 : Disjoint (P1 s) P2 := disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨i, hiI, hxi⟩ := mem_biUnion.mp hx2
      exact disjoint_left.mp (hC.disj j_t i hjt1 (by omega) (by have := (mem_Icc.mp hiI).1; omega)
        (by have := (mem_Icc.mp hiI).2; omega) (by have := (mem_Icc.mp hiI).1; omega))
        (hMt_sub (hP1_sub_Mt hx1)) hxi
    have hdj13 : Disjoint (P1 s) (P3 s) := disjoint_left.mpr fun x hx1 hx3 => by
      obtain ⟨u, huT, l, hl, wk_ux⟩ := setBall2_walk hTcV (s - (j_c - j_t) - 1) x hx3
      obtain ⟨x', hx'B, m, hm_le, wk_xx'⟩ := hMt_to_Bjc x (hP1_sub_Mt hx1)
      have hx'u : D x' u = true := (mem_outN.mp (hBjc_comp x' hx'B huT)).2
      exact free x (m + 1 + l) (by omega) (by omega) ((wk_xx'.snoc (hTcV huT) hx'u).append wk_ux)
    have hdj23 : Disjoint P2 (P3 s) := disjoint_left.mpr fun x hx2 hx3 => by
      obtain ⟨i, hiI, hxi⟩ := mem_biUnion.mp hx2
      obtain ⟨hi1, hijc⟩ := mem_Icc.mp hiI
      obtain ⟨u, huT, l, hl, wk_ux⟩ := setBall2_walk hTcV (s - (j_c - j_t) - 1) x hx3
      by_cases hilt : i < j_c
      · obtain ⟨x', hx'B, m, hm_le, wk_xx'⟩ := hLi_to_Bjc i hi1 hilt x hxi
        have hx'u : D x' u = true := (mem_outN.mp (hBjc_comp x' hx'B huT)).2
        exact free x (m + 1 + l) (by omega) (by omega) ((wk_xx'.snoc (hTcV huT) hx'u).append wk_ux)
      · have hieq : i = j_c := by omega
        subst hieq
        obtain ⟨x', hx'B, m, hm_le, wk_xx'⟩ := hLjc_to_Bjc x hxi
        have hx'u : D x' u = true := (mem_outN.mp (hBjc_comp x' hx'B huT)).2
        exact free x (m + 1 + l) (by omega) (by omega) ((wk_xx'.snoc (hTcV huT) hx'u).append wk_ux)
    exact ⟨hP1_punc, hP2_punc, hP3_punc, hdj12, hdj13, hdj23⟩
  -- Exact cardinality bounds at `s ∈ {a, a + 1, a + 2}`!
  obtain ⟨hP2_card, _⟩ := tke_layer_Icc_card_eq_sub_drops (by omega) hC (a := j_t + 1) (b := j_c)
    (by omega) (by omega) (by omega)
  set c_mid := ((Icc j_t (j_c - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card
  have hcmid_le : c_mid ≤ j_c - j_t := by
    dsimp only [c_mid]
    calc _ ≤ (Icc j_t (j_c - 1)).card := card_le_card (filter_subset _ _)
      _ = j_c - j_t := by rw [Nat.card_Icc]; omega
  have hcmid_ge1 : 1 ≤ c_mid := card_pos.mpr ⟨j_t, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩,
    M_t, hMt_sub, hMt_fan⟩⟩
  have hP2_card' : P2.card = (j_c - j_t) * r - c_mid := by
    have h1 : j_c - (j_t + 1) + 1 = j_c - j_t := by omega
    have h2 : ((Icc (j_t + 1 - 1) (j_c - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card = c_mid := rfl
    dsimp only [P2, r] at hP2_card ⊢; rw [h1, h2] at hP2_card; exact hP2_card
  set t0 := a - (j_c - j_t)
  have ht0_pos : 1 ≤ t0 := by dsimp only [t0]; omega
  set ct0 := layerFanDeltaCount D V q Δ L_tail t0
  set ct1 := layerFanDeltaCount D V q Δ L_tail (t0 + 1)
  set ct2 := layerFanDeltaCount D V q Δ L_tail (t0 + 2)
  set c0 := c_mid + 1 + ct0
  set d0 := ct1 - ct0
  set d1 := ct2 - ct1
  have hct01 : ct0 ≤ ct1 := layerFanDeltaCount_mono D V q Δ L_tail (by omega)
  have hct12 : ct1 ≤ ct2 := layerFanDeltaCount_mono D V q Δ L_tail (by omega)
  have hd0_le1 : d0 ≤ 1 := by
    have := layerFanDeltaCount_succ_le D V q Δ L_tail t0; dsimp only [d0, ct0, ct1]; omega
  have hd1_le1 : d1 ≤ 1 := by
    have := layerFanDeltaCount_succ_le D V q Δ L_tail (t0 + 1)
    change layerFanDeltaCount D V q Δ L_tail (t0 + 2) ≤ _ at this
    dsimp only [d1, ct1, ct2]; omega
  have hc0_lo : 2 ≤ c0 := by dsimp only [c0]; omega
  have hc0_ub : c0 ≤ a := by
    have := layerFanDeltaCount_le_pred D V q Δ L_tail t0
    dsimp only [c0, ct0, t0] at this ⊢; omega
  have hP1_card : ∀ s, a ≤ s → s ≤ a + 2 → s - k + 1 ≤ (P1 s).card := by
    intro s hs1 hs2
    have hint := minFanDelta_internal_puncture_ge (by omega) free hMt_fan hm0 (s - k) (by omega)
      (by have := minFanDelta_outdeg_le (by omega) free hMt_fan hm0; omega)
    have hdeg1 := minFanDelta_sinkFree (by omega) hMt_fan m₀ hm0
    dsimp only [P1]; rw [card_insert_of_notMem root_not_mem_puncture]; omega
  have hP3_card : ∀ s, a ≤ s → s ≤ a + 2 →
      r * (s - (j_c - j_t)) - 1 - layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t)) ≤ (P3 s).card := by
    intro s hs1 hs2
    have hfl := htail_floor (s - (j_c - j_t)) (by omega) (by omega)
    rw [biUnion_setLayer2 D V T_c (s - (j_c - j_t)) (by omega)] at hfl
    exact hfl
  have hP_tot : ∀ s, a ≤ s → s ≤ a + 2 →
      s * r + (s - k + 1) - (c_mid + 1 + layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t))) ≤
        (puncture D V zStar s).card := by
    intro s hs1 hs2
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h3pieces s hs1 hs2
    have hu := card_le_card (union_subset (union_subset h1 h2) h3)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), card_union_of_disjoint h12] at hu
    have hp1 := hP1_card s hs1 hs2
    have hp3 := hP3_card s hs1 hs2
    have hmul : (j_c - j_t) * r + r * (s - (j_c - j_t)) = s * r := by
      rw [Nat.mul_comm r _, ← Nat.add_mul, show j_c - j_t + (s - (j_c - j_t)) = s by omega]
    have hct_le : layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t)) ≤ s - (j_c - j_t) := by
      have := layerFanDeltaCount_le_pred D V q Δ L_tail (s - (j_c - j_t)); omega
    have hsub1 : c_mid ≤ (j_c - j_t) * r := by nlinarith only [hcmid_le, hr_ge304]
    have hsub2 : 1 + layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t)) ≤ r * (s - (j_c - j_t)) := by
      have hs_ge : 1 ≤ s - (j_c - j_t) := by omega
      nlinarith only [hct_le, hr_ge304, hs_ge]
    omega
  have hF2_ge : (q + 1) * c_mid ≤ (P2 ∩ F_full).card := by
    have hge := tke_layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := L) (s := j_c)
      (fun i j hi1 hij hj1 hjj hne => hC.disj i j hi1 (by omega) hj1 (by omega) hne)
      (j_t + 1) j_c (by omega) le_rfl
    set S_fan := (Icc (j_t + 1) j_c).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))
    set S_drp := (Icc j_t (j_c - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))
    have hS_eq : S_fan.card = S_drp.card := by
      have hj_in_drp : j_t ∈ S_drp := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, M_t, hMt_sub, hMt_fan⟩
      have hjc_in_fan : j_c ∈ S_fan := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, M_c, hMc_sub, hMc_fan⟩
      have hmid_eq : S_fan.erase j_c = S_drp.erase j_t := by
        ext i; simp only [S_fan, S_drp, mem_erase, mem_filter, mem_Icc]
        constructor
        · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨by omega, ⟨by omega, by omega⟩, h4⟩
        · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨by omega, ⟨by omega, by omega⟩, h4⟩
      have h1 := card_erase_add_one hjc_in_fan
      have h2 := card_erase_add_one hj_in_drp
      rw [hmid_eq] at h1; omega
    dsimp only [P2, F_full] at hge ⊢; change (q + 1) * S_fan.card ≤ _ at hge
    rw [hS_eq] at hge; exact hge
  have hF_tot : ∀ s, a ≤ s → s ≤ a + 1 →
      (s - k + 1) + (q + 1) * (c_mid + layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t) + 1)) ≤
        (puncture D V zStar s ∩ F_full).card := by
    intro s hs1 hs2
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h3pieces s hs1 (by omega)
    have hF1_sub : P1 s ⊆ puncture D V zStar s ∩ F_full := fun x hx =>
      mem_inter.mpr ⟨h1 hx, mem_parabolicFanN hMt_fan (insert_subset hm0 (fun _ h => puncture_sub hm0 h) hx)⟩
    have hF2_sub : P2 ∩ F_full ⊆ puncture D V zStar s ∩ F_full := inter_subset_inter h2 Subset.rfl
    have hF3_sub : P3 s ∩ F_full ⊆ puncture D V zStar s ∩ F_full := inter_subset_inter h3 Subset.rfl
    have hc := card_le_card (union_subset (union_subset hF1_sub hF2_sub) hF3_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13.mono_right inter_subset_left,
          h23.mono inter_subset_left inter_subset_left⟩),
        card_union_of_disjoint (h12.mono_right inter_subset_left)] at hc
    have hF3_ge : (q + 1) * layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t) + 1) ≤ (P3 s ∩ F_full).card := by
      have hge := tke_layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := L_tail)
        (s := s - (j_c - j_t)) (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T_c i j hi1 hj1 hne)
        1 (s - (j_c - j_t)) le_rfl le_rfl
      have hP3_eq : (Icc 1 (s - (j_c - j_t))).biUnion L_tail = P3 s :=
        biUnion_setLayer2 D V T_c (s - (j_c - j_t)) (by omega)
      have hfc_eq : ((Icc 1 (s - (j_c - j_t))).filter
          (fun i => HasMinFanDelta D V q Δ (L_tail i) (L_tail (i + 1)))).card =
          layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t) + 1) := by
        unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
      dsimp only at hge; rw [hP3_eq, hfc_eq] at hge; exact hge
    have h1c := hP1_card s hs1 (by omega)
    calc (s - k + 1) + (q + 1) * (c_mid + layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t) + 1))
        = (s - k + 1) + (q + 1) * c_mid + (q + 1) * layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t) + 1) := by ring
      _ ≤ (P1 s).card + (P2 ∩ F_full).card + (P3 s ∩ F_full).card :=
          Nat.add_le_add (Nat.add_le_add h1c hF2_ge) hF3_ge
      _ ≤ (puncture D V zStar s ∩ F_full).card := hc
  -- Cast to `ℝ` and apply `tentEvenG_gap_of_3piece_lb` with `G = 6 * k + 3 * Δ`!
  set bR : ℝ := (b : ℝ)
  set rR : ℝ := (r : ℝ)
  set DR : ℝ := (Δ : ℝ)
  set kR : ℝ := (k : ℝ)
  set c0R : ℝ := (c0 : ℝ)
  set d0R : ℝ := (d0 : ℝ)
  set d1R : ℝ := (d1 : ℝ)
  have hr_eq : rR = 2 * bR + DR := by dsimp only [rR, bR, DR, r, b]; rw [hq]; push_cast; ring
  have hbR_ge : (152 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb_ge
  have hDR_ge : (3 : ℝ) ≤ DR := by dsimp only [DR]; exact_mod_cast hΔ3
  have h25DR : 25 * DR ≤ bR := by dsimp only [DR, bR]; exact_mod_cast h25Δb
  have hkR_lo : (1 : ℝ) ≤ kR := by dsimp only [kR]; exact_mod_cast hk1
  have hkR_ub : kR ≤ DR - 1 := by
    have : (k : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast hkΔ
    rw [Nat.cast_sub (by omega : 1 ≤ Δ)] at this; dsimp only [kR, DR]; push_cast at this ⊢; linarith only [this]
  have hc0R_lo : (2 : ℝ) ≤ c0R := by dsimp only [c0R]; exact_mod_cast hc0_lo
  have hc0R_ub : c0R ≤ bR - 1 := by
    have : (c0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hc0_ub
    dsimp only [c0R, bR, b]; push_cast; linarith only [this]
  have hd0R_nn : 0 ≤ d0R := Nat.cast_nonneg d0
  have hd0R_ub : d0R ≤ 1 := by dsimp only [d0R]; exact_mod_cast hd0_le1
  have hd1R_nn : 0 ≤ d1R := Nat.cast_nonneg d1
  have hd1R_ub : d1R ≤ 1 := by dsimp only [d1R]; exact_mod_cast hd1_le1
  have hr1_pos : 0 < rR - 1 := by linarith only [hr_eq, hbR_ge, hDR_ge]
  have hP0R : (bR - 1) * rR + (bR - kR) - c0R ≤ ((puncture D V zStar a).card : ℝ) := by
    have h1 := hP_tot a le_rfl (by omega)
    have h1R : ((a * r + (a - k + 1) - c0 : ℕ) : ℝ) ≤ ((puncture D V zStar a).card : ℝ) := by
      exact_mod_cast h1
    have hsub : c0 ≤ a * r + (a - k + 1) := by
      have : 0 + c0 ≤ r * a := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm] at this; omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : k ≤ a), Nat.cast_mul] at h1R
    dsimp only [bR, rR, kR, c0R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hP1R : bR * rR + (bR + 1 - kR) - (c0R + d0R) ≤ ((puncture D V zStar (a + 1)).card : ℝ) := by
    have h1 := hP_tot (a + 1) (by omega) (by omega)
    have hsh : a + 1 - (j_c - j_t) = t0 + 1 := by dsimp only [t0]; omega
    rw [hsh] at h1
    have hc1_eq : c_mid + 1 + ct1 = c0 + d0 := by dsimp only [c0, d0]; omega
    have h1R : (((a + 1) * r + (a + 1 - k + 1) - (c0 + d0) : ℕ) : ℝ) ≤
        ((puncture D V zStar (a + 1)).card : ℝ) := by
      rw [← hc1_eq]; exact_mod_cast h1
    have hsub : c0 + d0 ≤ (a + 1) * r + (a + 1 - k + 1) := by
      have : 0 + (c0 + d0) ≤ r * (a + 1) := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm] at this; omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : k ≤ a + 1),
        Nat.cast_mul, Nat.cast_add] at h1R
    dsimp only [bR, rR, kR, c0R, d0R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hP2R : (bR + 1) * rR + (bR + 2 - kR) - (c0R + d0R + d1R) ≤ ((puncture D V zStar (a + 2)).card : ℝ) := by
    have h1 := hP_tot (a + 2) (by omega) le_rfl
    have hsh : a + 2 - (j_c - j_t) = t0 + 2 := by dsimp only [t0]; omega
    rw [hsh] at h1
    have hc2_eq : c_mid + 1 + ct2 = c0 + d0 + d1 := by dsimp only [c0, d0, d1]; omega
    have h1R : (((a + 2) * r + (a + 2 - k + 1) - (c0 + d0 + d1) : ℕ) : ℝ) ≤
        ((puncture D V zStar (a + 2)).card : ℝ) := by
      rw [← hc2_eq]; exact_mod_cast h1
    have hsub : c0 + d0 + d1 ≤ (a + 2) * r + (a + 2 - k + 1) := by
      have : 0 + (c0 + d0 + d1) ≤ r * (a + 2) := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm] at this; omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : k ≤ a + 2),
        Nat.cast_mul, Nat.cast_add, Nat.cast_add] at h1R
    dsimp only [bR, rR, kR, c0R, d0R, d1R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hF0R : (bR - kR) + (rR - DR + 1) * (c0R + d0R - 1) ≤ ((puncture D V zStar a ∩ F_full).card : ℝ) := by
    have h1 := hF_tot a le_rfl (by omega)
    have hcm_eq : c_mid + ct1 = c0 + d0 - 1 := by dsimp only [c0, d0]; omega
    have h1R : (((a - k + 1) + (q + 1) * (c0 + d0 - 1) : ℕ) : ℝ) ≤
        ((puncture D V zStar a ∩ F_full).card : ℝ) := by
      rw [← hcm_eq]; exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : k ≤ a), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ c0 + d0), Nat.cast_add] at h1R
    dsimp only [bR, rR, DR, kR, c0R, d0R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hF1R : (bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1) ≤
      ((puncture D V zStar (a + 1) ∩ F_full).card : ℝ) := by
    have h1 := hF_tot (a + 1) (by omega) le_rfl
    have hsh : a + 1 - (j_c - j_t) + 1 = t0 + 2 := by dsimp only [t0]; omega
    rw [hsh] at h1
    have hcm_eq : c_mid + ct2 = c0 + d0 + d1 - 1 := by dsimp only [c0, d0, d1]; omega
    have h1R : (((a + 1 - k + 1) + (q + 1) * (c0 + d0 + d1 - 1) : ℕ) : ℝ) ≤
        ((puncture D V zStar (a + 1) ∩ F_full).card : ℝ) := by
      rw [← hcm_eq]; exact_mod_cast h1
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : k ≤ a + 1), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ c0 + d0 + d1), Nat.cast_add, Nat.cast_add] at h1R
    dsimp only [bR, rR, DR, kR, c0R, d0R, d1R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hSZ0_pos : 0 < 2 * ((bR - 1) * rR + (bR - kR) - c0R +
        2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1))) +
      (bR * rR + (bR + 1 - kR) - (c0R + d0R) +
        2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1))) := by
    have hF0nn : 0 ≤ 2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1)) := by
      have h1 : 0 ≤ bR - kR := by linarith only [hbR_ge, h25DR, hkR_ub]
      have h2 : 0 ≤ rR - DR + 1 := by linarith only [hr_eq, hbR_ge]
      have h3 : 0 ≤ c0R + d0R - 1 := by linarith only [hc0R_lo, hd0R_nn]
      positivity
    have hF1nn : 0 ≤ 2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1)) := by
      have h1 : 0 ≤ bR + 1 - kR := by linarith only [hbR_ge, h25DR, hkR_ub]
      have h2 : 0 ≤ rR - DR + 1 := by linarith only [hr_eq, hbR_ge]
      have h3 : 0 ≤ c0R + d0R + d1R - 1 := by linarith only [hc0R_lo, hd0R_nn, hd1R_nn]
      positivity
    nlinarith only [hr_eq, hbR_ge, hDR_ge, h25DR, hkR_ub, hc0R_ub, hd0R_ub, hF0nn, hF1nn]
  have hSZ0_ub : 2 * ((bR - 1) * rR + (bR - kR) - c0R +
        2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1))) +
      (bR * rR + (bR + 1 - kR) - (c0R + d0R) +
        2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1))) ≤
      3 * bR * (rR + 1) := by
    have hdiff : (3 * bR * (rR + 1) -
        (2 * ((bR - 1) * rR + (bR - kR) - c0R +
            2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1))) +
          (bR * rR + (bR + 1 - kR) - (c0R + d0R) +
            2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1))))) * (rR - 1) =
        2 * DR ^ 2 + 8 * DR * bR + 3 * DR * c0R + DR * d0R + 3 * DR * kR - 3 * DR +
        8 * bR ^ 2 - 6 * bR * c0R - 10 * bR * d0R - 4 * bR * d1R + 6 * bR * kR -
        9 * c0R - 7 * d0R - 2 * d1R + 3 * kR + 5 := by
      field_simp [hr1_pos.ne']; rw [hr_eq]; ring
    have hnum_nn : 0 ≤ 2 * DR ^ 2 + 8 * DR * bR + 3 * DR * c0R + DR * d0R + 3 * DR * kR - 3 * DR +
        8 * bR ^ 2 - 6 * bR * c0R - 10 * bR * d0R - 4 * bR * d1R + 6 * bR * kR -
        9 * c0R - 7 * d0R - 2 * d1R + 3 * kR + 5 := by
      nlinarith only [hbR_ge, hDR_ge, hkR_lo, hc0R_lo, hc0R_ub, hd0R_nn, hd0R_ub, hd1R_nn, hd1R_ub]
    have hmul_nn : 0 ≤ (3 * bR * (rR + 1) -
        (2 * ((bR - 1) * rR + (bR - kR) - c0R +
            2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1))) +
          (bR * rR + (bR + 1 - kR) - (c0R + d0R) +
            2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1))))) * (rR - 1) := by
      linarith only [hdiff, hnum_nn]
    have hnn := nonneg_of_mul_nonneg_left hmul_nn hr1_pos
    linarith only [hnn]
  have hmargin : 6 * bR - (6 * kR + 3 * DR) ≤
      (2 * ((bR - 1) * rR + (bR - kR) - c0R +
          2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1))) +
        (bR * rR + (bR + 1 - kR) - (c0R + d0R) +
          2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1)))) -
      (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 2 - kR) - (c0R + d0R + d1R)) -
        (bR * rR + (bR + 1 - kR) - (c0R + d0R))) := by
    have hdiff : ((2 * ((bR - 1) * rR + (bR - kR) - c0R +
            2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1))) +
          (bR * rR + (bR + 1 - kR) - (c0R + d0R) +
            2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1)))) -
        (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 2 - kR) - (c0R + d0R + d1R)) -
          (bR * rR + (bR + 1 - kR) - (c0R + d0R))) - (6 * bR - (6 * kR + 3 * DR))) * (rR - 1) =
        3 * DR ^ 2 + 6 * DR * (bR - c0R) - 4 * DR * d0R - 2 * DR * d1R +
        4 * bR * d0R + 12 * c0R + 10 * d0R + 4 * d1R - 6 * kR - 7 := by
      field_simp [hr1_pos.ne']; rw [hr_eq]; ring
    have hnum_nn : 0 ≤ 3 * DR ^ 2 + 6 * DR * (bR - c0R) - 4 * DR * d0R - 2 * DR * d1R +
        4 * bR * d0R + 12 * c0R + 10 * d0R + 4 * d1R - 6 * kR - 7 := by
      nlinarith only [hbR_ge, hDR_ge, h25DR, hkR_lo, hkR_ub, hc0R_lo, hc0R_ub, hd0R_nn, hd0R_ub, hd1R_nn, hd1R_ub]
    have hmul_nn : 0 ≤ ((2 * ((bR - 1) * rR + (bR - kR) - c0R +
            2 / (rR - 1) * ((bR - kR) + (rR - DR + 1) * (c0R + d0R - 1))) +
          (bR * rR + (bR + 1 - kR) - (c0R + d0R) +
            2 / (rR - 1) * ((bR + 1 - kR) + (rR - DR + 1) * (c0R + d0R + d1R - 1)))) -
        (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 2 - kR) - (c0R + d0R + d1R)) -
          (bR * rR + (bR + 1 - kR) - (c0R + d0R))) - (6 * bR - (6 * kR + 3 * DR))) * (rR - 1) := by
      linarith only [hdiff, hnum_nn]
    have hnn := nonneg_of_mul_nonneg_left hmul_nn hr1_pos
    linarith only [hnn]
  have hgap := tentEvenG_gap_of_3piece_lb hq hΔ3 (by omega) hzNotF
    hP0R hP1R hP2R hF0R hF1R (by linarith only [hkR_lo, hDR_ge]) hSZ0_pos hSZ0_ub hmargin
  have hsimp : (6 * kR + 3 * DR + 6) / (3 * bR * (rR - 1)) =
      ((2 * k + Δ + 2 : ℕ) : ℝ) / (bR * (rR - 1)) := by
    dsimp only [kR, DR]; push_cast
    field_simp [show bR ≠ 0 by linarith only [hbR_ge], hr1_pos.ne']; ring
  linarith only [hgap, hsimp]

set_option maxHeartbeats 1000000 in
/-- **Donor Bound 3 — Type-1 `y*` Pullback Gap (`tentEvenG`):**
For `y* ∈ L j_t \ F_full` (`2 ≤ j_t ≤ len ≤ a`), proves
`2 / (r - 1) - tentEvenG y* ≤ (3 * Δ) / (b * (r - 1))`! -/
private theorem tentEven_type1_ystar_gap {D : CH.Digraph} {V M_t : Finset ℕ}
    {q Δ a len shift j_t yStar : ℕ} {L : ℕ → Finset ℕ}
    (hq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (hlen_a : len ≤ a)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ len shift L)
    (hjt2 : 2 ≤ j_t) (hjt_le : j_t ≤ len)
    (hMt_sub : M_t ⊆ L j_t) (hMt_fan : IsMinFanDelta D V q Δ M_t (L (j_t + 1)))
    (hyL : yStar ∈ L j_t) (hyNotF : yStar ∉ parabolicFanN D V q Δ)
    (hy_fwd : (outN D V yStar ∩ L (j_t + 1)).Nonempty)
    (hbi : ∃ (plen : ℕ) (p : ℕ → ℕ) (dirty : Finset ℕ),
      q ≤ plen ∧ plen ≤ q + Δ ∧ p plen = yStar ∧
      (∀ idx < plen, p idx ∈ L (j_t - 1)) ∧
      (∀ i1 i2, i1 ≤ plen → i2 ≤ plen → p i1 = p i2 → i1 = i2) ∧
      (∀ idx < plen, D (p idx) (p (idx + 1)) = true) ∧
      D yStar (p 0) = true ∧
      dirty.card ≤ 2 * Δ ∧
      (∀ idx < plen - 1, idx ∉ dirty → ∀ x ∈ L j_t, x ≠ yStar → D (p idx) x = true)) :
    2 / (((q + Δ : ℕ) : ℝ) - 1) - tentEvenG D V q Δ a yStar ≤
      ((3 * Δ : ℕ) : ℝ) / ((((a + 1 : ℕ) : ℝ)) * (((q + Δ : ℕ) : ℝ) - 1)) := by
  classical
  obtain ⟨hΔ3, hq304, h50Δ, hq65, hlin, h25Δ, hwedge⟩ := dipKillRegime_basic hreg
  set r := q + Δ
  set b := a + 1
  set F_full := parabolicFanN D V q Δ
  have hb_ge : 152 ≤ b := by omega
  have h25Δb : 25 * Δ ≤ b := by omega
  have hr_ge304 : 304 ≤ r := by dsimp only [r]; omega
  have hlow := tke_low_pLinC_70 (by omega) (by omega) hwedge free reg
  have hyV : yStar ∈ V := hC.sub j_t (by omega) (by omega) hyL
  obtain ⟨plen, p, dirty, hqlen, _, _, hpL, hinj_p, hparc, hyp0, hdcard, hclean⟩ := hbi
  obtain ⟨u₁, hu₁⟩ := hy_fwd
  obtain ⟨hu₁out, hu₁L⟩ := mem_inter.mp hu₁
  have hu₁V : u₁ ∈ V := hC.sub (j_t + 1) (by omega) (by omega) hu₁L
  have hyNotM : yStar ∉ M_t := fun hm => hyNotF (mem_parabolicFanN hMt_fan hm)
  obtain ⟨d0_idx, _, hd0_idx_le, hd0_not⟩ := exists_clean_within (L := plen) (a := 0) (K := 2 * Δ)
    hdcard (by omega)
  obtain ⟨hV1ge, _, _⟩ := minFanDelta_V1_card_ge (by omega) free hMt_fan
  have hMtle := hMt_fan.2.2.2.2.1
  obtain ⟨v₁t, hv₁t⟩ := card_pos.mp (by omega : 0 < (M_t.filter (fun w => (outN D M_t w).card = 1)).card)
  have hv₁tM : v₁t ∈ M_t := (mem_filter.mp hv₁t).1
  have hv₁t_ne : v₁t ≠ yStar := fun h => hyNotM (h ▸ hv₁tM)
  have hv₁t_u1 : D v₁t u₁ = true :=
    (mem_outN.mp (minFanDelta_V1_complete_T hMt_fan reg hv₁tM (mem_filter.mp hv₁t).2 hu₁L)).2
  let P1 : ℕ → Finset ℕ := fun s => (range s).image p
  let P2 : Finset ℕ := M_t
  let P3 : ℕ → Finset ℕ := fun s => ball D V u₁ (s - 1)
  have hpV : ∀ idx < plen, p idx ∈ V := fun idx hidx => hC.sub (j_t - 1) (by omega) (by omega) (hpL idx hidx)
  have h3pieces : ∀ s, a ≤ s → s ≤ a + 2 →
      P1 s ⊆ puncture D V yStar s ∧ P2 ⊆ puncture D V yStar s ∧ P3 s ⊆ puncture D V yStar s ∧
      Disjoint (P1 s) P2 ∧ Disjoint (P1 s) (P3 s) ∧ Disjoint P2 (P3 s) := by
    intro s hs1 hs2
    have hP1_punc : P1 s ⊆ puncture D V yStar s := by
      intro x hx
      obtain ⟨idx, hidxR, rfl⟩ := mem_image.mp hx
      have hidxs : idx < s := mem_range.mp hidxR
      have hne : p idx ≠ yStar := fun h => disjoint_left.mp
        (hC.disj (j_t - 1) j_t (by omega) (by omega) (by omega) (by omega) (by omega))
        (hpL idx (by omega)) (h ▸ hyL)
      have w0a : Walk D V (p 0) (p idx) idx := by
        simpa using walk_of_path_fun (L := s) (fun j _ hj => hpV j (by omega))
          (fun j hj => hparc j (by omega)) 0 idx (Nat.zero_le idx) (by omega)
      have hxB : p idx ∈ ball D V yStar s :=
        mem_ball.mpr ⟨hpV idx (by omega), idx + 1, by omega, .step (hpV 0 (by omega)) hyp0 w0a⟩
      rw [ball_eq_insert_puncture hyV s, mem_insert] at hxB
      exact hxB.resolve_left hne
    have hP2_punc : P2 ⊆ puncture D V yStar s := by
      intro m hm
      have hne : m ≠ yStar := fun h => hyNotM (h ▸ hm)
      have w0d : Walk D V (p 0) (p d0_idx) d0_idx := by
        simpa using walk_of_path_fun (L := d0_idx) (fun j _ hj => hpV j (by omega))
          (fun j hj => hparc j (by omega)) 0 d0_idx (Nat.zero_le d0_idx) le_rfl
      have hpdm : D (p d0_idx) m = true := hclean d0_idx (by omega) hd0_not m (hMt_sub hm) hne
      have hxB : m ∈ ball D V yStar s :=
        mem_ball.mpr ⟨hMt_fan.1 hm, d0_idx + 2, by omega,
          (Walk.step (hpV 0 (by omega)) hyp0 w0d).snoc (hMt_fan.1 hm) hpdm⟩
      rw [ball_eq_insert_puncture hyV s, mem_insert] at hxB
      exact hxB.resolve_left hne
    have hP3_punc : P3 s ⊆ puncture D V yStar s := by
      intro x hx
      obtain ⟨hxV, l, hl, wk⟩ := mem_ball.mp hx
      have wtot : Walk D V yStar x (l + 1) := .step hu₁V (mem_outN.mp hu₁out).2 wk
      have hne : x ≠ yStar := by
        intro hxy; rw [hxy] at wtot; exact free yStar (l + 1) (by omega) (by omega) wtot
      have hxB : x ∈ ball D V yStar s := mem_ball.mpr ⟨hxV, l + 1, by omega, wtot⟩
      rw [ball_eq_insert_puncture hyV s, mem_insert] at hxB
      exact hxB.resolve_left hne
    have hdj12 : Disjoint (P1 s) P2 := disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨idx, hidxR, rfl⟩ := mem_image.mp hx1
      exact disjoint_left.mp (hC.disj (j_t - 1) j_t (by omega) (by omega) (by omega) (by omega) (by omega))
        (hpL idx (by have := mem_range.mp hidxR; omega)) (hMt_sub hx2)
    have hdj13 : Disjoint (P1 s) (P3 s) := disjoint_left.mpr fun x hx1 hx3 => by
      obtain ⟨idx, hidxR, rfl⟩ := mem_image.mp hx1
      have hidxs : idx < s := mem_range.mp hidxR
      obtain ⟨_, l, hl, wk_u1a⟩ := mem_ball.mp hx3
      obtain ⟨d, had, hd_le, hd_not⟩ := exists_clean_within (L := plen) (a := idx) (K := 2 * Δ)
        hdcard (by omega)
      have wad := walk_of_path_fun (L := d) (fun j _ hj => hpV j (by omega))
        (fun j hj => hparc j (by omega)) idx d had le_rfl
      have hpdv1 : D (p d) v₁t = true := hclean d (by omega) hd_not v₁t (hMt_sub hv₁tM) hv₁t_ne
      have wcyc : Walk D V u₁ u₁ (l + (d - idx) + 1 + 1) :=
        ((wk_u1a.append wad).snoc (hMt_fan.1 hv₁tM) hpdv1).snoc hu₁V hv₁t_u1
      exact free u₁ (l + (d - idx) + 1 + 1) (by omega) (by omega) wcyc
    have hdj23 : Disjoint P2 (P3 s) := disjoint_left.mpr fun x hx2 hx3 => by
      obtain ⟨_, l, hl, wk⟩ := mem_ball.mp hx3
      exact minFanDelta_no_short_walk_T_to_N' (by omega) (by omega) free reg hMt_fan hu₁L hx2 (by omega) wk
    exact ⟨hP1_punc, hP2_punc, hP3_punc, hdj12, hdj13, hdj23⟩
  set L_u := bfs D V u₁
  have hLu_hL12 := bfs_hL12 (D := D) (V := V) (q := q) (Δ := Δ) (v := u₁) (by omega) (by omega) (by omega)
    free reg hu₁V
  have hLu_floor := rootStratDelta_floor (D := D) (V := V) (L := L_u) (q := q) (Δ := Δ) (shift := 0)
    (by omega) hq65 hlin free reg (Nat.zero_le Δ) hlow
    (fun i _ _ => bfs_sub hu₁V i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 _ x hx y hy => puncture_step (k := i) free hu₁V (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
    (by dsimp only [L_u]; rw [bfs_one_eq_outN free (by omega) hu₁V, reg u₁ hu₁V]; omega) hLu_hL12
  set c0 := layerFanDeltaCount D V q Δ L_u (a - 1)
  set c1 := layerFanDeltaCount D V q Δ L_u a
  set c2 := layerFanDeltaCount D V q Δ L_u (a + 1)
  set d0 := c1 - c0
  set d1 := c2 - c1
  have hc01 : c0 ≤ c1 := layerFanDeltaCount_mono D V q Δ L_u (by omega)
  have hc12 : c1 ≤ c2 := layerFanDeltaCount_mono D V q Δ L_u (by omega)
  have hd0_le1 : d0 ≤ 1 := by
    have := layerFanDeltaCount_succ_le D V q Δ L_u (a - 1)
    rw [show a - 1 + 1 = a by omega] at this; dsimp only [d0, c0, c1]; omega
  have hd1_le1 : d1 ≤ 1 := by
    have := layerFanDeltaCount_succ_le D V q Δ L_u a; dsimp only [d1, c1, c2]; omega
  have hc0_ub : c0 ≤ a - 1 := by
    have := layerFanDeltaCount_le_pred D V q Δ L_u (a - 1); dsimp only [c0]; omega
  have hP_tot : ∀ s, a ≤ s → s ≤ a + 2 →
      s * r + (s + 2 - Δ) - layerFanDeltaCount D V q Δ L_u (s - 1) ≤ (puncture D V yStar s).card := by
    intro s hs1 hs2
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h3pieces s hs1 hs2
    have hu := card_le_card (union_subset (union_subset h1 h2) h3)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), card_union_of_disjoint h12] at hu
    have hp1 : (P1 s).card = s := by
      dsimp only [P1]
      rw [card_image_of_injOn (fun i1 h1' i2 h2' h => hinj_p i1 i2 (by have := mem_range.mp h1'; omega)
        (by have := mem_range.mp h2'; omega) h), card_range]
    have hp2 : q + 1 ≤ P2.card := hMt_fan.2.2.2.1
    have hp3 : r * (s - 1) + 1 - layerFanDeltaCount D V q Δ L_u (s - 1) ≤ (P3 s).card := by
      have hfl := hLu_floor (s - 1) (by omega) (by omega)
      rw [Nat.sub_zero] at hfl
      have hball_eq : (P3 s).card = (puncture D V u₁ (s - 1)).card + 1 := ball_card_puncture hu₁V (s - 1)
      have hfc_le : layerFanDeltaCount D V q Δ L_u (s - 1) ≤ s - 1 := by
        have := layerFanDeltaCount_le_pred D V q Δ L_u (s - 1); omega
      have hsub : layerFanDeltaCount D V q Δ L_u (s - 1) ≤ r * (s - 1) := by nlinarith only [hfc_le, hr_ge304]
      have hfl' : r * (s - 1) - layerFanDeltaCount D V q Δ L_u (s - 1) ≤ (puncture D V u₁ (s - 1)).card := hfl
      rw [hball_eq]; omega
    have hmul : r * (s - 1) + r = s * r := by
      rw [Nat.mul_comm r (s - 1), ← Nat.succ_mul, Nat.succ_eq_add_one, show s - 1 + 1 = s by omega]
    have hfc_le : layerFanDeltaCount D V q Δ L_u (s - 1) ≤ s - 1 := by
      have := layerFanDeltaCount_le_pred D V q Δ L_u (s - 1); omega
    have hsub : layerFanDeltaCount D V q Δ L_u (s - 1) ≤ r * (s - 1) := by nlinarith only [hfc_le, hr_ge304]
    dsimp only [r] at hp3 hmul hsub ⊢; omega
  have hF_tot : ∀ s, a ≤ s → s ≤ a + 1 →
      (q + 1) * (1 + layerFanDeltaCount D V q Δ L_u s) ≤ (puncture D V yStar s ∩ F_full).card := by
    intro s hs1 hs2
    obtain ⟨_, h2, h3, _, _, h23⟩ := h3pieces s hs1 (by omega)
    have hF2_sub : P2 ⊆ puncture D V yStar s ∩ F_full := fun x hx =>
      mem_inter.mpr ⟨h2 hx, mem_parabolicFanN hMt_fan hx⟩
    have hF3_sub : puncture D V u₁ (s - 1) ∩ F_full ⊆ puncture D V yStar s ∩ F_full := fun x hx => by
      have hxB : x ∈ P3 s := by
        dsimp only [P3]; rw [ball_eq_insert_puncture hu₁V (s - 1)]
        exact mem_insert_of_mem (mem_inter.mp hx).1
      exact mem_inter.mpr ⟨h3 hxB, (mem_inter.mp hx).2⟩
    have hdj : Disjoint P2 (puncture D V u₁ (s - 1) ∩ F_full) :=
      h23.mono_right fun x hx => by
        dsimp only [P3]; rw [ball_eq_insert_puncture hu₁V (s - 1)]
        exact mem_insert_of_mem (mem_inter.mp hx).1
    have hc := card_le_card (union_subset hF2_sub hF3_sub)
    rw [card_union_of_disjoint hdj] at hc
    have hF3_ge := tke_layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := L_u) (s := s - 1)
      (fun i j _ _ _ _ hne => bfs_disj i j hne) 1 (s - 1) le_rfl le_rfl
    have hfc_eq : ((Icc 1 (s - 1)).filter (fun i => HasMinFanDelta D V q Δ (L_u i) (L_u (i + 1)))).card =
        layerFanDeltaCount D V q Δ L_u s := by unfold layerFanDeltaCount; rfl
    dsimp only at hF3_ge; rw [hfc_eq] at hF3_ge
    have h2ge : q + 1 ≤ P2.card := hMt_fan.2.2.2.1
    have hF3_ge' : (q + 1) * layerFanDeltaCount D V q Δ L_u s ≤ (puncture D V u₁ (s - 1) ∩ F_full).card := hF3_ge
    rw [Nat.mul_add, Nat.mul_one]; omega
  -- Cast to `ℝ` and apply `tentEvenG_gap_of_3piece_lb` with `G = 9 * Δ - 6`!
  set bR : ℝ := (b : ℝ)
  set rR : ℝ := (r : ℝ)
  set DR : ℝ := (Δ : ℝ)
  set c0R : ℝ := (c0 : ℝ)
  set d0R : ℝ := (d0 : ℝ)
  set d1R : ℝ := (d1 : ℝ)
  have hr_eq : rR = 2 * bR + DR := by dsimp only [rR, bR, DR, r, b]; rw [hq]; push_cast; ring
  have hbR_ge : (152 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb_ge
  have hDR_ge : (3 : ℝ) ≤ DR := by dsimp only [DR]; exact_mod_cast hΔ3
  have h25DR : 25 * DR ≤ bR := by dsimp only [DR, bR]; exact_mod_cast h25Δb
  have hc0R_nn : 0 ≤ c0R := Nat.cast_nonneg c0
  have hc0R_ub : c0R ≤ bR - 2 := by
    have : (c0 : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hc0_ub
    rw [Nat.cast_sub (by omega : 1 ≤ a)] at this
    dsimp only [c0R, bR, b]; push_cast at this ⊢; linarith only [this]
  have hd0R_nn : 0 ≤ d0R := Nat.cast_nonneg d0
  have hd0R_ub : d0R ≤ 1 := by dsimp only [d0R]; exact_mod_cast hd0_le1
  have hd1R_nn : 0 ≤ d1R := Nat.cast_nonneg d1
  have hd1R_ub : d1R ≤ 1 := by dsimp only [d1R]; exact_mod_cast hd1_le1
  have hr1_pos : 0 < rR - 1 := by linarith only [hr_eq, hbR_ge, hDR_ge]
  have hP0R : (bR - 1) * rR + (bR + 1 - DR) - c0R ≤ ((puncture D V yStar a).card : ℝ) := by
    have h1 := hP_tot a le_rfl (by omega)
    have h1R : ((a * r + (a + 2 - Δ) - c0 : ℕ) : ℝ) ≤ ((puncture D V yStar a).card : ℝ) := by
      exact_mod_cast h1
    have hsub : c0 ≤ a * r + (a + 2 - Δ) := by
      have : 0 + c0 ≤ r * a := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm] at this; omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ a + 2), Nat.cast_mul] at h1R
    dsimp only [bR, rR, DR, c0R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hP1R : bR * rR + (bR + 2 - DR) - (c0R + d0R) ≤ ((puncture D V yStar (a + 1)).card : ℝ) := by
    have h1 := hP_tot (a + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h1
    have hc1_eq : c1 = c0 + d0 := by dsimp only [d0]; omega
    have h1R : (((a + 1) * r + (a + 1 + 2 - Δ) - (c0 + d0) : ℕ) : ℝ) ≤
        ((puncture D V yStar (a + 1)).card : ℝ) := by
      rw [← hc1_eq]; exact_mod_cast h1
    have hsub : c0 + d0 ≤ (a + 1) * r + (a + 1 + 2 - Δ) := by
      have : 0 + (c0 + d0) ≤ r * (a + 1) := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm] at this; omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ a + 1 + 2), Nat.cast_mul,
        Nat.cast_add] at h1R
    dsimp only [bR, rR, DR, c0R, d0R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hP2R : (bR + 1) * rR + (bR + 3 - DR) - (c0R + d0R + d1R) ≤ ((puncture D V yStar (a + 2)).card : ℝ) := by
    have h1 := hP_tot (a + 2) (by omega) le_rfl
    have hsh : a + 2 - 1 = a + 1 := by omega
    rw [hsh] at h1
    have hc2_eq : c2 = c0 + d0 + d1 := by dsimp only [d0, d1]; omega
    have h1R : (((a + 2) * r + (a + 2 + 2 - Δ) - (c0 + d0 + d1) : ℕ) : ℝ) ≤
        ((puncture D V yStar (a + 2)).card : ℝ) := by
      rw [← hc2_eq]; exact_mod_cast h1
    have hsub : c0 + d0 + d1 ≤ (a + 2) * r + (a + 2 + 2 - Δ) := by
      have : 0 + (c0 + d0 + d1) ≤ r * (a + 2) := tke_shift_drop_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Nat.mul_comm] at this; omega
    rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ a + 2 + 2), Nat.cast_mul,
        Nat.cast_add, Nat.cast_add] at h1R
    dsimp only [bR, rR, DR, c0R, d0R, d1R, b, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hF0R : (rR - DR + 1) * (1 + c0R + d0R) ≤ ((puncture D V yStar a ∩ F_full).card : ℝ) := by
    have h1 := hF_tot a le_rfl (by omega)
    have hc1_eq : c1 = c0 + d0 := by dsimp only [d0]; omega
    have h1R : (((q + 1) * (1 + (c0 + d0)) : ℕ) : ℝ) ≤ ((puncture D V yStar a ∩ F_full).card : ℝ) := by
      rw [← hc1_eq]; exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h1R
    dsimp only [rR, DR, c0R, d0R, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hF1R : (rR - DR + 1) * (1 + c0R + d0R + d1R) ≤ ((puncture D V yStar (a + 1) ∩ F_full).card : ℝ) := by
    have h1 := hF_tot (a + 1) (by omega) le_rfl
    have hc2_eq : c2 = c0 + d0 + d1 := by dsimp only [d0, d1]; omega
    have h1R : (((q + 1) * (1 + (c0 + d0 + d1)) : ℕ) : ℝ) ≤ ((puncture D V yStar (a + 1) ∩ F_full).card : ℝ) := by
      rw [← hc2_eq]; exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add] at h1R
    dsimp only [rR, DR, c0R, d0R, d1R, r] at h1R ⊢; push_cast at h1R ⊢; linarith only [h1R]
  have hSZ0_pos : 0 < 2 * ((bR - 1) * rR + (bR + 1 - DR) - c0R +
        2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R))) +
      (bR * rR + (bR + 2 - DR) - (c0R + d0R) +
        2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R))) := by
    have hF0nn : 0 ≤ 2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R)) := by
      have : 0 ≤ rR - DR + 1 := by linarith only [hr_eq, hbR_ge]
      positivity
    have hF1nn : 0 ≤ 2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R)) := by
      have : 0 ≤ rR - DR + 1 := by linarith only [hr_eq, hbR_ge]
      positivity
    nlinarith only [hr_eq, hbR_ge, hDR_ge, h25DR, hc0R_ub, hd0R_ub, hF0nn, hF1nn]
  have hSZ0_ub : 2 * ((bR - 1) * rR + (bR + 1 - DR) - c0R +
        2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R))) +
      (bR * rR + (bR + 2 - DR) - (c0R + d0R) +
        2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R))) ≤
      3 * bR * (rR + 1) := by
    have hdiff : (3 * bR * (rR + 1) -
        (2 * ((bR - 1) * rR + (bR + 1 - DR) - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R))) +
          (bR * rR + (bR + 2 - DR) - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R))))) * (rR - 1) =
        5 * DR ^ 2 + 14 * DR * bR + 3 * DR * c0R + DR * d0R - 9 * DR +
        8 * bR ^ 2 - 6 * bR * c0R - 10 * bR * d0R - 4 * bR * d1R - 24 * bR -
        9 * c0R - 7 * d0R - 2 * d1R - 2 := by
      field_simp [hr1_pos.ne']; rw [hr_eq]; ring
    have hnum_nn : 0 ≤ 5 * DR ^ 2 + 14 * DR * bR + 3 * DR * c0R + DR * d0R - 9 * DR +
        8 * bR ^ 2 - 6 * bR * c0R - 10 * bR * d0R - 4 * bR * d1R - 24 * bR -
        9 * c0R - 7 * d0R - 2 * d1R - 2 := by
      nlinarith only [hbR_ge, hDR_ge, hc0R_nn, hc0R_ub, hd0R_nn, hd0R_ub, hd1R_nn, hd1R_ub]
    have hmul_nn : 0 ≤ (3 * bR * (rR + 1) -
        (2 * ((bR - 1) * rR + (bR + 1 - DR) - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R))) +
          (bR * rR + (bR + 2 - DR) - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R))))) * (rR - 1) := by
      linarith only [hdiff, hnum_nn]
    have hnn := nonneg_of_mul_nonneg_left hmul_nn hr1_pos
    linarith only [hnn]
  have hmargin : 6 * bR - (9 * DR - 6) ≤
      (2 * ((bR - 1) * rR + (bR + 1 - DR) - c0R +
          2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R))) +
        (bR * rR + (bR + 2 - DR) - (c0R + d0R) +
          2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R)))) -
      (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 3 - DR) - (c0R + d0R + d1R)) -
        (bR * rR + (bR + 2 - DR) - (c0R + d0R))) := by
    have hdiff : ((2 * ((bR - 1) * rR + (bR + 1 - DR) - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R))) +
          (bR * rR + (bR + 2 - DR) - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R)))) -
        (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 3 - DR) - (c0R + d0R + d1R)) -
          (bR * rR + (bR + 2 - DR) - (c0R + d0R))) - (6 * bR - (9 * DR - 6))) * (rR - 1) =
        3 * DR ^ 2 + 6 * DR * (bR - c0R) - 4 * DR * d0R - 2 * DR * d1R +
        4 * bR * d0R + 18 * bR + 12 * c0R + 10 * d0R + 4 * d1R + 3 := by
      field_simp [hr1_pos.ne']; rw [hr_eq]; ring
    have hnum_nn : 0 ≤ 3 * DR ^ 2 + 6 * DR * (bR - c0R) - 4 * DR * d0R - 2 * DR * d1R +
        4 * bR * d0R + 18 * bR + 12 * c0R + 10 * d0R + 4 * d1R + 3 := by
      nlinarith only [hbR_ge, hDR_ge, h25DR, hc0R_nn, hc0R_ub, hd0R_nn, hd0R_ub, hd1R_nn, hd1R_ub]
    have hmul_nn : 0 ≤ ((2 * ((bR - 1) * rR + (bR + 1 - DR) - c0R +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R))) +
          (bR * rR + (bR + 2 - DR) - (c0R + d0R) +
            2 / (rR - 1) * ((rR - DR + 1) * (1 + c0R + d0R + d1R)))) -
        (6 * bR * rR + 3 - 2 * ((bR + 1) * rR + (bR + 3 - DR) - (c0R + d0R + d1R)) -
          (bR * rR + (bR + 2 - DR) - (c0R + d0R))) - (6 * bR - (9 * DR - 6))) * (rR - 1) := by
      linarith only [hdiff, hnum_nn]
    have hnn := nonneg_of_mul_nonneg_left hmul_nn hr1_pos
    linarith only [hnn]
  have hgap := tentEvenG_gap_of_3piece_lb hq hΔ3 (by omega) hyNotF
    hP0R hP1R hP2R hF0R hF1R (by linarith only [hDR_ge]) hSZ0_pos hSZ0_ub hmargin
  have hsimp : (9 * DR - 6 + 6) / (3 * bR * (rR - 1)) = ((3 * Δ : ℕ) : ℝ) / (bR * (rR - 1)) := by
    dsimp only [DR]; push_cast
    field_simp [show bR ≠ 0 by linarith only [hbR_ge], hr1_pos.ne']; ring
  linarith only [hgap, hsimp]

/-! ### 3. Clean Subinterval Unpaid-Miss Bound & Cut-Partition Discharge -/

open Classical in
private noncomputable def tkeBackBRec (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ)
    (B_top : Finset ℕ) (j_c : ℕ) : ℕ → Finset ℕ
  | 0 => B_top
  | k + 1 => (L (j_c - (k + 1))).filter
      (fun u => (outN D V u ∩ tkeBackBRec D V L B_top j_c k).Nonempty)

open Classical in
private theorem tkeBackBRec_succ (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ)
    (B_top : Finset ℕ) (j_c k : ℕ) :
    tkeBackBRec D V L B_top j_c (k + 1) =
      (L (j_c - (k + 1))).filter
        (fun u => (outN D V u ∩ tkeBackBRec D V L B_top j_c k).Nonempty) := rfl

open Classical in
set_option maxHeartbeats 1400000 in
/-- **Clean Subinterval Unpaid Missing-Tilt Bound (`1 ≤ len ≤ a`, Log-Free):**
For ANY clean layer system `IsCleanLayerSystem D V q Δ len shift L` of length `1 ≤ len ≤ a`
(`q = 2 * a + 2`), summed directly over `missSet := D_all.biUnion (L · \ F_full)` (NO `Z(v)`
division, NO `Z_hi` bound, so disjoint subintervals add cleanly without donor overlap!):
  `(2 / (r - 1)) * |missSet| - ∑ z ∈ missSet, tentEvenG z ≤ (8 * Δ - 2) * (Δ - 1) / (r - 1)`. -/
private theorem tentEven_clean_unpaid_miss_le {D : CH.Digraph} {V : Finset ℕ}
    {q Δ a len shift : ℕ} {L : ℕ → Finset ℕ}
    (hq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (hlen1 : 1 ≤ len) (hlen_a : len ≤ a)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ len shift L) :
    let F_full := parabolicFanN D V q Δ
    let rR : ℝ := ((q + Δ : ℕ) : ℝ)
    let missSet := ((Icc 1 len).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))).biUnion
      (fun j => L j \ F_full)
    (2 / (rR - 1)) * (missSet.card : ℝ) - ∑ z ∈ missSet, tentEvenG D V q Δ a z ≤
      (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
  classical
  intro F_full rR missSet
  obtain ⟨hΔ3, hq304, h50Δ, hq65, hlin, h25Δ, hwedge⟩ := dipKillRegime_basic hreg
  set r := q + Δ
  set b := a + 1
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hr1_pos : (0 : ℝ) < rR - 1 := by
    have : (1 : ℝ) < rR := by dsimp only [rR]; exact_mod_cast (show 1 < q + Δ by omega)
    linarith only [this]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by dsimp only [b]; positivity
  have hsum_nn : 0 ≤ ∑ z ∈ missSet, tentEvenG D V q Δ a z :=
    sum_nonneg fun z _ => tentEvenG_nonneg hr2
  set s_late := (Δ + 1) / 2
  set len' := len - s_late
  set D_all := (Icc 1 len).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
  set D_main := D_all.filter (fun j => j ≤ len')
  set D_late := D_all.filter (fun j => len' < j)
  have hdrop_R_le : ∀ j ∈ D_all, (L j \ F_full).card ≤ Δ - 1 := by
    intro j hj
    obtain ⟨hjI, N', hN'L, hN'fan⟩ := mem_filter.mp hj
    have hN'sub : N' ⊆ L j ∩ F_full := fun w hw => mem_inter.mpr ⟨hN'L hw, mem_parabolicFanN hN'fan hw⟩
    have h1 : (L j \ F_full).card + (L j ∩ F_full).card = (L j).card := by
      have hdj : Disjoint (L j \ F_full) (L j ∩ F_full) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
      have hun : (L j \ F_full) ∪ (L j ∩ F_full) = L j := by
        ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      rw [← card_union_of_disjoint hdj, hun]
    have h2 := hN'fan.2.2.2.1.trans (card_le_card hN'sub)
    have h3 := (tke_clean_card_bounds hC (mem_Icc.mp hjI).1 (by have := (mem_Icc.mp hjI).2; omega)).1
    omega
  have hlate_card : (D_late.biUnion (fun j => L j \ F_full)).card ≤ s_late * (Δ - 1) := by
    have hDl_le : D_late.card ≤ s_late := by
      have hsub : D_late ⊆ Icc (len' + 1) len := fun j hj => by
        obtain ⟨hjA, hgt⟩ := mem_filter.mp hj
        exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp (mem_filter.mp hjA).1).2⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc; dsimp only [len', s_late] at hc ⊢; omega
    calc (D_late.biUnion (fun j => L j \ F_full)).card
        ≤ ∑ j ∈ D_late, (L j \ F_full).card := card_biUnion_le
      _ ≤ ∑ _j ∈ D_late, (Δ - 1) := sum_le_sum fun j hj => hdrop_R_le j (mem_filter.mp hj).1
      _ = D_late.card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ s_late * (Δ - 1) := Nat.mul_le_mul_right _ hDl_le
  by_cases hDmain_emp : D_main = ∅
  · have hmiss_eq : missSet = D_late.biUnion (fun j => L j \ F_full) := by
      have hDeq : D_all = D_late := by
        ext j; simp only [D_late, mem_filter, iff_self_and]
        intro hjA; by_contra hle
        have : j ∈ D_main := mem_filter.mpr ⟨hjA, by omega⟩
        rw [hDmain_emp] at this; exact notMem_empty j this
      dsimp only [missSet]; rw [← hDeq]
    have hnum_nat : 2 * missSet.card ≤ (8 * Δ - 2) * (Δ - 1) := by
      rw [hmiss_eq]
      have h2s : 2 * s_late ≤ 8 * Δ - 2 := by dsimp only [s_late]; omega
      calc 2 * (D_late.biUnion (fun j => L j \ F_full)).card
          ≤ 2 * (s_late * (Δ - 1)) := Nat.mul_le_mul_left 2 hlate_card
        _ = (2 * s_late) * (Δ - 1) := by ring
        _ ≤ (8 * Δ - 2) * (Δ - 1) := Nat.mul_le_mul_right _ h2s
    have hnum_R : (2 : ℝ) * (missSet.card : ℝ) ≤ (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnum_nat
    have hdiv := div_le_div_of_nonneg_right hnum_R hr1_pos.le
    have hlhs : (2 / (rR - 1)) * (missSet.card : ℝ) = 2 * (missSet.card : ℝ) / (rR - 1) := by ring
    linarith only [hdiv, hlhs, hsum_nn]
  · have hDmain_ne : D_main.Nonempty := nonempty_iff_ne_empty.mpr hDmain_emp
    set j_c := D_main.max' hDmain_ne
    have hjc_mem : j_c ∈ D_main := max'_mem D_main hDmain_ne
    have hjc_le_max : ∀ j ∈ D_main, j ≤ j_c := fun j hj => le_max' D_main j hj
    have hjc1 : 1 ≤ j_c := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjc_mem).1).1).1
    have hjc_b' : j_c ≤ len' := (mem_filter.mp hjc_mem).2
    have hInvs := strong_at_most_one_back_arc (by omega) (by omega) (by omega) free reg hC
    let M_of : ℕ → Finset ℕ := fun j =>
      if h : j ∈ D_main then Classical.choose (mem_filter.mp (mem_filter.mp h).1).2 else ∅
    have hM_spec : ∀ j ∈ D_main, M_of j ⊆ L j ∧ IsMinFanDelta D V q Δ (M_of j) (L (j + 1)) := by
      intro j hj
      dsimp only [M_of]; rw [dite_eq_left hj]
      exact Classical.choose_spec (mem_filter.mp (mem_filter.mp hj).1).2
    let a_of : ℕ → ℕ := fun j => (M_of j).card - (q + 1)
    set M_c := M_of j_c
    have hMc_sub : M_c ⊆ L j_c := (hM_spec j_c hjc_mem).1
    have hMc_fan : IsMinFanDelta D V q Δ M_c (L (j_c + 1)) := (hM_spec j_c hjc_mem).2
    set B_top := M_c.filter (fun w => (outN D M_c w).card = 1)
    let B : ℕ → Finset ℕ := fun i => tkeBackBRec D V L B_top j_c (j_c - i)
    have hB_jc : B j_c = B_top := by dsimp only [B]; rw [Nat.sub_self]; rfl
    have hB_step_eq : ∀ i, i < j_c → B i = (L i).filter (fun u => (outN D V u ∩ B (i + 1)).Nonempty) := by
      intro i hi
      dsimp only [B]
      have heq : j_c - i = (j_c - (i + 1)) + 1 := by omega
      rw [heq, tkeBackBRec_succ, show j_c - (j_c - (i + 1) + 1) = i by omega]
    have hB_sub : ∀ i, 1 ≤ i → i ≤ j_c → B i ⊆ L i := by
      intro i hi1 hij
      by_cases heq : i = j_c
      · subst heq; rw [hB_jc]; exact (filter_subset _ M_c).trans hMc_sub
      · rw [hB_step_eq i (by omega)]; exact filter_subset _ _
    have hB_step : ∀ i, 1 ≤ i → i < j_c → ∀ u ∈ B i, (outN D V u ∩ B (i + 1)).Nonempty := by
      intro i _ hij u hu; rw [hB_step_eq i hij] at hu; exact (mem_filter.mp hu).2
    have hY_contract : ∀ d, d < j_c →
        let i := j_c - d
        (L i \ B i).card ≤ 2 * Δ - 1 - ((Icc i j_c).filter (fun k => (L k).card = r - 1)).card := by
      intro d
      induction d with
      | zero =>
        intro _
        dsimp only
        rw [Nat.sub_zero, hB_jc]
        obtain ⟨hV1ge, _, _⟩ := minFanDelta_V1_card_ge (by omega) free hMc_fan
        have hMcle := hMc_fan.2.2.2.2.1
        have hV1sub : B_top ⊆ L j_c := (filter_subset _ M_c).trans hMc_sub
        have hsdiff := card_sdiff_add_card_eq_card hV1sub
        have hLle := (tke_clean_card_bounds hC hjc1 (by omega)).1
        rw [Icc_self]
        by_cases hdrop : (L j_c).card = r - 1
        · rw [filter_singleton, ite_eq_left hdrop, card_singleton]; dsimp only [B_top, r] at *; omega
        · rw [filter_singleton, ite_eq_right hdrop, card_empty]; dsimp only [B_top, r] at *; omega
      | succ d ih =>
        intro hd
        dsimp only
        set i := j_c - (d + 1)
        have hi1 : 1 ≤ i := by dsimp only [i]; omega
        have hi_lt : i < j_c := by dsimp only [i]; omega
        have hi1_eq : i + 1 = j_c - d := by dsimp only [i]; omega
        have hprev := ih (by omega)
        dsimp only at hprev
        rw [← hi1_eq] at hprev
        have hY_eq : L i \ B i = (L i).filter (fun u => Disjoint (outN D V u) (B (i + 1))) := by
          rw [hB_step_eq i hi_lt]
          ext u; simp only [mem_sdiff, mem_filter, not_and, Finset.disjoint_iff_inter_eq_empty,
            Finset.not_nonempty_iff_eq_empty]
          tauto
        have hstep := layer_contraction_clean (B_next := B (i + 1)) (by omega) (by omega) (by omega)
          free reg hC hi1 (by omega) (hInvs i hi1 (by omega))
          (by omega : (L (i + 1) \ B (i + 1)).card ≤ 2 * Δ - 1)
        rw [← hY_eq] at hstep
        have hIcc_ins : Icc i j_c = insert i (Icc (i + 1) j_c) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hi_not : i ∉ Icc (i + 1) j_c := fun h => by have := (mem_Icc.mp h).1; omega
        rw [hIcc_ins, filter_insert]
        by_cases hdrop : (L i).card = r - 1
        · rw [ite_eq_left hdrop, card_insert_of_notMem (fun h => hi_not (mem_filter.mp h).1)]
          dsimp only [r] at hdrop hprev ⊢; omega
        · rw [ite_eq_right hdrop]
          dsimp only [r] at hprev ⊢; omega
    have hY_le_all : ∀ i, 1 ≤ i → i ≤ j_c → (L i \ B i).card ≤ 2 * Δ - 1 := by
      intro i hi1 hij
      have h := hY_contract (j_c - i) (by omega)
      dsimp only at h; rw [show j_c - (j_c - i) = i by omega] at h; omega
    set D_early := D_main.filter (fun j => s_late + j < Δ + a_of j)
    set D_act := D_main.filter (fun j => Δ + a_of j ≤ s_late + j)
    -- 1. Late + Early bound:
    have hearly_card : (D_early.biUnion (fun j => L j \ F_full)).card ≤
        ∑ jt ∈ Icc 1 (2 * Δ), (Δ - 1 - (s_late + jt + 1 - Δ)) := by
      have hDe_sub : D_early ⊆ Icc 1 (2 * Δ) := fun j hj => by
        obtain ⟨hjM, hlt⟩ := mem_filter.mp hj
        have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).1
        have h3 := (hM_spec j hjM).2.2.2.2.2.1
        dsimp only [a_of, s_late] at hlt
        exact mem_Icc.mpr ⟨h1, by omega⟩
      calc (D_early.biUnion (fun j => L j \ F_full)).card
          ≤ ∑ j ∈ D_early, (L j \ F_full).card := card_biUnion_le
        _ ≤ ∑ j ∈ D_early, (Δ - 1 - (s_late + j + 1 - Δ)) := sum_le_sum fun j hj => by
            obtain ⟨hjM, hlt⟩ := mem_filter.mp hj
            have hsubM : M_of j ⊆ L j ∩ F_full := fun w hw =>
              mem_inter.mpr ⟨(hM_spec j hjM).1 hw, mem_parabolicFanN (hM_spec j hjM).2 hw⟩
            have h1 : (L j \ F_full).card + (L j ∩ F_full).card = (L j).card := by
              have hdj : Disjoint (L j \ F_full) (L j ∩ F_full) :=
                disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
              have hun : (L j \ F_full) ∪ (L j ∩ F_full) = L j := by
                ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
              rw [← card_union_of_disjoint hdj, hun]
            have h2 := card_le_card hsubM
            have h3 := (tke_clean_card_bounds hC (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).1
              (by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).2; omega)).1
            have h4 := (hM_spec j hjM).2.2.2.2.1
            dsimp only [a_of] at hlt; omega
        _ ≤ ∑ jt ∈ Icc 1 (2 * Δ), (Δ - 1 - (s_late + jt + 1 - Δ)) := sum_le_sum_of_subset hDe_sub
    have hlate_early_2 : 2 * ((D_late.biUnion (fun j => L j \ F_full)).card +
        (D_early.biUnion (fun j => L j \ F_full)).card) ≤ (3 * Δ - 4) * (Δ - 1) := by
      have hel := early_late_R_sum_le hΔ3
      dsimp only at hel; dsimp only [s_late] at hlate_card hearly_card ⊢; omega
    -- 2. Type-2 cardinality bound:
    set S_T2 := D_act.biUnion (fun j => (L j \ F_full) ∩ (L j \ B j))
    have hT2_2 : 2 * S_T2.card ≤ 3 * Δ * (Δ - 1) := by
      set m := D_main.card
      let e : Fin m ↪o ℕ := D_main.orderEmbOfFin rfl
      have he_mem : ∀ t : Fin m, e t ∈ D_main := fun t => orderEmbOfFin_mem D_main rfl t
      have hm_pos : 0 < m := card_pos.mpr hDmain_ne
      have he_top : e ⟨m - 1, by omega⟩ = j_c := by
        apply le_antisymm (hjc_le_max _ (he_mem _))
        have hjc_ran : j_c ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hjc_mem
        obtain ⟨t0, ht0⟩ := hjc_ran
        rw [← ht0]; exact e.monotone (Fin.mk_le_mk.mpr (by omega))
      let f : ℕ → ℕ := fun t =>
        if h : t < m then ((L (e ⟨t, h⟩) \ F_full) ∩ (L (e ⟨t, h⟩) \ B (e ⟨t, h⟩))).card else 0
      have hf_bound : ∀ t < m, f t ≤ min (Δ - 1) (2 * Δ - 1 - (m - 1 - t)) := by
        intro t ht
        dsimp only [f]; rw [dite_eq_left ht]
        set jt := e ⟨t, ht⟩
        have hjtM : jt ∈ D_main := he_mem ⟨t, ht⟩
        have hjt1 : 1 ≤ jt := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjtM).1).1).1
        have hjt_jc : jt ≤ j_c := hjc_le_max jt hjtM
        have h1 : ((L jt \ F_full) ∩ (L jt \ B jt)).card ≤ Δ - 1 :=
          (card_le_card inter_subset_left).trans (hdrop_R_le jt (mem_filter.mp hjtM).1)
        have h2 : ((L jt \ F_full) ∩ (L jt \ B jt)).card ≤ (L jt \ B jt).card :=
          card_le_card inter_subset_right
        have hcon := hY_contract (j_c - jt) (by omega)
        dsimp only at hcon; rw [show j_c - (j_c - jt) = jt by omega] at hcon
        have hcnt_ge : m - 1 - t ≤ ((Icc jt j_c).filter (fun k => (L k).card = r - 1)).card := by
          let gMap : ℕ → ℕ := fun u => if hu : u < m then e ⟨u, hu⟩ + 1 else 0
          have hsub_img : (Ico t (m - 1)).image gMap ⊆
              (Icc jt j_c).filter (fun k => (L k).card = r - 1) := by
            intro k hk
            obtain ⟨u, huI, rfl⟩ := mem_image.mp hk
            obtain ⟨htu, hum⟩ := mem_Ico.mp huI
            have hum' : u < m := by omega
            dsimp only [gMap]; rw [dite_eq_left hum']
            have heuM : e ⟨u, hum'⟩ ∈ D_main := he_mem ⟨u, hum'⟩
            have hle_jt : jt ≤ e ⟨u, hum'⟩ := e.monotone (Fin.mk_le_mk.mpr htu)
            have hlt_jc : e ⟨u, hum'⟩ < j_c := by
              rw [← he_top]; exact e.strictMono (Fin.mk_lt_mk.mpr hum)
            obtain ⟨_, _, hfan⟩ := (mem_filter.mp (mem_filter.mp heuM).1).2
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hfan.2.2.2.2.2.1⟩
          have hinj_g : Set.InjOn gMap (Ico t (m - 1) : Set ℕ) := by
            intro u1 hu1 u2 hu2 heq
            have h1' : u1 < m := by have := (mem_Ico.mp hu1).2; omega
            have h2' : u2 < m := by have := (mem_Ico.mp hu2).2; omega
            dsimp only [gMap] at heq; rw [dite_eq_left h1', dite_eq_left h2'] at heq
            have heq' : e ⟨u1, h1'⟩ = e ⟨u2, h2'⟩ := by omega
            exact congrArg Fin.val (e.injective heq')
          have hc := card_le_card hsub_img
          rw [card_image_of_injOn hinj_g, Nat.card_Ico] at hc; exact hc
        omega
      have hT2_le_sum : S_T2.card ≤ ∑ t ∈ range m, f t := by
        have hsub_sum : ∑ j ∈ D_act, ((L j \ F_full) ∩ (L j \ B j)).card ≤
            ∑ j ∈ D_main, ((L j \ F_full) ∩ (L j \ B j)).card :=
          sum_le_sum_of_subset (filter_subset _ D_main)
        have hbij_D : ∑ j ∈ D_main, ((L j \ F_full) ∩ (L j \ B j)).card = ∑ t ∈ range m, f t := by
          have hex_e : ∀ j ∈ D_main, ∃ t : Fin m, e t = j := fun j hj => by
            have : j ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hj
            exact this
          refine sum_bij (fun j hj => (Classical.choose (hex_e j hj)).1) ?_ ?_ ?_ ?_
          · intro j hj; exact mem_range.mpr (Classical.choose (hex_e j hj)).2
          · intro j1 h1 j2 h2 heq
            have hs1 := Classical.choose_spec (hex_e j1 h1)
            have hs2 := Classical.choose_spec (hex_e j2 h2)
            rw [← hs1, ← hs2]; congr 1; exact Fin.ext heq
          · intro t ht
            have htm : t < m := mem_range.mp ht
            refine ⟨e ⟨t, htm⟩, he_mem ⟨t, htm⟩, ?_⟩
            have hs := Classical.choose_spec (hex_e (e ⟨t, htm⟩) (he_mem ⟨t, htm⟩))
            exact congrArg Fin.val (e.injective hs)
          · intro j hj
            set t' := Classical.choose (hex_e j hj)
            have hs : e t' = j := Classical.choose_spec (hex_e j hj)
            dsimp only [f]; rw [dite_eq_left t'.2]
            have hfin : (⟨t'.1, t'.2⟩ : Fin m) = t' := rfl
            rw [hfin, hs]
        calc S_T2.card ≤ ∑ j ∈ D_act, ((L j \ F_full) ∩ (L j \ B j)).card := card_biUnion_le
          _ ≤ ∑ j ∈ D_main, ((L j \ F_full) ∩ (L j \ B j)).card := hsub_sum
          _ = ∑ t ∈ range m, f t := hbij_D
      have htri := type2_unjump_sum_le (Δ := Δ) (c := m) (f := f) (by omega) hf_bound
      omega
    -- 3. Type-1 pullback gap bound (`T1 j := (L j \ F_full) ∩ B j` for `j ∈ D_act.erase j_c`):
    let T1 : ℕ → Finset ℕ := fun j => (L j \ F_full) ∩ B j
    have hT1_jc_emp : T1 j_c = ∅ := by
      ext z; simp only [T1, mem_inter, mem_sdiff, notMem_empty, iff_false, not_and]
      intro hz hzB
      rw [hB_jc] at hzB
      exact hz.2 (mem_parabolicFanN hMc_fan (mem_filter.mp hzB).1)
    have hT1_per_layer : ∀ j ∈ D_act.erase j_c,
        ∑ z ∈ T1 j, (2 / (rR - 1) - tentEvenG D V q Δ a z) ≤
          (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)) := by
      intro j hjE
      have hj_ne_jc : j ≠ j_c := (mem_erase.mp hjE).1
      have hjAct : j ∈ D_act := mem_of_mem_erase hjE
      obtain ⟨hjM, hact⟩ := mem_filter.mp hjAct
      have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).1
      have hj_lt_jc : j < j_c := lt_of_le_of_ne (hjc_le_max j hjM) hj_ne_jc
      obtain ⟨hMj_sub, hMj_fan⟩ := hM_spec j hjM
      obtain ⟨yOpt, hySpec, hT0_clean, hT0_ystar⟩ := hInvs j hj1 (by omega)
      set R₀ := (L j \ M_of j).filter (fun z => ∀ y, yOpt = some y → z ≠ y)
      have hR0_dj : Disjoint R₀ (M_of j) :=
        disjoint_sdiff_self_left.mono_left (filter_subset _ _)
      have hR0_step : ∀ w ∈ R₀, (outN D (R₀ ∪ M_of j) w).Nonempty := by
        intro w hw
        obtain ⟨hwSD, hwNotY⟩ := mem_filter.mp hw
        have hwL : w ∈ L j := (mem_sdiff.mp hwSD).1
        obtain ⟨hnoBack, hnoY⟩ := hT0_clean w hwL hwNotY
        have hsplit : outN D V w ⊆ outN D (R₀ ∪ M_of j) w ∪ L (j + 1) := by
          intro u hu
          have hst := hC.stepL j hj1 (by omega) w hwL hu
          obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hst
          obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
          by_cases hib : i ≤ j - 1
          · exact (disjoint_left.mp hnoBack hu
              (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hib⟩, hui⟩)).elim
          · by_cases hieq : i = j
            · have huL : u ∈ L j := hieq ▸ hui
              by_cases huM : u ∈ M_of j
              · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ huM, (mem_outN.mp hu).2⟩)
              · refine mem_union_left _ (mem_outN.mpr ⟨mem_union_left _
                  (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huL, huM⟩, fun y' hy' => ?_⟩), (mem_outN.mp hu).2⟩)
                intro huy'; rw [huy'] at hu; exact hnoY y' hy' (mem_outN.mp hu).2
            · have hi1eq : i = j + 1 := by omega
              exact mem_union_right _ (hi1eq ▸ hui)
        have hc := (reg w (hC.sub j hj1 (by omega) hwL)).ge.trans
          ((card_le_card hsplit).trans (card_union_le _ _))
        have hTcard := hMj_fan.2.2.2.2.2.1
        exact card_pos.mp (by omega)
      have hR0_le : R₀.card ≤ Δ - 1 - a_of j := by
        have h1 : R₀.card ≤ (L j \ M_of j).card := card_le_card (filter_subset _ _)
        have h2 := card_sdiff_add_card_eq_card hMj_sub
        have h3 := (tke_clean_card_bounds hC hj1 (by omega)).1
        have h4 := hMj_fan.2.2.2.1
        dsimp only [a_of]; omega
      have hR0_reach : ∀ w ∈ R₀, ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) w m l := by
        have hbad_emp : R₀.filter (fun w => ¬ ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) w m l) = ∅ := by
          by_contra hne
          set Bad := R₀.filter (fun w => ¬ ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) w m l)
          have hBadV : Bad ⊆ V := ((filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)).trans
            (hC.sub j hj1 (by omega))
          obtain ⟨s0, hs0B, hs0sink⟩ := exists_sink (free.mono_set hBadV)
            (nonempty_iff_ne_empty.mpr hne) (by have : Bad.card ≤ R₀.card := card_le_card (filter_subset _ R₀); omega)
          obtain ⟨hs0R0, hs0No⟩ := mem_filter.mp hs0B
          obtain ⟨u, hu⟩ := hR0_step s0 hs0R0
          obtain ⟨huRM, hs0u⟩ := mem_outN.mp hu
          rcases mem_union.mp huRM with huR0 | huM
          · by_cases huB : u ∈ Bad
            · exact hs0sink u huB hs0u
            · have huYes : ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) u m l := by
                by_contra hno; exact huB (mem_filter.mpr ⟨huR0, hno⟩)
              obtain ⟨l, hl1, m, hmM, wk⟩ := huYes
              exact hs0No ⟨l + 1, by omega, m, hmM, .step (mem_union_left _ huR0) hs0u wk⟩
          · exact hs0No ⟨1, le_rfl, u, huM, .step (mem_union_right _ huM) hs0u (.refl u)⟩
        intro w hw
        by_contra hno
        have : w ∈ R₀.filter (fun u => ¬ ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) u m l) :=
          mem_filter.mpr ⟨hw, hno⟩
        rw [hbad_emp] at this; exact notMem_empty w this
      let d₀ : ℕ → ℕ := fun w => if hw : w ∈ R₀ then Nat.find (hR0_reach w hw) else 0
      obtain ⟨hd0_le, hd0_sum⟩ := acyclic_reach_dist_sum_le R₀.card R₀ rfl hR0_dj hR0_reach d₀
        (fun w hw => by
          have hsp := Nat.find_spec (hR0_reach w hw)
          refine ⟨by dsimp only [d₀]; rw [dite_eq_left hw]; exact hsp.1,
            by dsimp only [d₀]; rw [dite_eq_left hw]; exact hsp.2,
            fun l hl1 hlt m hmM wk => ?_⟩
          dsimp only [d₀] at hlt; rw [dite_eq_left hw] at hlt
          exact Nat.find_min (hR0_reach w hw) hlt ⟨hl1, m, hmM, wk⟩)
      have hgap_R0 : ∀ z ∈ T1 j ∩ R₀,
          2 / (rR - 1) - tentEvenG D V q Δ a z ≤
            ((2 * d₀ z + Δ + 2 : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)) := by
        intro z hz
        obtain ⟨hzT1, hzR0⟩ := mem_inter.mp hz
        obtain ⟨hzSD, hzB⟩ := mem_inter.mp hzT1
        obtain ⟨hzL, hzNotF⟩ := mem_sdiff.mp hzSD
        have hzNotM : z ∉ M_of j := (mem_sdiff.mp (mem_filter.mp hzR0).1).2
        have hsp := Nat.find_spec (hR0_reach z hzR0)
        have hd0_eq : d₀ z = Nat.find (hR0_reach z hzR0) := by dsimp only [d₀]; rw [dite_eq_left hzR0]
        obtain ⟨m₀, hm0M, wk0⟩ := hsp.2
        have hRMV : R₀ ∪ M_of j ⊆ V := union_subset
          (((filter_subset _ _).trans sdiff_subset).trans (hC.sub j hj1 (by omega))) hMj_fan.1
        have hkd_le : d₀ z ≤ Δ - 1 - a_of j := (hd0_le z hzR0).trans hR0_le
        have hd0_ge1 : 1 ≤ d₀ z := by rw [hd0_eq]; exact hsp.1
        exact tentEven_type1_z_gap hq hreg hlen1 hlen_a free reg hC hj1 hj_lt_jc hjc_b'
          (fun i hi1 hij => hInvs i hi1 (by omega))
          hMj_sub hMj_fan hMc_sub hMc_fan
          (fun i hi1 hij => hB_sub i (by omega) hij) hB_jc
          (fun i hi1 hij => hY_le_all i (by omega) hij)
          (fun i hi1 hij => hB_step i (by omega) hij)
          hzL hzNotM hzB hzNotF hm0M hd0_ge1 (by omega)
          (by rw [hd0_eq]; exact wk0.mono hRMV)
          (by dsimp only [a_of, len', s_late] at hact hkd_le hjc_b' ⊢; omega)
      by_cases hyIn : ∃ yStar, yOpt = some yStar ∧ yStar ∈ T1 j
      · obtain ⟨yStar, hyEq, hyT1⟩ := hyIn
        have hT1_eq : T1 j = insert yStar (T1 j ∩ R₀) := by
          ext z; simp only [mem_insert, mem_inter]
          constructor
          · intro hz
            by_cases hzy : z = yStar
            · exact Or.inl hzy
            · right; refine ⟨hz, mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,
                fun hm => (mem_sdiff.mp (mem_inter.mp hz).1).2 (mem_parabolicFanN hMj_fan hm)⟩,
                fun y' hy' => by rw [hyEq] at hy'; cases hy'; exact hzy⟩⟩
          · rintro (rfl | ⟨hz, _⟩) <;> assumption
        have hyNotR0 : yStar ∉ T1 j ∩ R₀ := fun h =>
          (mem_filter.mp (mem_inter.mp h).2).2 yStar hyEq rfl
        have hR0_le2 : R₀.card ≤ Δ - 2 := by
          have hySD : yStar ∈ L j \ M_of j := mem_sdiff.mpr
            ⟨(mem_sdiff.mp (mem_inter.mp hyT1).1).1,
              fun hm => (mem_sdiff.mp (mem_inter.mp hyT1).1).2 (mem_parabolicFanN hMj_fan hm)⟩
          have hsubE : R₀ ⊆ (L j \ M_of j).erase yStar := fun w hw =>
            mem_erase.mpr ⟨(mem_filter.mp hw).2 yStar hyEq, (mem_filter.mp hw).1⟩
          have hc1 := card_le_card hsubE
          rw [card_erase_of_mem hySD] at hc1
          have h2 := card_sdiff_add_card_eq_card hMj_sub
          have h3 := (tke_clean_card_bounds hC hj1 (by omega)).1
          have h4 := hMj_fan.2.2.2.1
          omega
        obtain ⟨hj2, _, hy_fwd, hbi⟩ := hT0_ystar yStar hyEq
        have hyL : yStar ∈ L j := (hySpec yStar hyEq).1
        have hyNotF : yStar ∉ F_full := (mem_sdiff.mp (mem_inter.mp hyT1).1).2
        have hgap_y := tentEven_type1_ystar_gap hq hreg hlen_a free reg hC hj2 (by omega)
          hMj_sub hMj_fan hyL hyNotF hy_fwd hbi
        have hsum_nat : 3 * Δ + ∑ z ∈ R₀, (2 * d₀ z + Δ + 2) ≤ (2 * Δ + 2) * (Δ - 1) := by
          have h1 : ∑ z ∈ R₀, (2 * d₀ z + Δ + 2) = 2 * (∑ z ∈ R₀, d₀ z) + R₀.card * (Δ + 2) := by
            have hpt : ∀ z ∈ R₀, 2 * d₀ z + Δ + 2 = 2 * d₀ z + (Δ + 2) := fun _ _ => by omega
            rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
          rw [h1]
          have h2 : R₀.card * (R₀.card + 1) ≤ (Δ - 2) * (Δ - 1) := Nat.mul_le_mul hR0_le2 (by omega)
          have h3 : R₀.card * (Δ + 2) ≤ (Δ - 2) * (Δ + 2) := Nat.mul_le_mul_right _ hR0_le2
          have h4 : 3 * Δ + (Δ - 2) * (Δ - 1) + (Δ - 2) * (Δ + 2) = (2 * Δ + 2) * (Δ - 1) := by
            zify [show 1 ≤ Δ by omega, show 2 ≤ Δ by omega]; ring
          omega
        rw [hT1_eq, sum_insert hyNotR0]
        have hsum_R0 : ∑ z ∈ T1 j ∩ R₀, (2 / (rR - 1) - tentEvenG D V q Δ a z) ≤
            ((∑ z ∈ R₀, (2 * d₀ z + Δ + 2) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)) := by
          calc ∑ z ∈ T1 j ∩ R₀, (2 / (rR - 1) - tentEvenG D V q Δ a z)
              ≤ ∑ z ∈ T1 j ∩ R₀, ((2 * d₀ z + Δ + 2 : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)) := sum_le_sum hgap_R0
            _ = (∑ z ∈ T1 j ∩ R₀, ((2 * d₀ z + Δ + 2 : ℕ) : ℝ)) / ((b : ℝ) * (rR - 1)) := (sum_div _ _ _).symm
            _ ≤ (∑ z ∈ R₀, ((2 * d₀ z + Δ + 2 : ℕ) : ℝ)) / ((b : ℝ) * (rR - 1)) :=
                div_le_div_of_nonneg_right
                  (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => Nat.cast_nonneg _)
                  (by positivity)
            _ = ((∑ z ∈ R₀, (2 * d₀ z + Δ + 2) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)) := by rw [Nat.cast_sum]
        have htot_R : ((3 * Δ + ∑ z ∈ R₀, (2 * d₀ z + Δ + 2) : ℕ) : ℝ) ≤
            (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
        have hdiv := div_le_div_of_nonneg_right htot_R (by positivity : (0 : ℝ) ≤ (b : ℝ) * (rR - 1))
        rw [Nat.cast_add, add_div] at hdiv
        linarith only [hgap_y, hsum_R0, hdiv]
      · have hT1_sub_R0 : T1 j ⊆ R₀ := fun z hz => by
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,
            fun hm => (mem_sdiff.mp (mem_inter.mp hz).1).2 (mem_parabolicFanN hMj_fan hm)⟩,
            fun y' hy' heq => hyIn ⟨y', hy', heq ▸ hz⟩⟩
        have hT1_eq : T1 j ∩ R₀ = T1 j := inter_eq_left.mpr hT1_sub_R0
        have hsum_nat : ∑ z ∈ R₀, (2 * d₀ z + Δ + 2) ≤ (2 * Δ + 2) * (Δ - 1) := by
          have h1 : ∑ z ∈ R₀, (2 * d₀ z + Δ + 2) = 2 * (∑ z ∈ R₀, d₀ z) + R₀.card * (Δ + 2) := by
            have hpt : ∀ z ∈ R₀, 2 * d₀ z + Δ + 2 = 2 * d₀ z + (Δ + 2) := fun _ _ => by omega
            rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
          rw [h1]
          have hR0_le1 : R₀.card ≤ Δ - 1 := by omega
          have h2 : R₀.card * (R₀.card + 1) ≤ (Δ - 1) * Δ := Nat.mul_le_mul hR0_le1 (by omega)
          have h3 : R₀.card * (Δ + 2) ≤ (Δ - 1) * (Δ + 2) := Nat.mul_le_mul_right _ hR0_le1
          have h4 : (Δ - 1) * Δ + (Δ - 1) * (Δ + 2) = (2 * Δ + 2) * (Δ - 1) := by
            zify [show 1 ≤ Δ by omega]; ring
          omega
        calc ∑ z ∈ T1 j, (2 / (rR - 1) - tentEvenG D V q Δ a z)
            ≤ ∑ z ∈ T1 j, ((2 * d₀ z + Δ + 2 : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)) :=
              sum_le_sum fun z hz => hgap_R0 z (by rw [hT1_eq]; exact hz)
          _ = (∑ z ∈ T1 j, ((2 * d₀ z + Δ + 2 : ℕ) : ℝ)) / ((b : ℝ) * (rR - 1)) := (sum_div _ _ _).symm
          _ ≤ (∑ z ∈ R₀, ((2 * d₀ z + Δ + 2 : ℕ) : ℝ)) / ((b : ℝ) * (rR - 1)) :=
              div_le_div_of_nonneg_right
                (sum_le_sum_of_subset_of_nonneg hT1_sub_R0 fun _ _ _ => Nat.cast_nonneg _) (by positivity)
          _ ≤ (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)) := by
              have hR : (∑ z ∈ R₀, ((2 * d₀ z + Δ + 2 : ℕ) : ℝ)) ≤ (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) := by
                have : ((∑ z ∈ R₀, (2 * d₀ z + Δ + 2) : ℕ) : ℝ) ≤ (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) := by
                  exact_mod_cast hsum_nat
                rw [Nat.cast_sum] at this; exact this
              exact div_le_div_of_nonneg_right hR (by positivity)
    set S_T1 := (D_act.erase j_c).biUnion T1
    have hT1_dj : Set.PairwiseDisjoint (D_act.erase j_c : Set ℕ) T1 := fun i hi j hj hne => by
      have hiI := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hi)).1).1).1
      have hjI := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hj)).1).1).1
      exact (hC.disj i j hiI.1 (by omega) hjI.1 (by omega) hne).mono
        (inter_subset_left.trans sdiff_subset) (inter_subset_left.trans sdiff_subset)
    have hT1_sub_miss : S_T1 ⊆ missSet := biUnion_subset.mpr fun j hj => by
      have hjA : j ∈ D_all := (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hj)).1).1
      exact inter_subset_left.trans (subset_biUnion_of_mem (fun k => L k \ F_full) hjA)
    have hT1_sum_le : ∑ z ∈ S_T1, tentEvenG D V q Δ a z ≤ ∑ z ∈ missSet, tentEvenG D V q Δ a z :=
      sum_le_sum_of_subset_of_nonneg hT1_sub_miss fun z _ _ => tentEvenG_nonneg hr2
    have hDact_card : (D_act.erase j_c).card ≤ b := by
      have hsub : D_act.erase j_c ⊆ Icc 1 len := fun j hj =>
        (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hj)).1).1).1
      have hc := card_le_card hsub; rw [Nat.card_Icc] at hc; omega
    have hT1_gap : (2 / (rR - 1)) * (S_T1.card : ℝ) - ∑ z ∈ missSet, tentEvenG D V q Δ a z ≤
        (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
      have hsum_T1 : (2 / (rR - 1)) * (S_T1.card : ℝ) - ∑ z ∈ S_T1, tentEvenG D V q Δ a z =
          ∑ j ∈ D_act.erase j_c, ∑ z ∈ T1 j, (2 / (rR - 1) - tentEvenG D V q Δ a z) := by
        rw [← sum_biUnion hT1_dj, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
      have hle1 : ∑ j ∈ D_act.erase j_c, ∑ z ∈ T1 j, (2 / (rR - 1) - tentEvenG D V q Δ a z) ≤
          ((D_act.erase j_c).card : ℝ) * ((((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1))) := by
        calc _ ≤ ∑ _j ∈ D_act.erase j_c,
                ((((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1))) := sum_le_sum hT1_per_layer
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      have hle2 : ((D_act.erase j_c).card : ℝ) * ((((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1))) ≤
          (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
        have h1 : ((D_act.erase j_c).card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hDact_card
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
          (0 : ℝ) ≤ (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1)))
        have h3 : (b : ℝ) * ((((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / ((b : ℝ) * (rR - 1))) =
            (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by field_simp [hb_pos.ne', hr1_pos.ne']
        linarith only [h2, h3]
      linarith only [hsum_T1, hle1, hle2, hT1_sum_le]
    -- 4. Cover `missSet` by `Late ∪ Early ∪ S_T2 ∪ S_T1` and combine:
    have hmiss_cov : missSet ⊆ (D_late.biUnion (fun j => L j \ F_full) ∪
        D_early.biUnion (fun j => L j \ F_full)) ∪ (S_T2 ∪ S_T1) := by
      intro z hz
      obtain ⟨j, hjA, hzj⟩ := mem_biUnion.mp hz
      by_cases hjb : len' < j
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hjA, hjb⟩, hzj⟩))
      · have hjM : j ∈ D_main := mem_filter.mpr ⟨hjA, by omega⟩
        by_cases hje : s_late + j < Δ + a_of j
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hjM, hje⟩, hzj⟩))
        · have hjAct : j ∈ D_act := mem_filter.mpr ⟨hjM, by omega⟩
          by_cases hzB : z ∈ B j
          · by_cases hj_eq : j = j_c
            · exfalso; have : z ∈ T1 j_c := mem_inter.mpr ⟨hj_eq ▸ hzj, hj_eq ▸ hzB⟩
              rw [hT1_jc_emp] at this; exact notMem_empty z this
            · exact mem_union_right _ (mem_union_right _
                (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj_eq, hjAct⟩, mem_inter.mpr ⟨hzj, hzB⟩⟩))
          · exact mem_union_right _ (mem_union_left _
              (mem_biUnion.mpr ⟨j, hjAct, mem_inter.mpr ⟨hzj, mem_sdiff.mpr ⟨(mem_sdiff.mp hzj).1, hzB⟩⟩⟩))
    have hmiss_card_le : missSet.card ≤
        ((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card) + S_T2.card + S_T1.card := by
      have h1 := (card_le_card hmiss_cov).trans (card_union_le _ _)
      have h2 := card_union_le (D_late.biUnion (fun j => L j \ F_full))
        (D_early.biUnion (fun j => L j \ F_full))
      have h3 := card_union_le S_T2 S_T1
      omega
    have hmiss_R : (missSet.card : ℝ) ≤
        (((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ) + (S_T1.card : ℝ) := by
      exact_mod_cast hmiss_card_le
    have hpart12_nat : 2 * (((D_late.biUnion (fun j => L j \ F_full)).card +
        (D_early.biUnion (fun j => L j \ F_full)).card) + S_T2.card) ≤ (6 * Δ - 4) * (Δ - 1) := by
      have hid : (3 * Δ - 4) * (Δ - 1) + 3 * Δ * (Δ - 1) = (6 * Δ - 4) * (Δ - 1) := by
        zify [show 1 ≤ Δ by omega, show 4 ≤ 3 * Δ by omega, show 4 ≤ 6 * Δ by omega]; ring
      omega
    have hpart12_R : (2 / (rR - 1)) *
        ((((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) ≤
        (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
      have hnum : (2 : ℝ) * ((((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) ≤
          (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) := by
        have hcast : ((2 * (((D_late.biUnion (fun j => L j \ F_full)).card +
            (D_early.biUnion (fun j => L j \ F_full)).card) + S_T2.card) : ℕ) : ℝ) ≤
            (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hpart12_nat
        push_cast at hcast ⊢; linarith only [hcast]
      have hdiv := div_le_div_of_nonneg_right hnum hr1_pos.le
      have hlhs : (2 / (rR - 1)) *
          ((((D_late.biUnion (fun j => L j \ F_full)).card +
            (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) =
          2 * ((((D_late.biUnion (fun j => L j \ F_full)).card +
            (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) / (rR - 1) := by ring
      linarith only [hdiv, hlhs]
    have hmul_miss := mul_le_mul_of_nonneg_left hmiss_R (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
    have hcomb_num : (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) + (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) =
        (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) := by
      have hnat : (6 * Δ - 4) * (Δ - 1) + (2 * Δ + 2) * (Δ - 1) = (8 * Δ - 2) * (Δ - 1) := by
        zify [show 1 ≤ Δ by omega, show 4 ≤ 6 * Δ by omega, show 2 ≤ 8 * Δ by omega]; ring
      exact_mod_cast hnat
    have hadd_div : (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) +
        (((2 * Δ + 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) =
        (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by rw [← add_div, hcomb_num]
    linarith only [hmul_miss, hpart12_R, hT1_gap, hadd_div]

/-- At ANY drop-base layer `j`, `((q + Δ - 1 : ℕ) : ℝ) - |L j ∩ F_full| ≤ Δ - 2`
regardless of `(L j).card`. -/
private theorem tentEven_drop_shortage_le {D : CH.Digraph} {V : Finset ℕ} {q Δ j : ℕ}
    {L : ℕ → Finset ℕ} (hΔ2 : 2 ≤ Δ)
    (hfan : HasMinFanDelta D V q Δ (L j) (L (j + 1))) :
    (((q + Δ - 1 : ℕ) : ℝ) - ((L j ∩ parabolicFanN D V q Δ).card : ℝ)) ≤ ((Δ - 2 : ℕ) : ℝ) := by
  obtain ⟨N', hN'L, hN'fan⟩ := hfan
  have hsub : N' ⊆ L j ∩ parabolicFanN D V q Δ := fun w hw =>
    mem_inter.mpr ⟨hN'L hw, mem_parabolicFanN hN'fan hw⟩
  have hc : q + 1 ≤ (L j ∩ parabolicFanN D V q Δ).card := hN'fan.2.2.2.1.trans (card_le_card hsub)
  have hnat : q + Δ - 1 ≤ (L j ∩ parabolicFanN D V q Δ).card + (Δ - 2) := by omega
  have hR : ((q + Δ - 1 : ℕ) : ℝ) ≤ ((L j ∩ parabolicFanN D V q Δ).card : ℝ) + ((Δ - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith only [hR]

/-- **Per-Layer Non-Drop Profit (`≥ 5` Scaled):**
At ANY non-drop layer `j ∈ Icc 1 a` that belongs to `TypeN`, `TypeD` (with `|L j| ≤ q + 3 * Δ`,
`|L (j + 1)| = r - 1`, and `TentHasClosedSinkSCC D V (L j) (L (j + 1))`), or `TypeSF` (`IsSuperFanPlus`),
the combined direct tilt on `L j ∩ F_full` plus donation on `L j \ F_full` is at least `5` (scaled by `3`)! -/
private theorem tentEven_nonDrop_profit {D : CH.Digraph} {V : Finset ℕ} {q Δ a j : ℕ}
    {L : ℕ → Finset ℕ}
    (hq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hLjV : L j ⊆ V) (hLj1V : L (j + 1) ⊆ V) (hdj_jj1 : Disjoint (L j) (L (j + 1)))
    (_hnotDrop : ¬ HasMinFanDelta D V q Δ (L j) (L (j + 1)))
    (hbad :
      q ≤ (L j ∩ parabolicFanN D V q Δ).card ∨
      ((L j).card ≤ q + 3 * Δ ∧ (L (j + 1)).card = q + Δ - 1 ∧
        TentHasClosedSinkSCC D V (L j) (L (j + 1))) ∨
      (∃ y ∈ L (j + 1), IsSuperFanPlus D V q Δ (insert y (L j)) ((L (j + 1)).erase y))) :
    let F_full := parabolicFanN D V q Δ
    let rR : ℝ := ((q + Δ : ℕ) : ℝ)
    (5 : ℝ) ≤ 3 * (2 / (rR - 1)) * ((L j ∩ F_full).card : ℝ) +
      3 * ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z := by
  classical
  intro F_full rR
  obtain ⟨hΔ3, hq304, h50Δ, _, _, _, _⟩ := dipKillRegime_basic hreg
  have hr2 : 2 ≤ q + Δ := by omega
  have hr1_pos : (0 : ℝ) < rR - 1 := by
    have : (1 : ℝ) < rR := by dsimp only [rR]; exact_mod_cast (show 1 < q + Δ by omega)
    linarith only [this]
  have hsum_nn : 0 ≤ ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z :=
    sum_nonneg fun z _ => tentEvenG_nonneg hr2
  have h5_num : (5 : ℝ) ≤ 3 * (19 / 20 : ℝ) * (2 / (rR - 1)) * ((q - 3 * Δ : ℕ) : ℝ) := by
    have hqR : (304 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq304
    have hDR : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ3
    have h50R : 50 * (Δ : ℝ) ≤ (q : ℝ) := by exact_mod_cast h50Δ
    have hsub : ((q - 3 * Δ : ℕ) : ℝ) = (q : ℝ) - 3 * (Δ : ℝ) := by
      rw [Nat.cast_sub (by omega : 3 * Δ ≤ q)]; push_cast; ring
    have hr_eq : rR - 1 = (q : ℝ) + (Δ : ℝ) - 1 := by dsimp only [rR]; push_cast; ring
    rw [hsub, show 3 * (19 / 20 : ℝ) * (2 / (rR - 1)) * ((q : ℝ) - 3 * (Δ : ℝ)) =
      (57 * ((q : ℝ) - 3 * (Δ : ℝ))) / (10 * (rR - 1)) by field_simp [hr1_pos.ne']; ring,
      le_div_iff₀ (by positivity)]
    rw [hr_eq]; linarith only [hqR, hDR, h50R]
  -- Helper: any `S ⊆ L j` with `q - 3 * Δ ≤ S.card` where every `w ∈ S \ F_full` has
  -- `(19/20) * (2/(rR-1)) ≤ tentEvenG w` gives `≥ 5`:
  have hfrom_S : ∀ S ⊆ L j, q - 3 * Δ ≤ S.card →
      (∀ w ∈ S, w ∉ F_full → (19 / 20 : ℝ) * (2 / (rR - 1)) ≤ tentEvenG D V q Δ a w) →
      (5 : ℝ) ≤ 3 * (2 / (rR - 1)) * ((L j ∩ F_full).card : ℝ) +
        3 * ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z := by
    intro S hSL hScard hSg
    have hSF_le : (S ∩ F_full).card ≤ (L j ∩ F_full).card :=
      card_le_card (inter_subset_inter hSL Subset.rfl)
    have hSD_sub : S \ F_full ⊆ L j \ F_full := sdiff_subset_sdiff hSL Subset.rfl
    have h1 : 3 * (19 / 20 : ℝ) * (2 / (rR - 1)) * ((S ∩ F_full).card : ℝ) ≤
        3 * (2 / (rR - 1)) * ((L j ∩ F_full).card : ℝ) := by
      have hcast : ((S ∩ F_full).card : ℝ) ≤ ((L j ∩ F_full).card : ℝ) := by exact_mod_cast hSF_le
      have hpos : (0 : ℝ) ≤ 2 / (rR - 1) := by positivity
      nlinarith only [hcast, hpos]
    have h2 : 3 * (19 / 20 : ℝ) * (2 / (rR - 1)) * ((S \ F_full).card : ℝ) ≤
        3 * ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z := by
      have hs1 : ∑ _w ∈ S \ F_full, (19 / 20 : ℝ) * (2 / (rR - 1)) ≤
          ∑ w ∈ S \ F_full, tentEvenG D V q Δ a w :=
        sum_le_sum fun w hw => hSg w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
      rw [sum_const, nsmul_eq_mul] at hs1
      have hs2 : ∑ w ∈ S \ F_full, tentEvenG D V q Δ a w ≤
          ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z :=
        sum_le_sum_of_subset_of_nonneg hSD_sub fun z _ _ => tentEvenG_nonneg hr2
      linarith only [hs1, hs2]
    have hsplit : (S ∩ F_full).card + (S \ F_full).card = S.card := by
      have hdj : Disjoint (S ∩ F_full) (S \ F_full) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have hun : (S ∩ F_full) ∪ (S \ F_full) = S := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      rw [← card_union_of_disjoint hdj, hun]
    have hSR : ((q - 3 * Δ : ℕ) : ℝ) ≤ ((S ∩ F_full).card : ℝ) + ((S \ F_full).card : ℝ) := by
      exact_mod_cast (show q - 3 * Δ ≤ (S ∩ F_full).card + (S \ F_full).card by omega)
    have h3 : 3 * (19 / 20 : ℝ) * (2 / (rR - 1)) * ((q - 3 * Δ : ℕ) : ℝ) ≤
        3 * (19 / 20 : ℝ) * (2 / (rR - 1)) * ((S ∩ F_full).card : ℝ) +
        3 * (19 / 20 : ℝ) * (2 / (rR - 1)) * ((S \ F_full).card : ℝ) := by
      have hpos : (0 : ℝ) ≤ 3 * (19 / 20 : ℝ) * (2 / (rR - 1)) := by positivity
      nlinarith only [hSR, hpos]
    linarith only [h5_num, h1, h2, h3]
  rcases hbad with hTypeN | ⟨hLj_le, hLj1_card, hSCC⟩ | ⟨y, hyLj1, hSF⟩
  · -- TypeN: direct tilt alone gives `≥ 5`:
    have hqR : ((q - 3 * Δ : ℕ) : ℝ) ≤ ((L j ∩ F_full).card : ℝ) := by
      dsimp only [F_full] at hTypeN ⊢
      exact_mod_cast (show q - 3 * Δ ≤ (L j ∩ parabolicFanN D V q Δ).card by omega)
    have hpos : (0 : ℝ) ≤ 2 / (rR - 1) := by positivity
    nlinarith only [h5_num, hqR, hpos, hsum_nn]
  · -- TypeD: minimal closed sink SCC `K ⊆ L j`:
    obtain ⟨K, hKL, _, hKge, hKsc, hKcl, _⟩ := tke_extract_minimal_SCC (by omega) free reg
      hLjV hLj1V hdj_jj1 hLj1_card hSCC
    have hKle : K.card ≤ q + 3 * Δ := (card_le_card hKL).trans hLj_le
    obtain ⟨_, hV1_ge, _, _⟩ := tke_closedSinkSCC_struct (by omega) (by omega) (by omega)
      free reg (hKL.trans hLjV) hLj1V (hdj_jj1.mono_left hKL) hKge hKle hLj1_card hKsc hKcl
    set V1 := K.filter (fun w => (outN D K w).card = 1)
    exact hfrom_S V1 ((filter_subset _ K).trans hKL) (by omega) fun w hw hwNotF =>
      tentEven_closedSinkSCC_V1_g_ge hq hreg free reg (hKL.trans hLjV) hLj1V
        (hdj_jj1.mono_left hKL) hKge hKle hLj1_card hKsc hKcl
        (mem_filter.mp hw).1 (mem_filter.mp hw).2 hwNotF
  · -- TypeSF: `IsSuperFanPlus D V q Δ (insert y (L j)) ((L (j + 1)).erase y)`:
    set C' := insert y (L j)
    set T₀ := (L (j + 1)).erase y
    have hCge : q + 1 ≤ C'.card := by have := hSF.2.2.2.1; omega
    have hCle : C'.card ≤ q + 3 * Δ := by have := hSF.2.2.2.1; omega
    obtain ⟨_, hV1_ge, _, _⟩ := tke_closedSinkSCC_struct (by omega) (by omega) (by omega)
      free reg hSF.1 hSF.2.1 hSF.2.2.1 hCge hCle hSF.2.2.2.2.1 hSF.2.2.2.2.2.1 hSF.2.2.2.2.2.2
    set V1 := C'.filter (fun w => (outN D C' w).card = 1)
    set S := V1.erase y
    have hSL : S ⊆ L j := fun w hw => by
      have hne : w ≠ y := (mem_erase.mp hw).1
      have hwC : w ∈ insert y (L j) := (mem_filter.mp (mem_of_mem_erase hw)).1
      exact (mem_insert.mp hwC).resolve_left hne
    have hScard : q - 3 * Δ ≤ S.card := by
      have h1 : V1.card - 1 ≤ S.card := pred_card_le_card_erase
      have h2 := hSF.2.2.2.1
      omega
    exact hfrom_S S hSL hScard fun w hw hwNotF => by
      have hwV1 := mem_of_mem_erase hw
      exact tentEven_closedSinkSCC_V1_g_ge hq hreg free reg hSF.1 hSF.2.1 hSF.2.2.1
        hCge hCle hSF.2.2.2.2.1 hSF.2.2.2.2.2.1 hSF.2.2.2.2.2.2
        (mem_filter.mp hwV1).1 (mem_filter.mp hwV1).2 hwNotF

open Classical in
set_option maxHeartbeats 1200000 in
/-- **Cut-Partition Unpaid-Miss Bound on `Icc 1 hi` (`hi ≤ a + 1 - (Δ + 1) / 2`):**
Induction peeling off the last cut `c_last ∈ Cuts ∩ Icc 1 hi` using `strong_dropBase_firewall`
+ `tentEven_clean_unpaid_miss_le`. Returns an unscaled bound over `D_all ∩ Icc 1 hi`! -/
private theorem tentEven_cut_partition_bill {D : CH.Digraph} {V : Finset ℕ}
    {q Δ a shift : ℕ} {L : ℕ → Finset ℕ} {Cuts : Finset ℕ}
    (hq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hshift : shift ≤ Δ)
    (hsub : ∀ i, 1 ≤ i → i ≤ a + 2 → L i ⊆ V)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ a + 2 → 1 ≤ j → j ≤ a + 2 → i ≠ j → Disjoint (L i) (L j))
    (hstep : ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ x ∈ L i, outN D V x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hparent : ∀ i, 2 ≤ i → i ≤ a + 2 → ∀ x ∈ L i, ∃ p ∈ L (i - 1), D p x = true)
    (hL1 : (L 1).card = q + Δ - shift)
    (hnoDeep : ∀ i, 2 ≤ i → i ≤ a + 2 → q + Δ - 1 ≤ (L i).card)
    (hE_all : ∀ s, 1 ≤ s → s ≤ a + 2 →
      ((Icc 1 s).biUnion L).card ≤ (q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s + 2 * Δ)
    (hCuts_clean : ∀ j, 1 ≤ j → j ≤ a → j ∉ Cuts →
      (¬ HasMinFanDelta D V q Δ (L j) (L (j + 1)) → (L (j + 1)).card = q + Δ ∧
        (L j ∩ parabolicFanN D V q Δ).card < q) ∧
      (∀ y ∈ L (j + 1), ¬ IsSuperFanPlus D V q Δ (insert y (L j)) ((L (j + 1)).erase y)))
    (hCuts_card : ∀ j, 2 ≤ j → j ≤ a → j - 1 ∉ Cuts → (L j).card ≤ q + Δ) :
    ∀ hi, hi ≤ a + 1 - (Δ + 1) / 2 →
      let F_full := parabolicFanN D V q Δ
      let rR : ℝ := ((q + Δ : ℕ) : ℝ)
      let extra_int : ℕ := if shift = 0 then 0 else shift - 1
      let Dhi := (Icc 1 hi).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
      ∑ j ∈ Dhi, ((2 / (rR - 1)) * (((q + Δ - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z) -
        (2 / (rR - 1)) * (extra_int : ℝ) ≤
        ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
  classical
  obtain ⟨hΔ3, hq304, h50Δ, hq65, _, h25Δ, _⟩ := dipKillRegime_basic hreg
  set r := q + Δ
  set F_full := parabolicFanN D V q Δ
  set rR : ℝ := (r : ℝ)
  set extra_int : ℕ := if shift = 0 then 0 else shift - 1
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hr1_pos : (0 : ℝ) < rR - 1 := by
    have : (1 : ℝ) < rR := by dsimp only [rR, r]; exact_mod_cast (show 1 < q + Δ by omega)
    linarith only [this]
  let term : ℕ → ℝ := fun j =>
    (2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
      ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z
  have hterm_single : ∀ j, HasMinFanDelta D V q Δ (L j) (L (j + 1)) →
      term j ≤ (2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1) := by
    intro j hfan
    dsimp only [term]
    have hsh := tentEven_drop_shortage_le (by omega) hfan
    have hnn : 0 ≤ ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z :=
      sum_nonneg fun z _ => tentEvenG_nonneg hr2
    have hmul := mul_le_mul_of_nonneg_left hsh (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
    have hrew : 2 / (rR - 1) * ((Δ - 2 : ℕ) : ℝ) = 2 * ((Δ - 2 : ℕ) : ℝ) / (rR - 1) := by ring
    linarith only [hmul, hnn, hrew]
  -- Strong induction on `hi`:
  intro hi
  induction hi using Nat.strong_induction_on with
  | h hi ih =>
    intro hhi_top
    dsimp only
    change ∑ j ∈ (Icc 1 hi).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1))), term j -
        (2 / (rR - 1)) * (extra_int : ℝ) ≤ _
    set Dhi := (Icc 1 hi).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
    by_cases hhi0 : hi = 0
    · subst hhi0
      have hDemp : Dhi = ∅ := by dsimp only [Dhi]; simp
      have hCemp : Cuts ∩ Icc 1 0 = ∅ := by simp
      rw [hDemp, hCemp, sum_empty, card_empty]
      have h1 : 0 ≤ (2 / (rR - 1)) * (extra_int : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ ((((8 * Δ - 2) + 0 * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by positivity
      linarith only [h1, h2]
    · have hhi1 : 1 ≤ hi := by omega
      by_cases hCemp : Cuts ∩ Icc 1 hi = ∅
      · -- Base: `Icc 1 hi` is 100% clean!
        have hnotC : ∀ j, 1 ≤ j → j ≤ hi → j ∉ Cuts := fun j hj1 hjh hjC => by
          have : j ∈ Cuts ∩ Icc 1 hi := mem_inter.mpr ⟨hjC, mem_Icc.mpr ⟨hj1, hjh⟩⟩
          rw [hCemp] at this; exact notMem_empty j this
        have hC : IsCleanLayerSystem D V q Δ hi shift L :=
          { hshift := hshift
            sub := fun i hi1 hih => hsub i hi1 (by omega)
            disj := fun i j hi1 hih hj1 hjh hne => hdisj i j hi1 (by omega) hj1 (by omega) hne
            stepL := fun i hi1 hih x hx => hstep i hi1 (by omega) x hx
            parentL := fun i hi2 hih x hx => hparent i hi2 (by omega) x hx
            hL1 := hL1
            hDrop := fun i hi1 hih =>
              ⟨fun hf => by obtain ⟨_, _, hfan⟩ := hf; exact hfan.2.2.2.2.2.1,
               fun hnf => (hCuts_clean i hi1 (by omega) (hnotC i hi1 hih)).1 hnf |>.1⟩
            hnoNdf := fun i hi1 hih hnf => (hCuts_clean i hi1 (by omega) (hnotC i hi1 hih)).1 hnf |>.2
            hnoSuperFan := fun i hi2 hih y hy => by
              have h := (hCuts_clean (i - 1) (by omega) (by omega) (hnotC (i - 1) (by omega) (by omega))).2
              rw [show i - 1 + 1 = i by omega] at h; exact h y hy }
        have hcl := tentEven_clean_unpaid_miss_le hq hreg hhi1 (by omega) free reg hC
        dsimp only at hcl
        set missSet := Dhi.biUnion (fun j => L j \ F_full)
        have hdjM : Set.PairwiseDisjoint (Dhi : Set ℕ) (fun j => L j \ F_full) := fun i hi' j hj' hne =>
          (hdisj i j (mem_Icc.mp (mem_filter.mp hi').1).1 (by have := (mem_Icc.mp (mem_filter.mp hi').1).2; omega)
            (mem_Icc.mp (mem_filter.mp hj').1).1 (by have := (mem_Icc.mp (mem_filter.mp hj').1).2; omega) hne).mono
            sdiff_subset sdiff_subset
        have hcard_miss : (missSet.card : ℝ) = ∑ j ∈ Dhi, ((L j \ F_full).card : ℝ) := by
          rw [card_biUnion hdjM, Nat.cast_sum]
        have hsum_g : ∑ z ∈ missSet, tentEvenG D V q Δ a z =
            ∑ j ∈ Dhi, ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z := sum_biUnion hdjM
        have hpt_short : ∀ j ∈ Dhi,
            (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) ≤
              ((L j \ F_full).card : ℝ) + (if j = 1 then (extra_int : ℝ) else 0) := by
          intro j hjD
          have hsplit : (L j ∩ F_full).card + (L j \ F_full).card = (L j).card := by
            have hdj : Disjoint (L j ∩ F_full) (L j \ F_full) :=
              disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
            have hun : (L j ∩ F_full) ∪ (L j \ F_full) = L j := by
              ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
            rw [← card_union_of_disjoint hdj, hun]
          by_cases hj1 : j = 1
          · subst hj1; rw [ite_eq_left rfl]
            have hnat : r - 1 ≤ (L 1 ∩ F_full).card + (L 1 \ F_full).card + extra_int := by
              dsimp only [extra_int]; rw [hsplit, hL1]; split_ifs <;> omega
            have hR : ((r - 1 : ℕ) : ℝ) ≤ ((L 1 ∩ F_full).card : ℝ) + ((L 1 \ F_full).card : ℝ) + (extra_int : ℝ) := by
              exact_mod_cast hnat
            linarith only [hR]
          · rw [ite_eq_right hj1, add_zero]
            have hj2 : 2 ≤ j := by have := (mem_Icc.mp (mem_filter.mp hjD).1).1; omega
            have hge := hnoDeep j hj2 (by have := (mem_Icc.mp (mem_filter.mp hjD).1).2; omega)
            have hnat : r - 1 ≤ (L j ∩ F_full).card + (L j \ F_full).card := by rw [hsplit]; exact hge
            have hR : ((r - 1 : ℕ) : ℝ) ≤ ((L j ∩ F_full).card : ℝ) + ((L j \ F_full).card : ℝ) := by
              exact_mod_cast hnat
            linarith only [hR]
        have hsum_short : ∑ j ∈ Dhi, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) ≤
            (missSet.card : ℝ) + (extra_int : ℝ) := by
          have hs := sum_le_sum hpt_short
          rw [sum_add_distrib, ← hcard_miss] at hs
          have hite : ∑ j ∈ Dhi, (if j = 1 then (extra_int : ℝ) else 0) ≤ (extra_int : ℝ) := by
            rw [sum_ite_eq' Dhi 1]; split_ifs
            · exact le_rfl
            · exact Nat.cast_nonneg _
          linarith only [hs, hite]
        have hLHS_le : ∑ j ∈ Dhi, term j - (2 / (rR - 1)) * (extra_int : ℝ) ≤
            (2 / (rR - 1)) * (missSet.card : ℝ) - ∑ z ∈ missSet, tentEvenG D V q Δ a z := by
          have hexp : ∑ j ∈ Dhi, term j =
              (2 / (rR - 1)) * ∑ j ∈ Dhi, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
              ∑ j ∈ Dhi, ∑ z ∈ L j \ F_full, tentEvenG D V q Δ a z := by
            dsimp only [term]; rw [sum_sub_distrib, ← mul_sum]
          have hmul := mul_le_mul_of_nonneg_left hsum_short (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
          rw [hexp, ← hsum_g]; linarith only [hmul]
        rw [hCemp, card_empty, zero_mul, add_zero]
        exact hLHS_le.trans hcl
      · -- Inductive step: peel off `c_last := (Cuts ∩ Icc 1 hi).max'`!
        have hCne : (Cuts ∩ Icc 1 hi).Nonempty := nonempty_iff_ne_empty.mpr hCemp
        set c_last := (Cuts ∩ Icc 1 hi).max' hCne
        have hcl_mem : c_last ∈ Cuts ∩ Icc 1 hi := max'_mem _ hCne
        have hcl_C : c_last ∈ Cuts := (mem_inter.mp hcl_mem).1
        have hcl_I : 1 ≤ c_last ∧ c_last ≤ hi := mem_Icc.mp (mem_inter.mp hcl_mem).2
        have hcl_max : ∀ j ∈ Cuts ∩ Icc 1 hi, j ≤ c_last := fun j hj => le_max' _ j hj
        have hnotC_tail : ∀ j, c_last + 1 ≤ j → j ≤ hi → j ∉ Cuts := fun j hj1 hjh hjC => by
          have hle := hcl_max j (mem_inter.mpr ⟨hjC, mem_Icc.mpr ⟨by omega, hjh⟩⟩)
          omega
        -- Prefix IH on `c_last - 1`:
        have hIH := ih (c_last - 1) (by omega) (by omega)
        dsimp only at hIH
        have hC_card_eq : (Cuts ∩ Icc 1 (c_last - 1)).card + 1 = (Cuts ∩ Icc 1 hi).card := by
          have heq : Cuts ∩ Icc 1 hi = insert c_last (Cuts ∩ Icc 1 (c_last - 1)) := by
            ext j; simp only [mem_insert, mem_inter, mem_Icc]
            constructor
            · rintro ⟨hjC, hj1, hjh⟩
              have hle := hcl_max j (mem_inter.mpr ⟨hjC, mem_Icc.mpr ⟨hj1, hjh⟩⟩)
              by_cases hjeq : j = c_last
              · exact Or.inl hjeq
              · exact Or.inr ⟨hjC, hj1, by omega⟩
            · rintro (rfl | ⟨hjC, hj1, hjlt⟩)
              · exact ⟨hcl_C, hcl_I.1, hcl_I.2⟩
              · exact ⟨hjC, hj1, by omega⟩
          have hnot : c_last ∉ Cuts ∩ Icc 1 (c_last - 1) := fun h => by
            have := (mem_Icc.mp (mem_inter.mp h).2).2; omega
          rw [heq, card_insert_of_notMem hnot]
        -- Partition `Dhi = Dpref ⊔ Dtail` where `Dpref = Dhi ∩ Icc 1 (c_last - 1)` and `Dtail = Dhi ∩ Icc c_last hi`:
        set Dpref := (Icc 1 (c_last - 1)).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
        set Dtail := (Icc c_last hi).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
        have hD_split : Dhi = Dpref ∪ Dtail := by
          ext j; simp only [Dhi, Dpref, Dtail, mem_union, mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hfan⟩
            by_cases hlt : j < c_last
            · exact Or.inl ⟨⟨h1, by omega⟩, hfan⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hfan⟩
          · rintro (⟨⟨h1, h2⟩, hfan⟩ | ⟨⟨h1, h2⟩, hfan⟩)
            · exact ⟨⟨h1, by omega⟩, hfan⟩
            · exact ⟨⟨by omega, h2⟩, hfan⟩
        have hD_dj : Disjoint Dpref Dtail := disjoint_left.mpr fun j h1 h2 => by
          have := (mem_Icc.mp (mem_filter.mp h1).1).2
          have := (mem_Icc.mp (mem_filter.mp h2).1).1; omega
        -- Bound `∑ j ∈ Dtail, term j ≤ ((8 * Δ + 4) * (Δ - 1)) / (rR - 1)`!
        have hDtail_le : ∑ j ∈ Dtail, term j ≤ (((8 * Δ + 4) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
          set Dtail2 := (Icc (c_last + 2) hi).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
          set Dhead := Dtail \ Dtail2
          have hDhead_sub : Dhead ⊆ {c_last, c_last + 1} := fun j hj => by
            obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
            obtain ⟨hI, hfan⟩ := mem_filter.mp h1
            have hnot : ¬ (c_last + 2 ≤ j ∧ j ≤ hi) := fun h => h2 (mem_filter.mpr ⟨mem_Icc.mpr h, hfan⟩)
            simp only [mem_insert, mem_singleton]; have := mem_Icc.mp hI; omega
          have hDhead_card : Dhead.card ≤ 2 := (card_le_card hDhead_sub).trans (card_le_two)
          have hDhead_sum : ∑ j ∈ Dhead, term j ≤ (4 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1) := by
            have h1 : ∑ j ∈ Dhead, term j ≤ ∑ _j ∈ Dhead, (2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1) :=
              sum_le_sum fun j hj => hterm_single j (mem_filter.mp (mem_sdiff.mp hj).1).2
            rw [sum_const, nsmul_eq_mul] at h1
            have h2 : (Dhead.card : ℝ) ≤ 2 := by exact_mod_cast hDhead_card
            have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1))
            have h4 : (2 : ℝ) * (2 * ((Δ - 2 : ℕ) : ℝ) / (rR - 1)) = 4 * ((Δ - 2 : ℕ) : ℝ) / (rR - 1) := by ring
            linarith only [h1, h3, h4]
          have hDtail2_sub : Dtail2 ⊆ Dtail := fun j hj => by
            obtain ⟨hI, hfan⟩ := mem_filter.mp hj
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hI).1; omega, (mem_Icc.mp hI).2⟩, hfan⟩
          have hDtail_eq : ∑ j ∈ Dtail, term j = ∑ j ∈ Dhead, term j + ∑ j ∈ Dtail2, term j := by
            rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset hDtail2_sub]
          have hDtail2_le : ∑ j ∈ Dtail2, term j ≤
              (2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1) + (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
            by_cases hD2emp : Dtail2 = ∅
            · rw [hD2emp, sum_empty]; positivity
            · have hD2ne : Dtail2.Nonempty := nonempty_iff_ne_empty.mpr hD2emp
              set j₀ := Dtail2.min' hD2ne
              have hj0_mem : j₀ ∈ Dtail2 := min'_mem _ hD2ne
              have hj0_I : c_last + 2 ≤ j₀ ∧ j₀ ≤ hi := mem_Icc.mp (mem_filter.mp hj0_mem).1
              have hj0_fan : HasMinFanDelta D V q Δ (L j₀) (L (j₀ + 1)) := (mem_filter.mp hj0_mem).2
              have hj0_min : ∀ j ∈ Dtail2, j₀ ≤ j := fun j hj => min'_le _ j hj
              have hrest_eq : Dtail2.erase j₀ =
                  (Icc (j₀ + 1) hi).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1))) := by
                ext j; simp only [Dtail2, mem_erase, mem_filter, mem_Icc]
                constructor
                · rintro ⟨hne, ⟨h1, h2⟩, hfan⟩
                  have hle := hj0_min j (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, hfan⟩)
                  exact ⟨⟨by omega, h2⟩, hfan⟩
                · rintro ⟨⟨h1, h2⟩, hfan⟩; exact ⟨by omega, ⟨by omega, h2⟩, hfan⟩
              rw [← add_sum_erase _ _ hj0_mem]
              have ht0 := hterm_single j₀ hj0_fan
              by_cases hj0_hi : j₀ = hi
              · have hemp : Dtail2.erase j₀ = ∅ := by rw [hrest_eq, hj0_hi]; simp
                rw [hemp, sum_empty, add_zero]
                have hnn : (0 : ℝ) ≤ (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by positivity
                linarith only [ht0, hnn]
              · -- Firewall at `j₀` + clean shifted layer system `L'(k) := L (j₀ + k)` of length `hi - j₀`!
                obtain ⟨M₀, hM0_sub, hM0_fan⟩ := hj0_fan
                have hLj0_le : (L j₀).card ≤ r :=
                  hCuts_card j₀ (by omega) (by omega) (hnotC_tail (j₀ - 1) (by omega) (by omega))
                have hU_card : ((Icc 1 (j₀ - 1)).biUnion L).card ≤ (j₀ - 1) * r + 4 * Δ := by
                  have hE := hE_all (j₀ - 1) (by omega) (by omega)
                  have hmul : r * (j₀ - 1) = (j₀ - 1) * r := Nat.mul_comm _ _
                  omega
                have hfw := strong_dropBase_firewall (b₁ := a + 1) (j₀ := j₀)
                  hq65 hΔ3 h25Δ (by omega) free reg
                  (fun s hs1 hsb => hsub s hs1 (by omega))
                  (fun s hs1 hsb u hu => hstep s hs1 (by omega) u hu)
                  (fun s hs2 hsb x hx => hparent s hs2 (by omega) x hx)
                  (by omega) hM0_sub hM0_fan hLj0_le hU_card
                let L' : ℕ → Finset ℕ := fun k => L (j₀ + k)
                have hC' : IsCleanLayerSystem D V q Δ (hi - j₀) 1 L' :=
                  { hshift := by omega
                    sub := fun i hi1 hih => hsub (j₀ + i) (by omega) (by omega)
                    disj := fun i j hi1 hih hj1 hjh hne =>
                      hdisj (j₀ + i) (j₀ + j) (by omega) (by omega) (by omega) (by omega) (by omega)
                    stepL := fun i hi1 hih x hx => by
                      have hst := hstep (j₀ + i) (by omega) (by omega) x hx
                      have hnoB := hfw (j₀ + i) (by omega) (by omega) x hx
                      intro u hu
                      obtain ⟨s, hsI, hus⟩ := mem_biUnion.mp (hst hu)
                      obtain ⟨hs1, hsi⟩ := mem_Icc.mp hsI
                      by_cases hsj0 : s ≤ j₀
                      · exact (disjoint_left.mp hnoB hu
                          (mem_biUnion.mpr ⟨s, mem_Icc.mpr ⟨hs1, hsj0⟩, hus⟩)).elim
                      · exact mem_biUnion.mpr ⟨s - j₀, mem_Icc.mpr ⟨by omega, by omega⟩, by
                          dsimp only [L']; rwa [show j₀ + (s - j₀) = s by omega]⟩
                    parentL := fun i hi2 hih x hx => by
                      obtain ⟨p, hp, hpx⟩ := hparent (j₀ + i) (by omega) (by omega) x hx
                      exact ⟨p, by dsimp only [L']; rwa [show j₀ + (i - 1) = j₀ + i - 1 by omega], hpx⟩
                    hL1 := hM0_fan.2.2.2.2.2.1
                    hDrop := fun i hi1 hih => by
                      dsimp only [L']
                      rw [show j₀ + (i + 1) = j₀ + i + 1 by omega]
                      exact ⟨fun hf => by obtain ⟨_, _, hfan⟩ := hf; exact hfan.2.2.2.2.2.1,
                        fun hnf => (hCuts_clean (j₀ + i) (by omega) (by omega)
                          (hnotC_tail (j₀ + i) (by omega) (by omega))).1 hnf |>.1⟩
                    hnoNdf := fun i hi1 hih hnf => by
                      dsimp only [L'] at hnf ⊢
                      rw [show j₀ + (i + 1) = j₀ + i + 1 by omega] at hnf
                      exact (hCuts_clean (j₀ + i) (by omega) (by omega)
                        (hnotC_tail (j₀ + i) (by omega) (by omega))).1 hnf |>.2
                    hnoSuperFan := fun i hi2 hih y hy => by
                      dsimp only [L'] at hy ⊢
                      have h := (hCuts_clean (j₀ + (i - 1)) (by omega) (by omega)
                        (hnotC_tail (j₀ + (i - 1)) (by omega) (by omega))).2
                      rw [show j₀ + (i - 1) + 1 = j₀ + i by omega] at h; exact h y hy }
                have hcl' := tentEven_clean_unpaid_miss_le hq hreg (by omega) (by omega) free reg hC'
                dsimp only at hcl'
                set D' := (Icc 1 (hi - j₀)).filter (fun k => HasMinFanDelta D V q Δ (L' k) (L' (k + 1)))
                set miss' := D'.biUnion (fun k => L' k \ F_full)
                have hdjM' : Set.PairwiseDisjoint (D' : Set ℕ) (fun k => L' k \ F_full) :=
                  fun i hi' j hj' hne =>
                    (hC'.disj i j (mem_Icc.mp (mem_filter.mp hi').1).1 (by have := (mem_Icc.mp (mem_filter.mp hi').1).2; omega)
                      (mem_Icc.mp (mem_filter.mp hj').1).1 (by have := (mem_Icc.mp (mem_filter.mp hj').1).2; omega) hne).mono
                      sdiff_subset sdiff_subset
                have hbij_rest : ∑ j ∈ Dtail2.erase j₀, term j =
                    ∑ k ∈ D', term (j₀ + k) := by
                  rw [hrest_eq]
                  refine sum_bij (fun j _ => j - j₀) ?_ ?_ ?_ ?_
                  · intro j hj
                    obtain ⟨hI, hfan⟩ := mem_filter.mp hj
                    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hI).1; omega,
                      by have := (mem_Icc.mp hI).2; omega⟩, ?_⟩
                    dsimp only [L']; rwa [show j₀ + (j - j₀) = j by have := (mem_Icc.mp hI).1; omega,
                      show j₀ + (j - j₀ + 1) = j + 1 by have := (mem_Icc.mp hI).1; omega]
                  · intro j1 h1 j2 h2 heq
                    have := (mem_Icc.mp (mem_filter.mp h1).1).1
                    have := (mem_Icc.mp (mem_filter.mp h2).1).1; omega
                  · intro k hk
                    obtain ⟨hI, hfan⟩ := mem_filter.mp hk
                    refine ⟨j₀ + k, mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hI).1; omega,
                      by have := (mem_Icc.mp hI).2; omega⟩, ?_⟩, by omega⟩
                    dsimp only [L'] at hfan; rwa [show j₀ + (k + 1) = j₀ + k + 1 by omega] at hfan
                  · intro j hj; congr 1; have := (mem_Icc.mp (mem_filter.mp hj).1).1; omega
                have hrest_le : ∑ k ∈ D', term (j₀ + k) ≤
                    (2 / (rR - 1)) * (miss'.card : ℝ) - ∑ z ∈ miss', tentEvenG D V q Δ a z := by
                  have hpt : ∀ k ∈ D', term (j₀ + k) ≤
                      (2 / (rR - 1)) * ((L' k \ F_full).card : ℝ) -
                        ∑ z ∈ L' k \ F_full, tentEvenG D V q Δ a z := by
                    intro k hk
                    dsimp only [term, L']
                    have hsplit : (L (j₀ + k) ∩ F_full).card + (L (j₀ + k) \ F_full).card = (L (j₀ + k)).card := by
                      have hdj : Disjoint (L (j₀ + k) ∩ F_full) (L (j₀ + k) \ F_full) :=
                        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
                      have hun : (L (j₀ + k) ∩ F_full) ∪ (L (j₀ + k) \ F_full) = L (j₀ + k) := by
                        ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
                      rw [← card_union_of_disjoint hdj, hun]
                    have hge := hnoDeep (j₀ + k) (by have := (mem_Icc.mp (mem_filter.mp hk).1).1; omega)
                      (by have := (mem_Icc.mp (mem_filter.mp hk).1).2; omega)
                    have hR : ((r - 1 : ℕ) : ℝ) - ((L (j₀ + k) ∩ F_full).card : ℝ) ≤
                        ((L (j₀ + k) \ F_full).card : ℝ) := by
                      have : ((r - 1 : ℕ) : ℝ) ≤ ((L (j₀ + k) ∩ F_full).card : ℝ) + ((L (j₀ + k) \ F_full).card : ℝ) := by
                        exact_mod_cast (show r - 1 ≤ (L (j₀ + k) ∩ F_full).card + (L (j₀ + k) \ F_full).card by omega)
                      linarith only [this]
                    have hmul := mul_le_mul_of_nonneg_left hR (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
                    linarith only [hmul]
                  calc ∑ k ∈ D', term (j₀ + k)
                      ≤ ∑ k ∈ D', ((2 / (rR - 1)) * ((L' k \ F_full).card : ℝ) -
                          ∑ z ∈ L' k \ F_full, tentEvenG D V q Δ a z) := sum_le_sum hpt
                    _ = (2 / (rR - 1)) * (miss'.card : ℝ) - ∑ z ∈ miss', tentEvenG D V q Δ a z := by
                        rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← card_biUnion hdjM', ← sum_biUnion hdjM']
                rw [hbij_rest]; linarith only [ht0, hrest_le, hcl']
          have hcomb_num : 4 * ((Δ - 2 : ℕ) : ℝ) + 2 * ((Δ - 2 : ℕ) : ℝ) +
              (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) ≤ (((8 * Δ + 4) * (Δ - 1) : ℕ) : ℝ) := by
            have hnat : 4 * (Δ - 2) + 2 * (Δ - 2) + (8 * Δ - 2) * (Δ - 1) ≤ (8 * Δ + 4) * (Δ - 1) := by
              zify [show 1 ≤ Δ by omega, show 2 ≤ Δ by omega, show 2 ≤ 8 * Δ by omega]
              have hΔZ : (3 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hΔ3
              nlinarith only [hΔZ]
            have hR : ((4 * (Δ - 2) + 2 * (Δ - 2) + (8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) ≤
                (((8 * Δ + 4) * (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hR
            linarith only [hR]
          have hdiv := div_le_div_of_nonneg_right hcomb_num hr1_pos.le
          rw [add_div, add_div] at hdiv
          linarith only [hDtail_eq, hDhead_sum, hDtail2_le, hdiv]
        -- Combine `Dpref` (via `hIH`) and `Dtail`!
        rw [hD_split, sum_union hD_dj]
        have hnum_eq : ((((8 * Δ - 2) + (Cuts ∩ Icc 1 (c_last - 1)).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) +
            (((8 * Δ + 4) * (Δ - 1) : ℕ) : ℝ) =
            ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) := by
          have hnat : ((8 * Δ - 2) + (Cuts ∩ Icc 1 (c_last - 1)).card * (8 * Δ + 4)) * (Δ - 1) +
              (8 * Δ + 4) * (Δ - 1) =
              ((8 * Δ - 2) + (Cuts ∩ Icc 1 hi).card * (8 * Δ + 4)) * (Δ - 1) := by
            rw [← hC_card_eq]; ring
          exact_mod_cast hnat
        have hdiv_eq : ((((8 * Δ - 2) + (Cuts ∩ Icc 1 (c_last - 1)).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) +
            (((8 * Δ + 4) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) =
            ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
          rw [← add_div, hnum_eq]
        linarith only [hIH, hDtail_le, hdiv_eq]

/-! ### 4. Headline Unconditional Even-`q` Tent-Kernel Parabolic Cone (`304 ≤ q`) -/

/-- Pure algebraic budget check for the cut case (`1 ≤ E + B`, `Cuts ≤ E + 2 * B`):
`((27 * Δ - 1) + Cuts * (24 * Δ + 12)) * (Δ - 1) < (1 + 2 * E + 5 * B) * (r - 1)`
whenever `(24 * Δ - 4) * (Δ - 1) < r - 1` and `3 ≤ Δ`. -/
private theorem tentEven_cut_budget_lt {Δ r E B C : ℕ}
    (hΔ3 : 3 ≤ Δ) (hcone : (24 * Δ - 4) * (Δ - 1) < r - 1)
    (hEB : 1 ≤ E + B) (hC : C ≤ E + 2 * B) :
    ((((27 * Δ - 1) + C * (24 * Δ + 12)) * (Δ - 1) : ℕ) : ℝ) / (((r : ℕ) : ℝ) - 1) <
      1 + 2 * (E : ℝ) + 5 * (B : ℝ) := by
  have hprod_pos : 1 ≤ (24 * Δ - 4) * (Δ - 1) := Nat.mul_pos (by omega) (by omega)
  have hr2 : 2 ≤ r := by omega
  have hr1_pos : (0 : ℝ) < ((r : ℕ) : ℝ) - 1 := by
    have hR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith only [hR]
  rw [div_lt_iff₀ hr1_pos]
  have hcone_R : (((24 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) < ((r : ℕ) : ℝ) - 1 := by
    have h1 : (((24 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) - 1 := by
      have hnat : (24 * Δ - 4) * (Δ - 1) + 1 ≤ r - 1 := hcone
      have hR : (((24 * Δ - 4) * (Δ - 1) + 1 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_one] at hR; linarith only [hR]
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h1
    linarith only [h1]
  have hcoeff_nat : (27 * Δ - 1) + C * (24 * Δ + 12) ≤ (1 + 2 * E + 5 * B) * (24 * Δ - 4) := by
    have hstep1 : C * (24 * Δ + 12) ≤ (E + 2 * B) * (24 * Δ + 12) := Nat.mul_le_mul_right _ hC
    have hstep2 : (27 * Δ - 1) + (E + 2 * B) * (24 * Δ + 12) ≤ (1 + 2 * E + 5 * B) * (24 * Δ - 4) := by
      zify [show 1 ≤ 27 * Δ by omega, show 4 ≤ 24 * Δ by omega]
      have hDZ : (3 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hΔ3
      have hEZ : (0 : ℤ) ≤ (E : ℤ) := Nat.cast_nonneg E
      have hBZ : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
      have hEBZ : (1 : ℤ) ≤ (E : ℤ) + (B : ℤ) := by exact_mod_cast hEB
      nlinarith only [hDZ, hEZ, hBZ, hEBZ]
    omega
  have hmul_nat : ((27 * Δ - 1) + C * (24 * Δ + 12)) * (Δ - 1) ≤
      (1 + 2 * E + 5 * B) * ((24 * Δ - 4) * (Δ - 1)) := by
    calc _ ≤ ((1 + 2 * E + 5 * B) * (24 * Δ - 4)) * (Δ - 1) := Nat.mul_le_mul_right _ hcoeff_nat
      _ = _ := by ring
  have hmul_R : ((((27 * Δ - 1) + C * (24 * Δ + 12)) * (Δ - 1) : ℕ) : ℝ) ≤
      (1 + 2 * (E : ℝ) + 5 * (B : ℝ)) * (((24 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) := by
    have hcast : ((((27 * Δ - 1) + C * (24 * Δ + 12)) * (Δ - 1) : ℕ) : ℝ) ≤
        (((1 + 2 * E + 5 * B) * ((24 * Δ - 4) * (Δ - 1)) : ℕ) : ℝ) := by exact_mod_cast hmul_nat
    have hEBR : ((1 + 2 * E + 5 * B : ℕ) : ℝ) = 1 + 2 * (E : ℝ) + 5 * (B : ℝ) := by push_cast; ring
    conv_rhs at hcast => rw [Nat.cast_mul, hEBR]
    exact hcast
  have hpos_EB : (0 : ℝ) < 1 + 2 * (E : ℝ) + 5 * (B : ℝ) := by positivity
  have hstrict := mul_lt_mul_of_pos_left hcone_R hpos_EB
  linarith only [hmul_R, hstrict]

private theorem tentEven_pbj_layer_props {D : CH.Digraph} {V : Finset ℕ} {q Δ a v : ℕ}
    (hq_eq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ) (hv : v ∈ V) :
    let r := q + Δ
    let F_full := parabolicFanN D V q Δ
    let L : ℕ → Finset ℕ := pbjLayer D V q Δ v
    let shift : ℕ := if v ∈ F_full then (outN D (pbjFanN D V q Δ v) v).card else 0
    shift ≤ Δ ∧
    (∀ i, 1 ≤ i → i ≤ a + 2 → L i ⊆ V) ∧
    (∀ i j, 1 ≤ i → i ≤ a + 2 → 1 ≤ j → j ≤ a + 2 → i ≠ j → Disjoint (L i) (L j)) ∧
    (∀ i, 1 ≤ i → i ≤ a + 1 → ∀ x ∈ L i, outN D V x ⊆ (Icc 1 (i + 1)).biUnion L) ∧
    (∀ i, 2 ≤ i → i ≤ a + 2 → ∀ x ∈ L i, ∃ p ∈ L (i - 1), D p x = true) ∧
    (L 1).card = r - shift ∧
    (∀ s, 1 ≤ s → s ≤ a + 2 → (Icc 1 s).biUnion L ⊆ puncture D V v s) ∧
    (∀ s, 1 ≤ s → s ≤ a + 2 →
      r * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card) ∧
    (v ∉ F_full → ∀ s, 1 ≤ s → s ≤ a + 2 →
      ((Icc 1 s).biUnion L).card ≤ (puncture D V v s).card ∧
      ((Icc 1 s).biUnion L ∩ F_full).card ≤ (puncture D V v s ∩ F_full).card) ∧
    (v ∈ F_full → 1 ≤ shift ∧ ∀ s, 1 ≤ s → s ≤ a + 2 →
      ((Icc 1 s).biUnion L).card + (shift + s - 1) ≤ (puncture D V v s).card ∧
      ((Icc 1 s).biUnion L ∩ F_full).card + (shift + s - 1) ≤ (puncture D V v s ∩ F_full).card) := by
  classical
  obtain ⟨hΔ3, hq304, _, hq65, hlin, _, hwedge⟩ := dipKillRegime_basic hreg
  set r := q + Δ
  set F_full := parabolicFanN D V q Δ
  set L : ℕ → Finset ℕ := pbjLayer D V q Δ v
  set shift : ℕ := if v ∈ F_full then (outN D (pbjFanN D V q Δ v) v).card else 0
  have hlow := tke_low_pLinC_70 (by omega) (by omega) hwedge free reg
  by_cases hvF : v ∈ F_full
  · have hspec := pbjFan_spec hvF
    set N₀ := pbjFanN D V q Δ v
    set T₀ := pbjFanT D V q Δ v
    set T_v := outN D T₀ v
    have hL_eq : L = setLayer2 D V T_v := by dsimp only [L, pbjLayer]; rw [ite_eq_left hvF]
    have hshift_eq : shift = (outN D N₀ v).card := by dsimp only [shift]; rw [ite_eq_left hvF]
    have hTv_sub_T0 : T_v ⊆ T₀ := outN_subset
    have hTvV : T_v ⊆ V := hTv_sub_T0.trans hspec.1.2.1
    have hkv1 : 1 ≤ shift := by rw [hshift_eq]; exact minFanDelta_sinkFree (by omega) hspec.1 v hspec.2
    have hkvΔ : shift ≤ Δ := by rw [hshift_eq]; exact minFanDelta_outdeg_le (by omega) free hspec.1 hspec.2
    have hTv_card : T_v.card = r - shift := by
      have hsub : outN D V v ⊆ outN D N₀ v ∪ T_v := fun u hu => by
        rcases mem_union.mp (hspec.1.2.2.2.2.2.2.2 v hspec.2 hu) with huN | huT
        · exact mem_union_left _ (mem_outN.mpr ⟨huN, (mem_outN.mp hu).2⟩)
        · exact mem_union_right _ (mem_outN.mpr ⟨huT, (mem_outN.mp hu).2⟩)
      have hsup : outN D N₀ v ∪ T_v ⊆ outN D V v := union_subset
        (fun u hu => mem_outN.mpr ⟨hspec.1.1 (mem_outN.mp hu).1, (mem_outN.mp hu).2⟩)
        (fun u hu => mem_outN.mpr ⟨hspec.1.2.1 (mem_outN.mp hu).1, (mem_outN.mp hu).2⟩)
      have heq := Subset.antisymm hsub hsup
      have hdj : Disjoint (outN D N₀ v) T_v := hspec.1.2.2.1.mono outN_subset outN_subset
      have hc := reg v hv
      rw [heq, card_union_of_disjoint hdj] at hc
      rw [hshift_eq]; omega
    have hL12 := setLayer2_hL12 (q := q) (Δ := Δ) (shift := shift) (by omega) (by omega) (by omega)
      hkvΔ free reg hTvV hTv_card
    have hfl := rootStratDelta_floor (D := D) (V := V) (L := setLayer2 D V T_v) (q := q) (Δ := Δ)
      (shift := shift) (by omega) hq65 hlin free reg hkvΔ hlow
      (fun i hi1 _ => by
        have h1 : setLayer2 D V T_v i ⊆ (Icc 1 i).biUnion (setLayer2 D V T_v) :=
          subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D V T_v i hi1] at h1
        exact h1.trans (setBall2_sub hTvV (i - 1)))
      (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T_v i j hi1 hj1 hne)
      (fun i hi1 _ => setLayer2_step D V T_v i hi1)
      (by dsimp only [setLayer2]; omega) hL12
    have hbi_punc : ∀ s, 1 ≤ s → s ≤ a + 2 → (Icc 1 s).biUnion L ⊆ puncture D V v s := by
      intro s hs1 hss x hx
      rw [hL_eq, biUnion_setLayer2 D V T_v s hs1] at hx
      obtain ⟨t, htTv, l, hl, wk⟩ := setBall2_walk hTvV (s - 1) x hx
      have hdj := minFanDelta_ball_disj (by omega) (by omega) free reg hspec.1 hTv_sub_T0 (s := s) (by omega) (by omega)
      have hne : x ≠ v := fun h => disjoint_left.mp hdj hx (h ▸ hspec.2)
      have hxB : x ∈ ball D V v s :=
        mem_ball.mpr ⟨setBall2_sub hTvV _ hx, l + 1, by omega, .step (hTvV htTv) (mem_outN.mp htTv).2 wk⟩
      rw [ball_eq_insert_puncture hv s, mem_insert] at hxB
      exact hxB.resolve_left hne
    refine ⟨hkvΔ,
      fun i hi1 _ => by
        rw [hL_eq]
        have h1 : setLayer2 D V T_v i ⊆ (Icc 1 i).biUnion (setLayer2 D V T_v) :=
          subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi1, le_rfl⟩)
        rw [biUnion_setLayer2 D V T_v i hi1] at h1
        exact h1.trans (setBall2_sub hTvV (i - 1)),
      fun i j hi1 _ hj1 _ hne => by rw [hL_eq]; exact setLayer2_disj D V T_v i j hi1 hj1 hne,
      fun i hi1 _ x hx => by rw [hL_eq] at hx ⊢; exact setLayer2_step D V T_v i hi1 x hx,
      fun i hi2 _ x hx => by rw [hL_eq] at hx ⊢; exact setLayer2_parent hi2 hx,
      by rw [hL_eq]; dsimp only [setLayer2]; exact hTv_card,
      hbi_punc,
      fun s hs1 hss => by rw [hL_eq]; exact hfl s hs1 (by omega),
      fun hnot => absurd hvF hnot,
      fun _ => ⟨hkv1, fun s hs1 hss => ?_⟩⟩
    have hPint_sub : puncture D N₀ v s ⊆ puncture D V v s ∩ F_full := fun x hx =>
      let ⟨hp, hN⟩ := mem_inter.mp (minFanDelta_internal_puncture_sub hspec.1.1 hspec.2 hx)
      mem_inter.mpr ⟨hp, mem_parabolicFanN hspec.1 hN⟩
    have hPint_ge : shift + s - 1 ≤ (puncture D N₀ v s).card := by
      rw [hshift_eq]; exact minFanDelta_internal_puncture_ge (by omega) free hspec.1 hspec.2 s hs1 (by omega)
    have hdj_P : Disjoint ((Icc 1 s).biUnion L) (puncture D N₀ v s) := by
      rw [hL_eq, biUnion_setLayer2 D V T_v s hs1]
      exact (minFanDelta_ball_disj (by omega) (by omega) free reg hspec.1 hTv_sub_T0 (s := s) (by omega) (by omega)).mono_right
        ((minFanDelta_internal_puncture_sub hspec.1.1 hspec.2).trans inter_subset_right)
    have hc1 : ((Icc 1 s).biUnion L).card + (puncture D N₀ v s).card ≤ (puncture D V v s).card := by
      rw [← card_union_of_disjoint hdj_P]
      exact card_le_card (union_subset (hbi_punc s hs1 hss) (hPint_sub.trans inter_subset_left))
    have hc2 : ((Icc 1 s).biUnion L ∩ F_full).card + (puncture D N₀ v s).card ≤
        (puncture D V v s ∩ F_full).card := by
      rw [← card_union_of_disjoint (hdj_P.mono_left inter_subset_left)]
      exact card_le_card (union_subset (inter_subset_inter (hbi_punc s hs1 hss) Subset.rfl) hPint_sub)
    change ((Icc 1 s).biUnion L).card + (shift + s - 1) ≤ (puncture D V v s).card ∧
      ((Icc 1 s).biUnion L ∩ F_full).card + (shift + s - 1) ≤ (puncture D V v s ∩ F_full).card
    exact ⟨by omega, by omega⟩
  · have hL_eq : L = bfs D V v := by dsimp only [L, pbjLayer]; rw [ite_eq_right hvF]
    have hshift_eq : shift = 0 := by dsimp only [shift]; rw [ite_eq_right hvF]
    have hL12 := bfs_hL12 (D := D) (V := V) (q := q) (Δ := Δ) (v := v) (by omega) (by omega) (by omega)
      free reg hv
    have hfl := rootStratDelta_floor (D := D) (V := V) (L := bfs D V v) (q := q) (Δ := Δ) (shift := 0)
      (by omega) hq65 hlin free reg (Nat.zero_le Δ) hlow
      (fun i _ _ => bfs_sub hv i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 _ x hx y hy => puncture_step (k := i) free hv (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
      (by rw [bfs_one_eq_outN free (by omega) hv, reg v hv]; omega) hL12
    refine ⟨by omega,
      fun i _ _ => by rw [hL_eq]; exact bfs_sub hv i,
      fun i j _ _ _ _ hne => by rw [hL_eq]; exact bfs_disj i j hne,
      fun i hi1 _ x hx y hy => by
        rw [hL_eq] at hx ⊢
        exact puncture_step (k := i) free hv (by omega) (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy,
      fun i hi2 _ x hx => by
        rw [hL_eq] at hx ⊢
        exact bfs_parent hv (by omega) hx,
      by rw [hL_eq, ite_eq_right hvF, Nat.sub_zero, bfs_one_eq_outN free (by omega) hv, reg v hv],
      fun s _ _ => by rw [hL_eq]; exact Subset.rfl,
      fun s hs1 hss => by rw [hL_eq, ite_eq_right hvF]; exact hfl s hs1 (by omega),
      fun _ s _ _ => by rw [hL_eq]; exact ⟨le_rfl, le_rfl⟩,
      fun h => absurd h hvF⟩

open Classical in
private theorem tentEven_downward_dip_kill {D : CH.Digraph} {V : Finset ℕ} {q Δ a shift : ℕ}
    {L : ℕ → Finset ℕ}
    (hq_eq : q = 2 * a + 2) (hreg : DipKillRegime q Δ)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hshift_le : shift ≤ Δ)
    (hsubL : ∀ i, 1 ≤ i → i ≤ a + 2 → L i ⊆ V)
    (hdisjL : ∀ i j, 1 ≤ i → i ≤ a + 2 → 1 ≤ j → j ≤ a + 2 → i ≠ j → Disjoint (L i) (L j))
    (hstepL : ∀ i, 1 ≤ i → i ≤ a + 1 → ∀ x ∈ L i, outN D V x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1_card : (L 1).card = q + Δ - shift)
    (hfloorL : ∀ s, 1 ≤ s → s ≤ a + 2 →
      (q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card)
    (hEa1_bound : ((Icc 1 (a + 1)).biUnion L).card -
      ((q + Δ) * (a + 1) - shift - layerFanDeltaCount D V q Δ L (a + 1)) ≤ (3 * Δ + 1) / 4) :
    let r := q + Δ
    let E : ℕ → ℕ := fun s => ((Icc 1 s).biUnion L).card - (r * s - shift - layerFanDeltaCount D V q Δ L s)
    let TypeD := (Icc 1 a).filter (fun t => ¬ HasMinFanDelta D V q Δ (L t) (L (t + 1)) ∧ (L (t + 1)).card < r)
    let M_kill := (3 * Δ) / 5 + 1
    ∀ d ≤ a,
      let t := a + 1 - d
      (TypeD.filter (fun s => t ≤ s)).card < M_kill →
      E t ≤ E (a + 1) + (TypeD.filter (fun s => t ≤ s)).card ∧
      (t ≤ a → r - 1 ≤ (L (t + 1)).card ∧
        (t ∈ TypeD → (L (t + 1)).card = r - 1 ∧ (L t).card ≤ q + 3 * Δ ∧
          TentHasClosedSinkSCC D V (L t) (L (t + 1)))) := by
  classical
  obtain ⟨hΔ3, hq304, h50Δ, _, _, _, _⟩ := dipKillRegime_basic hreg
  intro r E TypeD M_kill
  have hE_eq : ∀ s, 1 ≤ s → s ≤ a + 2 →
      ((Icc 1 s).biUnion L).card = r * s - shift - layerFanDeltaCount D V q Δ L s + E s := fun s hs1 hss => by
    dsimp only [E, r]; have := hfloorL s hs1 hss; omega
  have hE_step_le : ∀ s, 1 ≤ s → s ≤ a + 1 → r - 1 ≤ (L (s + 1)).card →
      E s ≤ E (s + 1) + (if ¬ HasMinFanDelta D V q Δ (L s) (L (s + 1)) ∧ (L (s + 1)).card < r then 1 else 0) := by
    intro s hs1 hss hge
    have h1 := hE_eq s hs1 (by omega)
    have h2 := hE_eq (s + 1) (by omega) (by omega)
    have hcard_split : ((Icc 1 (s + 1)).biUnion L).card = ((Icc 1 s).biUnion L).card + (L (s + 1)).card := by
      have hI : Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) := by ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hI, biUnion_insert, card_union_of_disjoint]
      · omega
      · rw [Finset.disjoint_biUnion_right]; intro j hj
        exact hdisjL (s + 1) j (by omega) (by omega) (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
          (by have := (mem_Icc.mp hj).2; omega)
    have hcle := layerFanDeltaCount_le_pred D V q Δ L (s + 1)
    have hsub1 : shift + layerFanDeltaCount D V q Δ L (s + 1) ≤ r * s :=
      tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) hs1
    have hr_mul : r * (s + 1) = r * s + r := by ring
    by_cases hfan : HasMinFanDelta D V q Δ (L s) (L (s + 1))
    · have hfc := layerFanDeltaCount_succ_of_fan D V q Δ L (by omega) hfan
      rw [ite_eq_right (fun h => h.1 hfan)]; omega
    · have hfc := layerFanDeltaCount_succ_of_not_fan D V q Δ L (by omega) hfan
      by_cases hlt : (L (s + 1)).card < r
      · rw [ite_eq_left ⟨hfan, hlt⟩]; omega
      · rw [ite_eq_right (fun h => hlt h.2)]; omega
  have hLt_le_rE : ∀ t, 1 ≤ t → t ≤ a + 1 → (L t).card ≤ r + E t := by
    intro t ht1 htt
    by_cases ht_eq1 : t = 1
    · subst ht_eq1; omega
    · have h1 := hE_eq t ht1 (by omega)
      have h2 : r * (t - 1) - shift - layerFanDeltaCount D V q Δ L (t - 1) ≤ ((Icc 1 (t - 1)).biUnion L).card :=
        hfloorL (t - 1) (by omega) (by omega)
      have hcard_split : ((Icc 1 t).biUnion L).card = ((Icc 1 (t - 1)).biUnion L).card + (L t).card := by
        have hI : Icc 1 t = insert t (Icc 1 (t - 1)) := by ext j; simp only [mem_Icc, mem_insert]; omega
        rw [hI, biUnion_insert, card_union_of_disjoint]
        · omega
        · rw [Finset.disjoint_biUnion_right]; intro j hj
          exact hdisjL t j ht1 (by omega) (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
            (by have := (mem_Icc.mp hj).2; omega)
      have hdm := layerFanDeltaCount_mono D V q Δ L (show t - 1 ≤ t by omega)
      have hcle := layerFanDeltaCount_le_pred D V q Δ L t
      have hsub1 : shift + layerFanDeltaCount D V q Δ L t ≤ r * (t - 1) :=
        tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) (by omega)
      have hr_mul : r * t = r * (t - 1) + r := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.mul_add, Nat.mul_one]
      omega
  intro d
  induction d with
  | zero =>
    intro _
    dsimp only
    simp only [Nat.sub_zero]
    intro _
    exact ⟨Nat.le_add_right _ _, fun h => absurd h (by omega)⟩
  | succ d ih =>
    intro hd
    dsimp only
    intro hcnt
    set t := a + 1 - (d + 1)
    have ht1 : 1 ≤ t := by dsimp only [t]; omega
    have hta : t ≤ a := by dsimp only [t]; omega
    have ht1_eq : t + 1 = a + 1 - d := by dsimp only [t]; omega
    have hsub_cnt : TypeD.filter (fun s => t + 1 ≤ s) ⊆ TypeD.filter (fun s => t ≤ s) :=
      filter_subset_filter _ Subset.rfl |>.trans (fun s hs =>
        mem_filter.mpr ⟨(mem_filter.mp hs).1, by have := (mem_filter.mp hs).2; omega⟩)
    have hcnt_prev : (TypeD.filter (fun s => t + 1 ≤ s)).card < M_kill :=
      lt_of_le_of_lt (card_le_card hsub_cnt) hcnt
    have hprev := ih (by omega) (by rwa [← ht1_eq])
    rw [← ht1_eq] at hprev
    have hEt1_le : E (t + 1) ≤ 2 * Δ := by
      have h1 := hprev.1
      have h2 : (TypeD.filter (fun s => t + 1 ≤ s)).card ≤ (3 * Δ) / 5 := by dsimp only [M_kill] at hcnt_prev; omega
      have h3 : E (a + 1) ≤ (3 * Δ + 1) / 4 := hEa1_bound
      omega
    have hSCC_if_dip : (L (t + 1)).card ≤ r - 1 → TentHasClosedSinkSCC D V (L t) (L (t + 1)) := by
      intro hdip
      by_contra hnoSCC
      exact no_sinkSCC_nonfan_dip_contra_gen (t := t) hreg free reg hshift_le
        (fun i hi1 hit => hsubL i hi1 (by omega))
        (fun i j hi1 hit hj1 hjt hne => hdisjL i j hi1 (by omega) hj1 (by omega) hne)
        (fun i hi1 hit x hx => hstepL i hi1 (by omega) x hx)
        (fun s hs1 hsm => hfloorL s hs1 (by omega))
        ht1 (by omega) hdip
        (by have := hE_eq (t + 1) (by omega) (by omega); dsimp only [r] at this; omega)
        hnoSCC
    have hLt1_ge : r - 1 ≤ (L (t + 1)).card := by
      by_contra hlt
      have hSCC := hSCC_if_dip (by omega)
      obtain ⟨K, hKLt, hKne, hKcl⟩ := hSCC
      have hKV : K ⊆ V := hKLt.trans (hsubL t ht1 (by omega))
      set d_dip := r - (L (t + 1)).card
      have hd_dip2 : 2 ≤ d_dip := by dsimp only [d_dip]; omega
      have hLt_ub : (L t).card ≤ r + d_dip + 2 * Δ := by
        by_cases ht_eq1 : t = 1
        · rw [ht_eq1, hL1_card]; dsimp only [r, d_dip]; omega
        · have h1 := hE_eq (t + 1) (by omega) (by omega)
          have h2 : r * (t - 1) - shift - layerFanDeltaCount D V q Δ L (t - 1) ≤ ((Icc 1 (t - 1)).biUnion L).card :=
            hfloorL (t - 1) (by omega) (by omega)
          have hsubU : ((Icc 1 (t - 1)).biUnion L ∪ L t) ∪ L (t + 1) ⊆ (Icc 1 (t + 1)).biUnion L :=
            union_subset (union_subset (biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right (by omega)))
              (subset_biUnion_of_mem L (mem_Icc.mpr ⟨ht1, by omega⟩)))
              (subset_biUnion_of_mem L (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          have hdj1 : Disjoint ((Icc 1 (t - 1)).biUnion L) (L t) := by
            rw [Finset.disjoint_biUnion_left]; intro j hj
            exact hdisjL j t (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) ht1 (by omega)
              (by have := (mem_Icc.mp hj).2; omega)
          have hdj2 : Disjoint ((Icc 1 (t - 1)).biUnion L ∪ L t) (L (t + 1)) := by
            refine disjoint_union_left.mpr ⟨?_, hdisjL t (t + 1) ht1 (by omega) (by omega) (by omega) (by omega)⟩
            rw [Finset.disjoint_biUnion_left]; intro j hj
            exact hdisjL j (t + 1) (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) (by omega) (by omega)
              (by have := (mem_Icc.mp hj).2; omega)
          have hcU := card_le_card hsubU
          rw [card_union_of_disjoint hdj2, card_union_of_disjoint hdj1] at hcU
          have hdm := layerFanDeltaCount_mono D V q Δ L (show t - 1 ≤ t + 1 by omega)
          have hcle := layerFanDeltaCount_le_pred D V q Δ L (t + 1)
          have hsub1 : shift + layerFanDeltaCount D V q Δ L (t + 1) ≤ r * (t - 1) :=
            tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) (by omega)
          have hr_mul : r * (t + 1) = r * (t - 1) + 2 * r := by
            have : t + 1 = (t - 1) + 2 := by omega
            conv_lhs => rw [this, Nat.mul_add]
            ring
          dsimp only [d_dip] at *; omega
      have hK_ub : K.card ≤ r + d_dip + 2 * Δ := (card_le_card hKLt).trans hLt_ub
      set r_eff := min d_dip q
      have hmin_r : ∀ z ∈ K, r_eff ≤ (outN D K z).card := by
        intro z hz
        have hsplit : outN D V z ⊆ outN D K z ∪ L (t + 1) := fun y hy => by
          rcases mem_union.mp (hKcl z hz hy) with hyK | hyT
          · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ hyT
        have hc := (reg z (hKV hz)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
        dsimp only [r_eff, d_dip]; omega
      have hgt := above_diagonal_all (q := q) (r := r_eff) (min_le_right d_dip q) D K hKne hmin_r
        (free.mono_set hKV)
      dsimp only [r_eff] at hgt
      by_cases hdq : d_dip ≤ q
      · rw [min_eq_left hdq] at hgt
        have hcontra : r + d_dip + 2 * Δ ≤ q * d_dip := by
          zify
          have hqZ : (304 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq304
          have h50Z : 50 * (Δ : ℤ) ≤ (q : ℤ) := by exact_mod_cast h50Δ
          have hdZ : (2 : ℤ) ≤ (d_dip : ℤ) := by exact_mod_cast hd_dip2
          dsimp only [r]; push_cast; nlinarith only [hqZ, h50Z, hdZ]
        omega
      · rw [min_eq_right (by omega)] at hgt
        have hd_le_r : d_dip ≤ r := Nat.sub_le _ _
        have hcontra : r + d_dip + 2 * Δ ≤ q * q := by
          have h1 : r + d_dip + 2 * Δ ≤ 3 * q := by dsimp only [r]; omega
          have h2 : 3 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
          omega
        omega
    have hEt_le_step := hE_step_le t ht1 (by omega) hLt1_ge
    have hcard_ins : (TypeD.filter (fun s => t ≤ s)).card =
        (TypeD.filter (fun s => t + 1 ≤ s)).card + (if t ∈ TypeD then 1 else 0) := by
      by_cases htD : t ∈ TypeD
      · rw [ite_eq_left htD]
        have heq : TypeD.filter (fun s => t ≤ s) = insert t (TypeD.filter (fun s => t + 1 ≤ s)) := by
          ext s; simp only [mem_insert, mem_filter]
          constructor
          · rintro ⟨hsD, hts⟩
            by_cases hse : s = t
            · exact Or.inl hse
            · exact Or.inr ⟨hsD, by omega⟩
          · rintro (rfl | ⟨hsD, hts⟩)
            · exact ⟨htD, le_rfl⟩
            · exact ⟨hsD, by omega⟩
        rw [heq, card_insert_of_notMem (fun h => by have := (mem_filter.mp h).2; omega)]
      · rw [ite_eq_right htD, add_zero]
        congr 1; ext s; simp only [mem_filter]
        constructor
        · rintro ⟨hsD, hts⟩; refine ⟨hsD, ?_⟩
          have : s ≠ t := fun h => htD (h ▸ hsD); omega
        · rintro ⟨hsD, hts⟩; exact ⟨hsD, by omega⟩
    have hEt_le : E t ≤ E (a + 1) + (TypeD.filter (fun s => t ≤ s)).card := by
      have htD_iff : t ∈ TypeD ↔ ¬ HasMinFanDelta D V q Δ (L t) (L (t + 1)) ∧ (L (t + 1)).card < r := by
        dsimp only [TypeD]; rw [mem_filter, mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨⟨ht1, hta⟩, h⟩⟩
      have h1 := hprev.1
      by_cases htD : t ∈ TypeD
      · rw [ite_eq_left (htD_iff.mp htD)] at hEt_le_step
        rw [ite_eq_left htD] at hcard_ins; omega
      · rw [ite_eq_right (fun h => htD (htD_iff.mpr h))] at hEt_le_step
        rw [ite_eq_right htD] at hcard_ins; omega
    refine ⟨hEt_le, fun _ => ⟨hLt1_ge, fun htD => ?_⟩⟩
    have hlt_r : (L (t + 1)).card < r := (mem_filter.mp htD).2.2
    have hcard_eq : (L (t + 1)).card = r - 1 := by omega
    have hEt_2Δ : E t ≤ 2 * Δ := by
      have h1 : (TypeD.filter (fun s => t ≤ s)).card ≤ (3 * Δ) / 5 := by dsimp only [M_kill] at hcnt; omega
      have h3 : E (a + 1) ≤ (3 * Δ + 1) / 4 := hEa1_bound
      omega
    have hLt_le : (L t).card ≤ q + 3 * Δ := by
      have := hLt_le_rE t ht1 (by omega); dsimp only [r] at this; omega
    exact ⟨hcard_eq, hLt_le, hSCC_if_dip (by omega)⟩

set_option maxHeartbeats 1600000 in
/-- **HEADLINE UNCONDITIONAL EVEN-`q` TENT-KERNEL PARABOLIC CONE (`304 ≤ q`):**
For EVERY even `q ≥ 304` and EVERY `Δ ≥ 3` with `(24 * Δ - 4) * (Δ - 1) < q + Δ - 1`,
`CHdegAt q (q + Δ)` holds unconditionally — NO bi-regularity, NO `Route1BConservation`,
NO `Real.log`, NO Padé bounds, and NO `q`-by-`q` lookup tables!

In particular, closes:
- ALL even `Δ = 3` (`q + 3`) from `q ≥ 304` (20× below `EvenSubdiag3Uncond.lean`'s `q ≥ 6000`),
- ALL even `Δ = 4` (`q + 4`) from `q ≥ 304` (brand-new!),
- ALL even `Δ = 5` (`q + 5`) from `q ≥ 462`,
- and the infinite even parabolic cone `Δ ≲ 0.204 √q`. -/
theorem chdegAt_parabolic_tent_even_23 {q Δ : ℕ}
    (heven : Even q) (hq304 : 304 ≤ q) (hΔ3 : 3 ≤ Δ)
    (hcone : (24 * Δ - 4) * (Δ - 1) < q + Δ - 1) :
    CHdegAt q (q + Δ) := by
  classical
  -- Derive `DipKillRegime q Δ` and `q = 2 * a + 2`:
  have h60Δ : 60 * Δ ≤ q := by
    by_cases hΔ5 : Δ ≤ 5
    · omega
    · have h1 : (24 * Δ - 4) * (Δ - 1) < q + Δ := by omega
      have h2 : 60 * Δ + Δ ≤ (24 * Δ - 4) * (Δ - 1) := by
        zify [show 1 ≤ Δ by omega, show 4 ≤ 24 * Δ by omega]
        have : (6 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast (show 6 ≤ Δ by omega)
        nlinarith only [this]
      omega
  have htri_q : (3 * Δ + 1) * (3 * Δ + 2) ≤ 2 * q := by
    by_cases hΔ4 : Δ ≤ 4
    · have : (3 * Δ + 1) * (3 * Δ + 2) ≤ 13 * 14 := Nat.mul_le_mul (by omega) (by omega)
      omega
    · have h1 : (24 * Δ - 4) * (Δ - 1) < q + Δ := by omega
      have h2 : (3 * Δ + 1) * (3 * Δ + 2) + 2 * Δ ≤ 2 * ((24 * Δ - 4) * (Δ - 1)) := by
        zify [show 1 ≤ Δ by omega, show 4 ≤ 24 * Δ by omega]
        have : (5 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast (show 5 ≤ Δ by omega)
        nlinarith only [this]
      omega
  have hreg : DipKillRegime q Δ := ⟨hΔ3, Or.inl ⟨hq304, h60Δ⟩, htri_q⟩
  obtain ⟨_, _, h50Δ, _, _, _, _⟩ := dipKillRegime_basic hreg
  obtain ⟨b, hb_eq⟩ := heven
  set a := b - 1
  have hq_eq : q = 2 * a + 2 := by dsimp only [a]; omega
  -- Unpack `CHdegAt q (q + Δ)` and prune to exact `(q + Δ)`-out-regular `D`:
  intro D₀ V ne deg₀ free₀
  obtain ⟨D, hsubD, reg⟩ := exists_outEq deg₀
  have free : QFree D V q := qfree_sub hsubD free₀
  set r := q + Δ
  set rR : ℝ := (r : ℝ)
  set F_full := parabolicFanN D V q Δ
  set ψ := tentTilt rR F_full
  set g := tentEvenG D V q Δ a
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hrR_gt1 : (1 : ℝ) < rR := by dsimp only [rR, r]; exact_mod_cast (show 1 < q + Δ by omega)
  have hr1_pos : 0 < rR - 1 := by linarith only [hrR_gt1]
  have heps_pos : 0 < 2 / (rR - 1) := by positivity
  have heps_r1 : 2 / (rR - 1) * (rR - 1) = 2 := by field_simp [hr1_pos.ne']
  -- Positivity of `tentEvenSZ v`:
  have hP_ne : ∀ v ∈ V, (puncture D V v (a + 1)).Nonempty := fun v hv => by
    have hsub : outN D V v ⊆ puncture D V v (a + 1) := fun u hu => by
      have h1 : u ∈ bfs D V v 1 := by rwa [bfs_one_eq_outN free (by omega) hv]
      exact mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, h1⟩
    exact (card_pos.mp (by rw [reg v hv]; omega)).mono hsub
  have hSZ_pos : ∀ v ∈ V, 0 < tentEvenSZ D V q Δ a v := fun v hv =>
    tentEvenSZ_pos hr2 (hP_ne v hv)
  -- Apply `tent_even_walk_order_redist`!
  refine tent_even_walk_order_redist (D := D) (V := V) (q := q) (a := a) (r := r) (ψ := ψ) (g := g)
    hq_eq ne free (fun w _ => tentTilt_pos hrR_gt1 w) (fun v hv => hSZ_pos v hv) (fun v hv => ?_)
  rw [tent_sum_one_add, tent_sum_one_add]
  set SZv : ℝ := tentEvenSZ D V q Δ a v
  set SMv : ℝ := tentEvenSM D V q Δ a v
  set SDv : ℝ := 2 * ∑ u ∈ puncture D V v a, ψ u * g u + ∑ u ∈ puncture D V v (a + 1), ψ u * g u
  have hSD_nn : 0 ≤ SDv := add_nonneg
    (mul_nonneg zero_le_two (sum_nonneg fun u _ => mul_nonneg (tentTilt_pos hrR_gt1 u).le (tentEvenG_nonneg hr2)))
    (sum_nonneg fun u _ => mul_nonneg (tentTilt_pos hrR_gt1 u).le (tentEvenG_nonneg hr2))
  -- Target is `SZv * g v < SMv + SDv`:
  suffices hgoal : SZv * g v < SMv + SDv by
    dsimp only [SMv, tentEvenSM, SZv, tentEvenSZ, SDv, rR, r, F_full, ψ, g] at hgoal ⊢
    linarith only [hgoal]
  -- **Case 1:** `v ∉ F_full ∧ 6 < SMv` (automatic donor clearance!):
  by_cases hCase1 : v ∉ F_full ∧ 6 < SMv
  · have hauto := tentEven_donor_auto hr2 hCase1.1 (hSZ_pos v hv) hCase1.2
    linarith only [hauto, hSD_nn]
  -- Otherwise `g v = 0`, so we just prove `0 < SMv + SDv`!
  have hgv0 : g v = 0 := tentEvenG_eq_zero_of_le hr2 (hSZ_pos v hv) (by
    by_cases hvF : v ∈ F_full
    · exact Or.inl hvF
    · exact Or.inr (le_of_not_gt fun hgt => hCase1 ⟨hvF, hgt⟩))
  rw [hgv0, mul_zero]
  -- Set up canonical layer system `L := pbjLayer D V q Δ v` and `shift`:
  have hL_raw := tentEven_pbj_layer_props hq_eq hreg free reg hv
  dsimp only at hL_raw
  set L : ℕ → Finset ℕ := pbjLayer D V q Δ v
  set shift : ℕ := if v ∈ F_full then (outN D (pbjFanN D V q Δ v) v).card else 0
  set extra_int : ℕ := if shift = 0 then 0 else shift - 1
  obtain ⟨hshift_le, hsubL, hdisjL, hstepL, hparentL, hL1_card, hL_punc, hfloorL, hnf_bd, hf_bd⟩ := hL_raw
  change shift ≤ Δ at hshift_le
  change (L 1).card = r - shift at hL1_card
  change ∀ s, 1 ≤ s → s ≤ a + 2 → r * s - shift - layerFanDeltaCount D V q Δ L s ≤ ((Icc 1 s).biUnion L).card at hfloorL
  -- Define excess `E(s)` for `1 ≤ s ≤ a + 2`:
  let E : ℕ → ℕ := fun s => ((Icc 1 s).biUnion L).card - (r * s - shift - layerFanDeltaCount D V q Δ L s)
  have hE_eq : ∀ s, 1 ≤ s → s ≤ a + 2 →
      ((Icc 1 s).biUnion L).card = r * s - shift - layerFanDeltaCount D V q Δ L s + E s := fun s hs1 hss => by
    dsimp only [E]; have := hfloorL s hs1 hss; omega
  -- Define `s_miss k := (r - 1) * D(k + 1) - |U_k ∩ F_full| - extra_int`:
  let D_cnt : ℕ → ℝ := fun k => (layerFanDeltaCount D V q Δ L k : ℝ)
  let s_miss : ℕ → ℝ := fun k =>
    (((r - 1 : ℕ) : ℝ)) * D_cnt (k + 1) - (((Icc 1 k).biUnion L ∩ F_full).card : ℝ) - (extra_int : ℝ)
  -- Unified baseline lower bound on `SMv` from `tent_even_margin_nonfan` / `tent_even_margin_fan`!
  have hSM_lb : 1 + 2 * ((E a : ℝ) + (E (a + 1) : ℝ) + (E (a + 2) : ℝ)) -
      (2 / (rR - 1)) * (2 * s_miss a + s_miss (a + 1)) ≤ SMv := by
    have hD_mono : D_cnt a ≤ D_cnt (a + 1) := by
      dsimp only [D_cnt]; exact_mod_cast layerFanDeltaCount_mono D V q Δ L (by omega)
    have hD1_le : D_cnt (a + 1) ≤ (a : ℝ) + 1 := by
      dsimp only [D_cnt]
      have : layerFanDeltaCount D V q Δ L (a + 1) ≤ a + 1 := by
        have := layerFanDeltaCount_le_pred D V q Δ L (a + 1); omega
      exact_mod_cast this
    have hD2_le : D_cnt (a + 2) ≤ (a : ℝ) + 2 := by
      dsimp only [D_cnt]
      have : layerFanDeltaCount D V q Δ L (a + 2) ≤ a + 2 := by
        have := layerFanDeltaCount_le_pred D V q Δ L (a + 2); omega
      exact_mod_cast this
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = rR - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; dsimp only [rR]; push_cast; ring
    have hqR_eq : (((q * r : ℕ) : ℝ) - 1) = (2 * (a : ℝ) + 2) * rR - 1 := by
      rw [Nat.cast_mul, hq_eq]; dsimp only [rR]; push_cast; ring
    have hSZ_exp : SZv = 2 * (((puncture D V v a).card : ℝ) +
          2 / (rR - 1) * ((puncture D V v a ∩ F_full).card : ℝ)) +
        (((puncture D V v (a + 1)).card : ℝ) +
          2 / (rR - 1) * ((puncture D V v (a + 1) ∩ F_full).card : ℝ)) := by
      dsimp only [SZv, tentEvenSZ, rR, r, F_full]; rw [tentTilt_sum, tentTilt_sum]
    have hU_sub_ge : ∀ k, a ≤ k → k ≤ a + 2 →
        rR * (k : ℝ) - (shift : ℝ) - D_cnt k + (E k : ℝ) ≤ (((Icc 1 k).biUnion L).card : ℝ) := by
      intro k hk1 hk2
      have h1 := hE_eq k (by omega) hk2
      have hcle : layerFanDeltaCount D V q Δ L k ≤ k := by
        have := layerFanDeltaCount_le_pred D V q Δ L k; omega
      have hsub1 : shift + layerFanDeltaCount D V q Δ L k ≤ r * k :=
        tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) (by omega)
      have hcast : ((r * k - shift - layerFanDeltaCount D V q Δ L k + E k : ℕ) : ℝ) =
          (((Icc 1 k).biUnion L).card : ℝ) := by exact_mod_cast h1.symm
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul] at hcast
      dsimp only [rR, D_cnt]; linarith only [hcast]
    by_cases hvF : v ∈ F_full
    · obtain ⟨hkv1, hf_s⟩ := hf_bd hvF
      have hextra_eq : (extra_int : ℝ) = (shift : ℝ) - 1 := by
        dsimp only [extra_int]; rw [ite_eq_right (by omega : shift ≠ 0), Nat.cast_sub hkv1]; push_cast; ring
      have hψ_eq : ψ v = 1 + 2 / (rR - 1) := by dsimp only [ψ, tentTilt]; rw [ite_eq_left hvF]
      have hP : ∀ k, a ≤ k → k ≤ a + 2 →
          rR * (k : ℝ) + ((k : ℝ) - 1) - D_cnt k ≤ ((puncture D V v k).card : ℝ) - (E k : ℝ) := by
        intro k hk1 hk2
        have h1 := hU_sub_ge k hk1 hk2
        have h2 : (((Icc 1 k).biUnion L).card : ℝ) + ((shift + k - 1 : ℕ) : ℝ) ≤
            ((puncture D V v k).card : ℝ) := by exact_mod_cast (hf_s k (by omega) hk2).1
        rw [Nat.cast_sub (by omega : 1 ≤ shift + k), Nat.cast_add, Nat.cast_one] at h2
        linarith only [h1, h2]
      have hF : ∀ k, a ≤ k → k ≤ a + 1 →
          (k : ℝ) + (rR - 1) * D_cnt (k + 1) ≤ ((puncture D V v k ∩ F_full).card : ℝ) + s_miss k := by
        intro k hk1 hk2
        have h2 : (((Icc 1 k).biUnion L ∩ F_full).card : ℝ) + ((shift + k - 1 : ℕ) : ℝ) ≤
            ((puncture D V v k ∩ F_full).card : ℝ) := by exact_mod_cast (hf_s k (by omega) (by omega)).2
        rw [Nat.cast_sub (by omega : 1 ≤ shift + k), Nat.cast_add, Nat.cast_one] at h2
        dsimp only [s_miss]; rw [hr1_cast, hextra_eq]; linarith only [h2]
      have hm := tent_even_margin_fan (a := a) (r := rR) (ε := 2 / (rR - 1))
        (P := fun k => ((puncture D V v k).card : ℝ) - (E k : ℝ))
        (F := fun k => ((puncture D V v k ∩ F_full).card : ℝ) + s_miss k)
        (D := D_cnt) heps_pos.le heps_r1 hP hF hD_mono hD1_le hD2_le
      have hSM_eq : SMv = SZv - (1 + 2 / (rR - 1)) * (3 * ((2 * (a : ℝ) + 2) * rR - 1) -
          2 * ((puncture D V v (a + 2)).card : ℝ) - ((puncture D V v (a + 1)).card : ℝ)) := by
        dsimp only [SMv, tentEvenSM]; change SZv - ψ v * _ = _; rw [hψ_eq, hqR_eq]
      have hE_nn : (0 : ℝ) ≤ (2 / (rR - 1)) * (2 * (E (a + 2) : ℝ) + (E (a + 1) : ℝ)) := by positivity
      rw [hSM_eq, hSZ_exp]; linarith only [hm, hE_nn]
    · have hsh0 : shift = 0 := by dsimp only [shift]; rw [ite_eq_right hvF]
      have hex0 : extra_int = 0 := by dsimp only [extra_int]; rw [ite_eq_left hsh0]
      have hψ_eq : ψ v = 1 := by dsimp only [ψ, tentTilt]; rw [ite_eq_right hvF]
      have hP : ∀ k, a ≤ k → k ≤ a + 2 →
          rR * (k : ℝ) - D_cnt k ≤ ((puncture D V v k).card : ℝ) - (E k : ℝ) := by
        intro k hk1 hk2
        have h1 := hU_sub_ge k hk1 hk2
        have h2 : (((Icc 1 k).biUnion L).card : ℝ) ≤ ((puncture D V v k).card : ℝ) := by
          exact_mod_cast (hnf_bd hvF k (by omega) hk2).1
        rw [hsh0, Nat.cast_zero, sub_zero] at h1; linarith only [h1, h2]
      have hF : ∀ k, a ≤ k → k ≤ a + 1 →
          (rR - 1) * D_cnt (k + 1) ≤ ((puncture D V v k ∩ F_full).card : ℝ) + s_miss k := by
        intro k hk1 hk2
        have h2 : (((Icc 1 k).biUnion L ∩ F_full).card : ℝ) ≤ ((puncture D V v k ∩ F_full).card : ℝ) := by
          exact_mod_cast (hnf_bd hvF k (by omega) (by omega)).2
        dsimp only [s_miss]; rw [hr1_cast, hex0, Nat.cast_zero, sub_zero]; linarith only [h2]
      have hm := tent_even_margin_nonfan (a := a) (r := rR) (ε := 2 / (rR - 1))
        (P := fun k => ((puncture D V v k).card : ℝ) - (E k : ℝ))
        (F := fun k => ((puncture D V v k ∩ F_full).card : ℝ) + s_miss k)
        (D := D_cnt) heps_pos.le heps_r1 hP hF hD_mono
      have hSM_eq : SMv = SZv - (3 * ((2 * (a : ℝ) + 2) * rR - 1) -
          2 * ((puncture D V v (a + 2)).card : ℝ) - ((puncture D V v (a + 1)).card : ℝ)) := by
        dsimp only [SMv, tentEvenSM]; change SZv - ψ v * _ = _; rw [hψ_eq, one_mul, hqR_eq]
      rw [hSM_eq, hSZ_exp]; linarith only [hm]
  -- Decompose `s_miss k` into drop-base shortages MINUS non-drop `F_full` tilt!
  set D_all_a := (Icc 1 a).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
  set D_all_b := (Icc 1 (a + 1)).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
  set ND_a := (Icc 1 a).filter (fun j => ¬ HasMinFanDelta D V q Δ (L j) (L (j + 1)))
  have hs_miss_decomp :
      2 * s_miss a + s_miss (a + 1) ≤
        3 * (∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) - (extra_int : ℝ)) +
        (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) -
        3 * ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) := by
    have hsplit_k : ∀ k, 1 ≤ k → k ≤ a + 1 →
        s_miss k = ∑ j ∈ (Icc 1 k).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1))),
            (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          ∑ j ∈ (Icc 1 k).filter (fun j => ¬ HasMinFanDelta D V q Δ (L j) (L (j + 1))),
            ((L j ∩ F_full).card : ℝ) - (extra_int : ℝ) := by
      intro k hk1 hkk
      have hdjF : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) (fun j => L j ∩ F_full) :=
        fun i hi j hj hne => (hdisjL i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne).mono inter_subset_left inter_subset_left
      have hbi_eq : (Icc 1 k).biUnion L ∩ F_full = (Icc 1 k).biUnion (fun j => L j ∩ F_full) := by
        ext x; simp only [mem_inter, mem_biUnion]; constructor
        · rintro ⟨⟨j, hj, hxj⟩, hxF⟩; exact ⟨j, hj, hxj, hxF⟩
        · rintro ⟨j, hj, hxj, hxF⟩; exact ⟨⟨j, hj, hxj⟩, hxF⟩
      have hcard_F : (((Icc 1 k).biUnion L ∩ F_full).card : ℝ) =
          ∑ j ∈ Icc 1 k, ((L j ∩ F_full).card : ℝ) := by rw [hbi_eq, card_biUnion hdjF, Nat.cast_sum]
      have hpart := (sum_filter_add_sum_filter_not (Icc 1 k)
        (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1))) (fun j => ((L j ∩ F_full).card : ℝ))).symm
      have hD_eq : D_cnt (k + 1) =
          (((Icc 1 k).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))).card : ℝ) := by
        dsimp only [D_cnt]; unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
      have hsum_const : ∑ _j ∈ (Icc 1 k).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1))),
          ((r - 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) * D_cnt (k + 1) := by
        rw [sum_const, nsmul_eq_mul, hD_eq, mul_comm]
      dsimp only [s_miss]
      rw [hcard_F, hpart, sum_sub_distrib, hsum_const]; ring
    have ha_eq := hsplit_k a (by omega) (by omega)
    have hb_eq := hsplit_k (a + 1) (by omega) le_rfl
    have hIcc_b : Icc 1 (a + 1) = insert (a + 1) (Icc 1 a) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have ha1_not : a + 1 ∉ Icc 1 a := fun h => by have := (mem_Icc.mp h).2; omega
    have hDb_sum : ∑ j ∈ D_all_b, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) ≤
        ∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) +
        (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) := by
      dsimp only [D_all_b, D_all_a]
      rw [hIcc_b, filter_insert]
      by_cases hf : HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2))
      · rw [ite_eq_left hf, ite_eq_left hf,
            sum_insert (fun h => ha1_not (mem_filter.mp h).1)]
        have hsh := tentEven_drop_shortage_le (by omega) hf
        linarith only [hsh]
      · rw [ite_eq_right hf, ite_eq_right hf, add_zero]
    have hNDb_sum : ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) ≤
        ∑ j ∈ (Icc 1 (a + 1)).filter (fun j => ¬ HasMinFanDelta D V q Δ (L j) (L (j + 1))),
          ((L j ∩ F_full).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc_right (by omega)))
        fun _ _ _ => Nat.cast_nonneg _
    linarith only [ha_eq, hb_eq, hDb_sum, hNDb_sum]
  -- Universal rough upper bound `2 * s_miss a + s_miss (a + 1) ≤ (3 * a + 1) * (Δ - 2) - 3 * ∑_{ND_a} |L j ∩ F_full|`:
  have hrough_drop : ∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) ≤
      (a : ℝ) * ((Δ - 2 : ℕ) : ℝ) := by
    have h1 : ∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) ≤
        ∑ _j ∈ D_all_a, ((Δ - 2 : ℕ) : ℝ) :=
      sum_le_sum fun j hj => tentEven_drop_shortage_le (by omega) (mem_filter.mp hj).2
    rw [sum_const, nsmul_eq_mul] at h1
    have hcard : D_all_a.card ≤ a := by
      have := card_le_card (filter_subset (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1))) (Icc 1 a))
      rw [Nat.card_Icc] at this; dsimp only [D_all_a]; omega
    have h2 : (D_all_a.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hcard
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (Δ - 2))
    linarith only [h1, h3]
  have hrough_cost : (2 / (rR - 1)) * (3 * ((a : ℝ) * ((Δ - 2 : ℕ) : ℝ)) + ((Δ - 2 : ℕ) : ℝ)) <
      3 * ((Δ - 2 : ℕ) : ℝ) := by
    have hnum : 2 * (3 * (a : ℝ) + 1) < 3 * (rR - 1) := by
      have : 2 * (3 * a + 1) < 3 * (r - 1) := by dsimp only [r]; omega
      have hR : ((2 * (3 * a + 1) : ℕ) : ℝ) < ((3 * (r - 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at hR
      dsimp only [rR]; push_cast at hR ⊢; linarith only [hR]
    have hΔ2_pos : (0 : ℝ) < ((Δ - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Δ - 2 by omega)
    have h1 : (2 / (rR - 1)) * (3 * ((a : ℝ) * ((Δ - 2 : ℕ) : ℝ)) + ((Δ - 2 : ℕ) : ℝ)) =
        (2 * (3 * (a : ℝ) + 1)) * ((Δ - 2 : ℕ) : ℝ) / (rR - 1) := by ring
    rw [h1, div_lt_iff₀ hr1_pos]
    nlinarith only [hnum, hΔ2_pos]
  -- **Case 2:** Large excess `3 * Δ ≤ 2 * (E a + E (a + 1) + E (a + 2))` — 10-line zero-donor kill!
  by_cases hCase2 : 3 * Δ ≤ 2 * (E a + E (a + 1) + E (a + 2))
  · have hND_nn : 0 ≤ ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hite_le : (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) ≤
        ((Δ - 2 : ℕ) : ℝ) := by split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
    have hex_nn : (0 : ℝ) ≤ (extra_int : ℝ) := Nat.cast_nonneg _
    have hs_le : 2 * s_miss a + s_miss (a + 1) ≤ 3 * ((a : ℝ) * ((Δ - 2 : ℕ) : ℝ)) + ((Δ - 2 : ℕ) : ℝ) := by
      linarith only [hs_miss_decomp, hrough_drop, hite_le, hND_nn, hex_nn]
    have hcost_lt : (2 / (rR - 1)) * (2 * s_miss a + s_miss (a + 1)) < 3 * ((Δ - 2 : ℕ) : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs_le heps_pos.le) hrough_cost
    have hE_ge : (3 * Δ : ℝ) ≤ 2 * ((E a : ℝ) + (E (a + 1) : ℝ) + (E (a + 2) : ℝ)) := by
      have : ((3 * Δ : ℕ) : ℝ) ≤ ((2 * (E a + E (a + 1) + E (a + 2)) : ℕ) : ℝ) := by exact_mod_cast hCase2
      push_cast at this; linarith only [this]
    have hΔ2_le : ((Δ - 2 : ℕ) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast Nat.sub_le Δ 2
    linarith only [hSM_lb, hcost_lt, hE_ge, hΔ2_le, hSD_nn]
  -- **Case 3:** `2 * (E a + E (a + 1) + E (a + 2)) < 3 * Δ`!
  -- First prove `r - 1 ≤ (L (a + 2)).card` and `E (a + 1) ≤ (3 * Δ + 1) / 4`:
  have hEa2_le : E (a + 2) ≤ 2 * Δ := by omega
  have hL_a2_ge : r - 1 ≤ (L (a + 2)).card := by
    by_contra hlt
    have hnoDip : TentHasClosedSinkSCC D V (L (a + 1)) (L (a + 2)) := by
      by_contra hnoSCC
      exact no_sinkSCC_nonfan_dip_contra_gen (t := a + 1) hreg free reg hshift_le
        (fun i hi1 hit => hsubL i hi1 (by omega))
        (fun i j hi1 hit hj1 hjt hne => hdisjL i j hi1 (by omega) hj1 (by omega) hne)
        (fun i hi1 hit x hx => hstepL i hi1 (by omega) x hx)
        (fun s hs1 hsm => hfloorL s hs1 (by omega))
        (by omega) (by omega)
        (by change (L (a + 2)).card ≤ q + Δ - 1; dsimp only [r] at hlt; omega)
        (by
          have hE2 := hE_eq (a + 2) (by omega) le_rfl
          change ((Icc 1 (a + 2)).biUnion L).card ≤ (q + Δ) * (a + 2) - shift - layerFanDeltaCount D V q Δ L (a + 2) + 2 * Δ
          dsimp only [r] at hE2; omega)
        hnoSCC
    have hLa1_le_2q : (L (a + 1)).card ≤ 2 * q := by
      have h1 := hE_eq (a + 1) (by omega) (by omega)
      have h2 := hfloorL a (by omega) (by omega)
      have hcard_split : ((Icc 1 (a + 1)).biUnion L).card = ((Icc 1 a).biUnion L).card + (L (a + 1)).card := by
        have hI : Icc 1 (a + 1) = insert (a + 1) (Icc 1 a) := by ext j; simp only [mem_Icc, mem_insert]; omega
        rw [hI, biUnion_insert, card_union_of_disjoint]
        · omega
        · rw [Finset.disjoint_biUnion_right]; intro j hj
          exact hdisjL (a + 1) j (by omega) (by omega) (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
            (by have := (mem_Icc.mp hj).2; omega)
      have hdm := layerFanDeltaCount_mono D V q Δ L (show a ≤ a + 1 by omega)
      have hcle := layerFanDeltaCount_le_pred D V q Δ L (a + 1)
      have hsub1 : shift + layerFanDeltaCount D V q Δ L (a + 1) ≤ r * a :=
        tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) (by omega)
      have hr_mul : r * (a + 1) = r * a + r := by ring
      omega
    exact hlt (tke_no_deep_dip_of_SCC (by omega) free reg (hsubL (a + 1) (by omega) (by omega))
      hLa1_le_2q hnoDip)
  have hEa1_le_step : E (a + 1) ≤ E (a + 2) + 1 := by
    have h1 := hE_eq (a + 1) (by omega) (by omega)
    have h2 := hE_eq (a + 2) (by omega) le_rfl
    have hcard_split : ((Icc 1 (a + 2)).biUnion L).card = ((Icc 1 (a + 1)).biUnion L).card + (L (a + 2)).card := by
      have hI : Icc 1 (a + 2) = insert (a + 2) (Icc 1 (a + 1)) := by ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hI, biUnion_insert, card_union_of_disjoint]
      · omega
      · rw [Finset.disjoint_biUnion_right]; intro j hj
        exact hdisjL (a + 2) j (by omega) le_rfl (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
          (by have := (mem_Icc.mp hj).2; omega)
    have hcle := layerFanDeltaCount_le_pred D V q Δ L (a + 2)
    have hsub1 : shift + layerFanDeltaCount D V q Δ L (a + 2) ≤ r * (a + 1) :=
      tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) (by omega)
    have hr_mul : r * (a + 2) = r * (a + 1) + r := by ring
    have hstep_c := layerFanDeltaCount_succ_le D V q Δ L (a + 1)
    change layerFanDeltaCount D V q Δ L (a + 2) ≤ _ at hstep_c
    have hmono_c := layerFanDeltaCount_mono D V q Δ L (show a + 1 ≤ a + 2 by omega)
    omega
  have hEa1_bound : E (a + 1) ≤ (3 * Δ + 1) / 4 := by omega
  set TypeD := (Icc 1 a).filter (fun t => ¬ HasMinFanDelta D V q Δ (L t) (L (t + 1)) ∧ (L (t + 1)).card < r)
  set M_kill := (3 * Δ) / 5 + 1
  have hdown := tentEven_downward_dip_kill hq_eq hreg free reg hshift_le hsubL hdisjL hstepL
    hL1_card hfloorL hEa1_bound
  dsimp only at hdown
  -- Helper: donation lower bound from ANY subset `S_nd ⊆ ND_a` (disjoint from `D_all_a`!):
  have hSD_split : ∀ S_nd ⊆ ND_a,
      3 * ∑ j ∈ D_all_a, ∑ z ∈ L j \ F_full, g z +
      3 * ∑ j ∈ S_nd, ∑ z ∈ L j \ F_full, g z ≤ SDv := by
    intro S_nd hSnd
    have hdj_D_S : Disjoint D_all_a S_nd := disjoint_left.mpr fun j h1 h2 =>
      (mem_filter.mp (hSnd h2)).2 (mem_filter.mp h1).2
    set U_don := (D_all_a ∪ S_nd).biUnion (fun j => L j \ F_full)
    have hU_sub_a : U_don ⊆ puncture D V v a := biUnion_subset.mpr fun j hj => by
      have hjI : j ∈ Icc 1 a := by
        rcases mem_union.mp hj with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp (hSnd h2)).1
      exact sdiff_subset.trans ((subset_biUnion_of_mem L hjI).trans (hL_punc a (by omega) (by omega)))
    have hU_sub_b : U_don ⊆ puncture D V v (a + 1) := hU_sub_a.trans (puncture_mono (by omega))
    have hdj_U : Set.PairwiseDisjoint ((D_all_a ∪ S_nd : Finset ℕ) : Set ℕ) (fun j => L j \ F_full) := by
      intro i hi j hj hne
      have hiI : i ∈ Icc 1 a := by
        rcases mem_union.mp (Finset.mem_coe.mp hi) with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp (hSnd h2)).1
      have hjI : j ∈ Icc 1 a := by
        rcases mem_union.mp (Finset.mem_coe.mp hj) with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp (hSnd h2)).1
      exact (hdisjL i j (mem_Icc.mp hiI).1 (by have := (mem_Icc.mp hiI).2; omega)
        (mem_Icc.mp hjI).1 (by have := (mem_Icc.mp hjI).2; omega) hne).mono sdiff_subset sdiff_subset
    have hψ1_U : ∀ z ∈ U_don, ψ z * g z = g z := fun z hz => by
      obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hz
      have hψ1 : ψ z = 1 := by dsimp only [ψ, tentTilt]; rw [ite_eq_right (mem_sdiff.mp hzj).2]
      rw [hψ1, one_mul]
    have hsum_U : ∑ z ∈ U_don, ψ z * g z =
        ∑ j ∈ D_all_a, ∑ z ∈ L j \ F_full, g z + ∑ j ∈ S_nd, ∑ z ∈ L j \ F_full, g z := by
      rw [sum_congr rfl hψ1_U, sum_biUnion hdj_U, sum_union hdj_D_S]
    have h1 : ∑ z ∈ U_don, ψ z * g z ≤ ∑ u ∈ puncture D V v a, ψ u * g u :=
      sum_le_sum_of_subset_of_nonneg hU_sub_a fun u _ _ =>
        mul_nonneg (tentTilt_pos hrR_gt1 u).le (tentEvenG_nonneg hr2)
    have h2 : ∑ z ∈ U_don, ψ z * g z ≤ ∑ u ∈ puncture D V v (a + 1), ψ u * g u :=
      sum_le_sum_of_subset_of_nonneg hU_sub_b fun u _ _ =>
        mul_nonneg (tentTilt_pos hrR_gt1 u).le (tentEvenG_nonneg hr2)
    dsimp only [SDv]; linarith only [hsum_U, h1, h2]
  -- **Subcase 3a:** `M_kill ≤ TypeD.card` — top `M_kill - 1` TypeD layers alone kill `v`!
  by_cases hSub3a : M_kill ≤ TypeD.card
  · set TopD' := TypeD.filter (fun t => (TypeD.filter (fun s => t ≤ s)).card < M_kill)
    have hTopD'_sub_ND : TopD' ⊆ ND_a := fun t ht => by
      have htD : t ∈ TypeD := (mem_filter.mp ht).1
      exact mem_filter.mpr ⟨(mem_filter.mp htD).1, (mem_filter.mp htD).2.1⟩
    have hTopD'_ge : (3 * Δ) / 5 ≤ TopD'.card := by
      have := tke_top_elements_card (S := TypeD) (m_kill := M_kill) (by dsimp only [M_kill]; omega) hSub3a
      dsimp only [TopD', M_kill] at this ⊢; omega
    have hprofit_sum : (5 : ℝ) * (TopD'.card : ℝ) ≤
        3 * (2 / (rR - 1)) * ∑ j ∈ TopD', ((L j ∩ F_full).card : ℝ) +
        3 * ∑ j ∈ TopD', ∑ z ∈ L j \ F_full, g z := by
      have hpt : ∀ j ∈ TopD', (5 : ℝ) ≤ 3 * (2 / (rR - 1)) * ((L j ∩ F_full).card : ℝ) +
          3 * ∑ z ∈ L j \ F_full, g z := by
        intro j hj
        obtain ⟨hjD, hcnt_j⟩ := mem_filter.mp hj
        obtain ⟨hjI, hnotF, hlt_r⟩ := mem_filter.mp hjD
        have hj1 := (mem_Icc.mp hjI).1
        have hja := (mem_Icc.mp hjI).2
        have hdn := hdown (a + 1 - j) (by omega) (by rwa [show a + 1 - (a + 1 - j) = j by omega])
        rw [show a + 1 - (a + 1 - j) = j by omega] at hdn
        obtain ⟨hcard_eq, hLj_le, hSCC⟩ := (hdn.2 hja).2 hjD
        exact tentEven_nonDrop_profit hq_eq hreg free reg (hsubL j hj1 (by omega))
          (hsubL (j + 1) (by omega) (by omega)) (hdisjL j (j + 1) hj1 (by omega) (by omega) (by omega) (by omega))
          hnotF (Or.inr (Or.inl ⟨hLj_le, hcard_eq, hSCC⟩))
      have hs := sum_le_sum hpt
      rw [sum_const, nsmul_eq_mul, mul_comm, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
      exact hs
    have hSD_le := hSD_split TopD' hTopD'_sub_ND
    have hD_nn : 0 ≤ ∑ j ∈ D_all_a, ∑ z ∈ L j \ F_full, g z :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => tentEvenG_nonneg hr2
    have hTopF_le : ∑ j ∈ TopD', ((L j ∩ F_full).card : ℝ) ≤ ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hTopD'_sub_ND fun _ _ _ => Nat.cast_nonneg _
    have hite_le : (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) ≤
        ((Δ - 2 : ℕ) : ℝ) := by split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
    have hex_nn : (0 : ℝ) ≤ (extra_int : ℝ) := Nat.cast_nonneg _
    have hE_nn : (0 : ℝ) ≤ 2 * ((E a : ℝ) + (E (a + 1) : ℝ) + (E (a + 2) : ℝ)) := by positivity
    have h5_gt : 3 * ((Δ - 2 : ℕ) : ℝ) ≤ 5 * (TopD'.card : ℝ) := by
      have hnat : 3 * (Δ - 2) ≤ 5 * TopD'.card := by omega
      have hR : ((3 * (Δ - 2) : ℕ) : ℝ) ≤ ((5 * TopD'.card : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR; linarith only [hR]
    have hs_mul := mul_le_mul_of_nonneg_left hs_miss_decomp heps_pos.le
    have hTopF_mul := mul_le_mul_of_nonneg_left hTopF_le (by positivity : (0 : ℝ) ≤ 3 * (2 / (rR - 1)))
    have hrough_mul : (2 / (rR - 1)) * (3 * (∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          (extra_int : ℝ)) + (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0)) <
        3 * ((Δ - 2 : ℕ) : ℝ) := by
      have h1 : 3 * (∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) - (extra_int : ℝ)) +
            (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) ≤
          3 * ((a : ℝ) * ((Δ - 2 : ℕ) : ℝ)) + ((Δ - 2 : ℕ) : ℝ) := by
        linarith only [hrough_drop, hite_le, hex_nn]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 heps_pos.le) hrough_cost
    linarith only [hSM_lb, hs_mul, hrough_mul, hTopF_mul, hprofit_sum, hSD_le, hD_nn, hE_nn, h5_gt]
  -- **Subcase 3b:** `TypeD.card < M_kill` — `hdown` covers EVERY layer `1 .. a`!
  have hTypeD_lt : TypeD.card < M_kill := lt_of_not_ge hSub3a
  have hE_all_le : ∀ s, 1 ≤ s → s ≤ a + 2 →
      ((Icc 1 s).biUnion L).card ≤ r * s - shift - layerFanDeltaCount D V q Δ L s + 2 * Δ := by
    intro s hs1 hss
    have hEs : E s ≤ 2 * Δ := by
      by_cases hs2 : s = a + 2
      · subst hs2; exact hEa2_le
      · have hdn := hdown (a + 1 - s) (by omega)
          (lt_of_le_of_lt (card_le_card (filter_subset _ TypeD)) hTypeD_lt)
        rw [show a + 1 - (a + 1 - s) = s by omega] at hdn
        have h1 : (TypeD.filter (fun k => s ≤ k)).card ≤ (3 * Δ) / 5 := by
          have := card_le_card (filter_subset (fun k => s ≤ k) TypeD)
          dsimp only [M_kill] at hTypeD_lt; omega
        have hdn1 : E s ≤ E (a + 1) + (TypeD.filter (fun k => s ≤ k)).card := hdn.1
        omega
    have := hE_eq s hs1 hss; omega
  have hnoDeep_all : ∀ s, 2 ≤ s → s ≤ a + 2 → r - 1 ≤ (L s).card := by
    intro s hs2 hss
    by_cases hs_top : s = a + 2
    · subst hs_top; exact hL_a2_ge
    · have hdn := hdown (a + 1 - (s - 1)) (by omega)
        (lt_of_le_of_lt (card_le_card (filter_subset _ TypeD)) hTypeD_lt)
      rw [show a + 1 - (a + 1 - (s - 1)) = s - 1 by omega, show s - 1 + 1 = s by omega] at hdn
      exact (hdn.2 (by omega)).1
  -- Define `S_ex`, `TypeN`, `TypeSF`, `BadNonDrop`, `Cuts`:
  set S_ex := (Icc 2 (a + 1)).filter (fun s =>
    r - (if HasMinFanDelta D V q Δ (L (s - 1)) (L s) then 1 else 0) < (L s).card)
  set TypeN := (Icc 1 a).filter (fun j =>
    ¬ HasMinFanDelta D V q Δ (L j) (L (j + 1)) ∧ q ≤ (L j ∩ F_full).card)
  set TypeSF := (Icc 1 a).filter (fun j =>
    ¬ HasMinFanDelta D V q Δ (L j) (L (j + 1)) ∧
    ∃ y ∈ L (j + 1), IsSuperFanPlus D V q Δ (insert y (L j)) ((L (j + 1)).erase y))
  set BadNonDrop := TypeD ∪ TypeN ∪ TypeSF
  set Cuts := (S_ex.image (fun s => s - 1) ∩ Icc 1 a) ∪ BadNonDrop
  have hBad_sub_ND : BadNonDrop ⊆ ND_a := by
    intro j hj
    rcases mem_union.mp hj with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2.1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h2).1, (mem_filter.mp h2).2.1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h3).2.1⟩
  -- Exact telescoping `S_ex.card ≤ E (a + 1) + TypeD.card`:
  have hSex_le : S_ex.card ≤ E (a + 1) + TypeD.card := by
    have hdj_all : Set.PairwiseDisjoint (Icc 1 (a + 1) : Set ℕ) L := fun i hi j hj hne =>
      hdisjL i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
        (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
    have hcard_tot : ((Icc 1 (a + 1)).biUnion L).card = (L 1).card + ∑ s ∈ Icc 2 (a + 1), (L s).card := by
      rw [card_biUnion hdj_all]
      have hI : Icc 1 (a + 1) = insert 1 (Icc 2 (a + 1)) := by ext j; simp only [mem_Icc, mem_insert]; omega
      rw [hI, sum_insert (by simp only [mem_Icc]; omega)]
    -- At every `s ∈ Icc 2 (a + 1)`, `(L s).card + drop(s-1) + 1_{s-1 ∈ TypeD} ≥ r + 1_{s ∈ S_ex}`!
    have hpt_Z : ∀ s ∈ Icc 2 (a + 1),
        (r : ℤ) - (if HasMinFanDelta D V q Δ (L (s - 1)) (L s) then 1 else 0) +
          (if s ∈ S_ex then (1 : ℤ) else 0) - (if s - 1 ∈ TypeD then (1 : ℤ) else 0) ≤ ((L s).card : ℤ) := by
      intro s hs
      obtain ⟨hs2, hsb⟩ := mem_Icc.mp hs
      have hge := hnoDeep_all s hs2 (by omega)
      by_cases hfan : HasMinFanDelta D V q Δ (L (s - 1)) (L s)
      · have hnotD : s - 1 ∉ TypeD := fun h => by
          have := (mem_filter.mp h).2.1; rw [show s - 1 + 1 = s by omega] at this; exact this hfan
        rw [ite_eq_left hfan, ite_eq_right hnotD]
        by_cases hsex : s ∈ S_ex
        · have hgt := (mem_filter.mp hsex).2; rw [ite_eq_left hfan] at hgt
          rw [ite_eq_left hsex]; omega
        · rw [ite_eq_right hsex]; omega
      · rw [ite_eq_right hfan]
        by_cases hsex : s ∈ S_ex
        · have hgt := (mem_filter.mp hsex).2; rw [ite_eq_right hfan] at hgt
          have hnotD : s - 1 ∉ TypeD := fun h => by
            have := (mem_filter.mp h).2.2; rw [show s - 1 + 1 = s by omega] at this; omega
          rw [ite_eq_left hsex, ite_eq_right hnotD]; omega
        · rw [ite_eq_right hsex]
          by_cases hlt : (L s).card < r
          · have hD : s - 1 ∈ TypeD := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
              by rwa [show s - 1 + 1 = s by omega], by rwa [show s - 1 + 1 = s by omega]⟩
            rw [ite_eq_left hD]; omega
          · split_ifs <;> omega
    have hsum_Z := sum_le_sum hpt_Z
    rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul,
        show a + 1 + 1 - 2 = a by omega] at hsum_Z
    have hsum_drop : ∑ s ∈ Icc 2 (a + 1), (if HasMinFanDelta D V q Δ (L (s - 1)) (L s) then (1 : ℤ) else 0) =
        (layerFanDeltaCount D V q Δ L (a + 1) : ℤ) := by
      have h1 : ∑ s ∈ Icc 2 (a + 1), (if HasMinFanDelta D V q Δ (L (s - 1)) (L s) then (1 : ℤ) else 0) =
          ∑ j ∈ Icc 1 a, (if HasMinFanDelta D V q Δ (L j) (L (j + 1)) then (1 : ℤ) else 0) :=
        sum_bij (fun s _ => s - 1) (fun s hs => mem_Icc.mpr (by have := mem_Icc.mp hs; omega))
          (fun s1 h1 s2 h2 h => by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)
          (fun j hj => ⟨j + 1, mem_Icc.mpr (by have := mem_Icc.mp hj; omega), by omega⟩)
          (fun s hs => by have := (mem_Icc.mp hs).1; rw [show s - 1 + 1 = s by omega])
      rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
    have hsum_Sex : ∑ s ∈ Icc 2 (a + 1), (if s ∈ S_ex then (1 : ℤ) else 0) = (S_ex.card : ℤ) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _), sum_const, nsmul_eq_mul, mul_one]
    have hsum_TypeD : ∑ s ∈ Icc 2 (a + 1), (if s - 1 ∈ TypeD then (1 : ℤ) else 0) = (TypeD.card : ℤ) := by
      have h1 : ∑ s ∈ Icc 2 (a + 1), (if s - 1 ∈ TypeD then (1 : ℤ) else 0) =
          ∑ j ∈ Icc 1 a, (if j ∈ TypeD then (1 : ℤ) else 0) :=
        sum_bij (fun s _ => s - 1) (fun s hs => mem_Icc.mpr (by have := mem_Icc.mp hs; omega))
          (fun s1 h1 s2 h2 h => by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)
          (fun j hj => ⟨j + 1, mem_Icc.mpr (by have := mem_Icc.mp hj; omega), by omega⟩)
          (fun _ _ => rfl)
      rw [h1, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _), sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_drop, hsum_Sex, hsum_TypeD] at hsum_Z
    have hE_b := hE_eq (a + 1) (by omega) (by omega)
    rw [hcard_tot, hL1_card] at hE_b
    have hcle := layerFanDeltaCount_le_pred D V q Δ L (a + 1)
    have hsub1 : shift + layerFanDeltaCount D V q Δ L (a + 1) ≤ r * (a + 1) :=
      tke_shift_drop_le_mul (by dsimp only [r]; omega) (by omega) (by dsimp only [r]; omega) (by omega)
    have hEb_Z : ((r - shift : ℕ) : ℤ) + ∑ s ∈ Icc 2 (a + 1), ((L s).card : ℤ) =
        (r : ℤ) * ((a + 1 : ℕ) : ℤ) - (shift : ℤ) - (layerFanDeltaCount D V q Δ L (a + 1) : ℤ) + (E (a + 1) : ℤ) := by
      have h1 : (((r - shift) + ∑ s ∈ Icc 2 (a + 1), (L s).card : ℕ) : ℤ) =
          ((r * (a + 1) - shift - layerFanDeltaCount D V q Δ L (a + 1) + E (a + 1) : ℕ) : ℤ) := by
        exact_mod_cast hE_b
      conv_lhs at h1 => rw [Nat.cast_add, Nat.cast_sum]
      conv_rhs at h1 =>
        rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
      exact h1
    rw [Nat.cast_sub (by omega : shift ≤ r)] at hEb_Z
    have hZ : (S_ex.card : ℤ) ≤ (E (a + 1) : ℤ) + (TypeD.card : ℤ) := by
      push_cast at hEb_Z; linarith only [hsum_Z, hEb_Z]
    exact_mod_cast hZ
  have hCuts_card_le : Cuts.card ≤ E (a + 1) + 2 * BadNonDrop.card := by
    have h1 : Cuts.card ≤ (S_ex.image (fun s => s - 1) ∩ Icc 1 a).card + BadNonDrop.card :=
      card_union_le (S_ex.image (fun s => s - 1) ∩ Icc 1 a) BadNonDrop
    have h2 : (S_ex.image (fun s => s - 1) ∩ Icc 1 a).card ≤ S_ex.card :=
      (card_le_card inter_subset_left).trans card_image_le
    have h3 : TypeD.card ≤ BadNonDrop.card :=
      card_le_card (subset_union_left.trans subset_union_left)
    omega
  -- Per-layer profit on `BadNonDrop` (`≥ 5 * BadNonDrop.card`):
  have hBad_profit : (5 : ℝ) * (BadNonDrop.card : ℝ) ≤
      3 * (2 / (rR - 1)) * ∑ j ∈ BadNonDrop, ((L j ∩ F_full).card : ℝ) +
      3 * ∑ j ∈ BadNonDrop, ∑ z ∈ L j \ F_full, g z := by
    have hpt : ∀ j ∈ BadNonDrop, (5 : ℝ) ≤ 3 * (2 / (rR - 1)) * ((L j ∩ F_full).card : ℝ) +
        3 * ∑ z ∈ L j \ F_full, g z := by
      intro j hj
      have hjND := hBad_sub_ND hj
      have hj1 := (mem_Icc.mp (mem_filter.mp hjND).1).1
      have hja := (mem_Icc.mp (mem_filter.mp hjND).1).2
      have hnotF := (mem_filter.mp hjND).2
      refine tentEven_nonDrop_profit hq_eq hreg free reg (hsubL j hj1 (by omega))
        (hsubL (j + 1) (by omega) (by omega)) (hdisjL j (j + 1) hj1 (by omega) (by omega) (by omega) (by omega))
        hnotF ?_
      rcases mem_union.mp hj with h12 | h3
      · rcases mem_union.mp h12 with hD | hN
        · have hdn := hdown (a + 1 - j) (by omega)
            (lt_of_le_of_lt (card_le_card (filter_subset _ TypeD)) hTypeD_lt)
          rw [show a + 1 - (a + 1 - j) = j by omega] at hdn
          obtain ⟨hcard_eq, hLj_le, hSCC⟩ := (hdn.2 hja).2 hD
          exact Or.inr (Or.inl ⟨hLj_le, hcard_eq, hSCC⟩)
        · exact Or.inl (mem_filter.mp hN).2.2
      · exact Or.inr (Or.inr (mem_filter.mp h3).2.2)
    have hs := sum_le_sum hpt
    rw [sum_const, nsmul_eq_mul, mul_comm, sum_add_distrib, ← mul_sum, ← mul_sum] at hs
    exact hs
  -- Verify `hCuts_clean` and `hCuts_card` for `Cuts`:
  have hCuts_clean : ∀ j, 1 ≤ j → j ≤ a → j ∉ Cuts →
      (¬ HasMinFanDelta D V q Δ (L j) (L (j + 1)) → (L (j + 1)).card = r ∧ (L j ∩ F_full).card < q) ∧
      (∀ y ∈ L (j + 1), ¬ IsSuperFanPlus D V q Δ (insert y (L j)) ((L (j + 1)).erase y)) := by
    intro j hj1 hja hjNotC
    have hjNotS : j + 1 ∉ S_ex := fun h => hjNotC (mem_union_left _
      (mem_inter.mpr ⟨mem_image.mpr ⟨j + 1, h, by omega⟩, mem_Icc.mpr ⟨hj1, hja⟩⟩))
    have hjNotD : j ∉ TypeD := fun h => hjNotC (mem_union_right _ (mem_union_left _ (mem_union_left _ h)))
    have hjNotN : j ∉ TypeN := fun h => hjNotC (mem_union_right _ (mem_union_left _ (mem_union_right _ h)))
    have hjNotSF : j ∉ TypeSF := fun h => hjNotC (mem_union_right _ (mem_union_right _ h))
    refine ⟨fun hnf => ⟨?_, ?_⟩, fun y hy hSF => ?_⟩
    · have hle : (L (j + 1)).card ≤ r := by
        by_contra hgt
        exact hjNotS (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by
          rw [Nat.add_sub_cancel, ite_eq_right hnf]; omega⟩)
      have hge : r ≤ (L (j + 1)).card := by
        by_contra hlt; exact hjNotD (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hja⟩, hnf, by omega⟩)
      omega
    · by_contra hge; exact hjNotN (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hja⟩, hnf, by omega⟩)
    · have hLj1_card : (L (j + 1)).card = r := by
        have h1 := card_erase_add_one hy
        have h2 := hSF.2.2.2.2.1; omega
      have hnf : ¬ HasMinFanDelta D V q Δ (L j) (L (j + 1)) := fun ⟨_, _, hfan⟩ => by
        have := hfan.2.2.2.2.2.1; omega
      exact hjNotSF (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hja⟩, hnf, y, hy, hSF⟩)
  have hCuts_card : ∀ j, 2 ≤ j → j ≤ a → j - 1 ∉ Cuts → (L j).card ≤ r := by
    intro j hj2 hja hnotC
    by_contra hgt
    have hjS : j ∈ S_ex := mem_filter.mpr ⟨mem_Icc.mpr ⟨hj2, by omega⟩, by split_ifs <;> omega⟩
    exact hnotC (mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr ⟨j, hjS, rfl⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hSD_le := hSD_split BadNonDrop hBad_sub_ND
  have hBadF_le : ∑ j ∈ BadNonDrop, ((L j ∩ F_full).card : ℝ) ≤ ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hBad_sub_ND fun _ _ _ => Nat.cast_nonneg _
  have hBadF_mul := mul_le_mul_of_nonneg_left hBadF_le (by positivity : (0 : ℝ) ≤ 3 * (2 / (rR - 1)))
  have hs_mul : (2 / (rR - 1)) * (2 * s_miss a + s_miss (a + 1)) ≤
      3 * (2 / (rR - 1)) * (∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) - (extra_int : ℝ)) +
      (2 / (rR - 1)) * (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) -
      3 * (2 / (rR - 1)) * ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) := by
    have h0 := mul_le_mul_of_nonneg_left hs_miss_decomp heps_pos.le
    have heq : (2 / (rR - 1)) *
        ((3 * (∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) - (extra_int : ℝ)) +
          (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0)) -
          3 * ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ)) =
        3 * (2 / (rR - 1)) * (∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) - (extra_int : ℝ)) +
        (2 / (rR - 1)) * (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) -
        3 * (2 / (rR - 1)) * ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) := by ring
    linarith only [h0, heq]
  have hite_le : (if HasMinFanDelta D V q Δ (L (a + 1)) (L (a + 2)) then ((Δ - 2 : ℕ) : ℝ) else 0) ≤
      ((Δ - 2 : ℕ) : ℝ) := by split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
  -- Split on `Cuts = ∅` (pure clean `[1, a]`) vs `Cuts.Nonempty` (cut-partition on `[1, hi_top]` + late tail)!
  by_cases hCuts_emp : Cuts = ∅
  · -- **Pure Clean Case (`Cuts = ∅`):** apply `tentEven_clean_unpaid_miss_le` directly on `Icc 1 a`!
    have hnotC : ∀ j, 1 ≤ j → j ≤ a → j ∉ Cuts := fun j _ _ hjC => by
      rw [hCuts_emp] at hjC; exact notMem_empty j hjC
    have hC : IsCleanLayerSystem D V q Δ a shift L :=
      { hshift := hshift_le
        sub := fun i hi1 hia => hsubL i hi1 (by omega)
        disj := fun i j hi1 hia hj1 hja hne => hdisjL i j hi1 (by omega) hj1 (by omega) hne
        stepL := fun i hi1 hia x hx => hstepL i hi1 (by omega) x hx
        parentL := fun i hi2 hia x hx => hparentL i hi2 (by omega) x hx
        hL1 := hL1_card
        hDrop := fun i hi1 hia =>
          ⟨fun hf => by obtain ⟨_, _, hfan⟩ := hf; exact hfan.2.2.2.2.2.1,
           fun hnf => (hCuts_clean i hi1 hia (hnotC i hi1 hia)).1 hnf |>.1⟩
        hnoNdf := fun i hi1 hia hnf => (hCuts_clean i hi1 hia (hnotC i hi1 hia)).1 hnf |>.2
        hnoSuperFan := fun i hi2 hia y hy => by
          have h := (hCuts_clean (i - 1) (by omega) (by omega) (hnotC (i - 1) (by omega) (by omega))).2
          rw [show i - 1 + 1 = i by omega] at h; exact h y hy }
    have hcl := tentEven_clean_unpaid_miss_le hq_eq hreg (by omega) le_rfl free reg hC
    dsimp only at hcl
    set missSet := D_all_a.biUnion (fun j => L j \ F_full)
    have hdjM : Set.PairwiseDisjoint (D_all_a : Set ℕ) (fun j => L j \ F_full) := fun i hi' j hj' hne =>
      (hdisjL i j (mem_Icc.mp (mem_filter.mp hi').1).1 (by have := (mem_Icc.mp (mem_filter.mp hi').1).2; omega)
        (mem_Icc.mp (mem_filter.mp hj').1).1 (by have := (mem_Icc.mp (mem_filter.mp hj').1).2; omega) hne).mono
        sdiff_subset sdiff_subset
    have hcard_miss : (missSet.card : ℝ) = ∑ j ∈ D_all_a, ((L j \ F_full).card : ℝ) := by
      rw [card_biUnion hdjM, Nat.cast_sum]
    have hsum_g : ∑ z ∈ missSet, g z = ∑ j ∈ D_all_a, ∑ z ∈ L j \ F_full, g z := sum_biUnion hdjM
    have hsum_short : ∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) ≤
        (missSet.card : ℝ) + (extra_int : ℝ) := by
      have hpt : ∀ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) ≤
          ((L j \ F_full).card : ℝ) + (if j = 1 then (extra_int : ℝ) else 0) := by
        intro j hjD
        have hsplit : (L j ∩ F_full).card + (L j \ F_full).card = (L j).card := by
          have hdj : Disjoint (L j ∩ F_full) (L j \ F_full) :=
            disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
          have hun : (L j ∩ F_full) ∪ (L j \ F_full) = L j := by
            ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          rw [← card_union_of_disjoint hdj, hun]
        by_cases hj1 : j = 1
        · subst hj1; rw [ite_eq_left rfl]
          have hnat : r - 1 ≤ (L 1 ∩ F_full).card + (L 1 \ F_full).card + extra_int := by
            dsimp only [extra_int]; rw [hsplit, hL1_card]; split_ifs <;> omega
          have hR : ((r - 1 : ℕ) : ℝ) ≤ ((L 1 ∩ F_full).card : ℝ) + ((L 1 \ F_full).card : ℝ) + (extra_int : ℝ) := by
            exact_mod_cast hnat
          linarith only [hR]
        · rw [ite_eq_right hj1, add_zero]
          have hge := hnoDeep_all j (by have := (mem_Icc.mp (mem_filter.mp hjD).1).1; omega)
            (by have := (mem_Icc.mp (mem_filter.mp hjD).1).2; omega)
          have hR : ((r - 1 : ℕ) : ℝ) ≤ ((L j ∩ F_full).card : ℝ) + ((L j \ F_full).card : ℝ) := by
            exact_mod_cast (show r - 1 ≤ (L j ∩ F_full).card + (L j \ F_full).card by rw [hsplit]; exact hge)
          linarith only [hR]
      have hs := sum_le_sum hpt
      rw [sum_add_distrib, ← hcard_miss] at hs
      have hite : ∑ j ∈ D_all_a, (if j = 1 then (extra_int : ℝ) else 0) ≤ (extra_int : ℝ) := by
        rw [sum_ite_eq' D_all_a 1]; split_ifs; exact le_rfl; exact Nat.cast_nonneg _
      linarith only [hs, hite]
    have hcone_lt1 : ((((24 * Δ - 4) * (Δ - 1) : ℕ) : ℝ)) / (rR - 1) < 1 := by
      rw [div_lt_one hr1_pos]
      have hR : (((24 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hcone
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hR; dsimp only [rR]; linarith only [hR]
    have hcomb_clean : 3 * (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) +
        (2 / (rR - 1)) * ((Δ - 2 : ℕ) : ℝ) ≤ (((24 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
      have hnat : 3 * ((8 * Δ - 2) * (Δ - 1)) + 2 * (Δ - 2) ≤ (24 * Δ - 4) * (Δ - 1) := by
        zify [show 1 ≤ Δ by omega, show 2 ≤ Δ by omega, show 2 ≤ 8 * Δ by omega, show 4 ≤ 24 * Δ by omega]
        have hΔZ : (3 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hΔ3
        nlinarith only [hΔZ]
      have hR : 3 * (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) + 2 * ((Δ - 2 : ℕ) : ℝ) ≤
          (((24 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hR hr1_pos.le
      have hlhs : 3 * (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) + (2 / (rR - 1)) * ((Δ - 2 : ℕ) : ℝ) =
          (3 * (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) + 2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1) := by ring
      linarith only [hdiv, hlhs]
    have hE_nn : (0 : ℝ) ≤ 2 * ((E a : ℝ) + (E (a + 1) : ℝ) + (E (a + 2) : ℝ)) := by positivity
    have hND_nn : (0 : ℝ) ≤ ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hBad_g_nn : (0 : ℝ) ≤ ∑ j ∈ BadNonDrop, ∑ z ∈ L j \ F_full, g z :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => tentEvenG_nonneg hr2
    have hsum_short' : ∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) - (extra_int : ℝ) ≤
        (missSet.card : ℝ) := by linarith only [hsum_short]
    have hshort_mul := mul_le_mul_of_nonneg_left hsum_short' (by positivity : (0 : ℝ) ≤ 3 * (2 / (rR - 1)))
    have hite_mul := mul_le_mul_of_nonneg_left hite_le heps_pos.le
    have hND_mul : (0 : ℝ) ≤ 3 * (2 / (rR - 1)) * ∑ j ∈ ND_a, ((L j ∩ F_full).card : ℝ) :=
      mul_nonneg (by positivity) hND_nn
    have hcl' : (2 / (rR - 1)) * (missSet.card : ℝ) - ∑ z ∈ missSet, g z ≤
        (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := hcl
    have hcl3 : 3 * (2 / (rR - 1)) * (missSet.card : ℝ) - 3 * ∑ z ∈ missSet, g z ≤
        3 * (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
      have h0 := mul_le_mul_of_nonneg_left hcl' (by norm_num : (0 : ℝ) ≤ 3)
      have hl : 3 * ((2 / (rR - 1)) * (missSet.card : ℝ) - ∑ z ∈ missSet, g z) =
          3 * (2 / (rR - 1)) * (missSet.card : ℝ) - 3 * ∑ z ∈ missSet, g z := by ring
      have hr : 3 * ((((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1)) =
          3 * (((8 * Δ - 2) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by ring
      linarith only [h0, hl, hr]
    have hsum_g3 : 3 * ∑ z ∈ missSet, g z = 3 * ∑ j ∈ D_all_a, ∑ z ∈ L j \ F_full, g z :=
      congrArg (3 * ·) hsum_g
    linarith only [hSM_lb, hs_mul, hshort_mul, hite_mul, hcl3, hsum_g3, hSD_le, hBad_g_nn, hND_mul,
      hcomb_clean, hcone_lt1, hE_nn]
  · -- **Cut Case (`Cuts.Nonempty`):** `1 ≤ E (a + 1) + BadNonDrop.card`!
    have hEB1 : 1 ≤ E (a + 1) + BadNonDrop.card := by
      have h1 : 1 ≤ Cuts.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hCuts_emp)
      omega
    set hi_top := a + 1 - (Δ + 1) / 2
    have hcut_bill := tentEven_cut_partition_bill hq_eq hreg free reg hshift_le hsubL hdisjL
      hstepL hparentL hL1_card hnoDeep_all hE_all_le hCuts_clean hCuts_card hi_top le_rfl
    dsimp only at hcut_bill
    -- Split `D_all_a = D_top ⊔ D_late` (`D_top = D_all_a ∩ Icc 1 hi_top`, `D_late = D_all_a ∩ Icc (hi_top + 1) a`):
    set D_top := (Icc 1 hi_top).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
    set D_late := (Icc (hi_top + 1) a).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
    have hD_split : D_all_a = D_top ∪ D_late := by
      ext j; simp only [D_all_a, D_top, D_late, mem_union, mem_filter, mem_Icc]; dsimp only [hi_top]
      constructor
      · rintro ⟨⟨h1, h2⟩, hfan⟩
        by_cases hle : j ≤ a + 1 - (Δ + 1) / 2
        · exact Or.inl ⟨⟨h1, hle⟩, hfan⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hfan⟩
      · rintro (⟨⟨h1, h2⟩, hfan⟩ | ⟨⟨h1, h2⟩, hfan⟩)
        · exact ⟨⟨h1, by omega⟩, hfan⟩
        · exact ⟨⟨by omega, h2⟩, hfan⟩
    have hD_dj : Disjoint D_top D_late := disjoint_left.mpr fun j h1 h2 => by
      have := (mem_Icc.mp (mem_filter.mp h1).1).2
      have := (mem_Icc.mp (mem_filter.mp h2).1).1; omega
    have hDlate_card : D_late.card ≤ (Δ + 1) / 2 - 1 := by
      have hc := card_le_card (filter_subset (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1))) (Icc (hi_top + 1) a))
      rw [Nat.card_Icc] at hc; dsimp only [D_late, hi_top] at hc ⊢; omega
    have hDlate_sum : ∑ j ∈ D_late, ((2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          ∑ z ∈ L j \ F_full, g z) ≤
        ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) / (rR - 1) := by
      have hpt : ∀ j ∈ D_late, (2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
            ∑ z ∈ L j \ F_full, g z ≤ (2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1) := by
        intro j hj
        have hsh := tentEven_drop_shortage_le (by omega) (mem_filter.mp hj).2
        have hnn : 0 ≤ ∑ z ∈ L j \ F_full, g z := sum_nonneg fun _ _ => tentEvenG_nonneg hr2
        have hm := mul_le_mul_of_nonneg_left hsh heps_pos.le
        have hrw : 2 / (rR - 1) * ((Δ - 2 : ℕ) : ℝ) = 2 * ((Δ - 2 : ℕ) : ℝ) / (rR - 1) := by ring
        linarith only [hm, hnn, hrw]
      have hs := sum_le_sum hpt
      rw [sum_const, nsmul_eq_mul] at hs
      have hcR : (D_late.card : ℝ) ≤ (((Δ + 1) / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hDlate_card
      have hm := mul_le_mul_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ (2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1))
      have hrw : (((Δ + 1) / 2 - 1 : ℕ) : ℝ) * ((2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1)) =
          ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) / (rR - 1) := by push_cast; ring
      linarith only [hs, hm, hrw]
    have hCtop_le : (Cuts ∩ Icc 1 hi_top).card ≤ Cuts.card := card_le_card inter_subset_left
    have hcomb_cuts : 3 * ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) +
        3 * ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) / (rR - 1) +
        (2 / (rR - 1)) * ((Δ - 2 : ℕ) : ℝ) ≤
        ((((27 * Δ - 1) + Cuts.card * (24 * Δ + 12)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
      have hnat : 3 * (((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1)) +
          3 * (2 * (((Δ + 1) / 2 - 1) * (Δ - 2))) + 2 * (Δ - 2) ≤
          ((27 * Δ - 1) + Cuts.card * (24 * Δ + 12)) * (Δ - 1) := by
        have h1 : (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4) ≤ Cuts.card * (8 * Δ + 4) :=
          Nat.mul_le_mul_right _ hCtop_le
        have h2 : 2 * ((Δ + 1) / 2 - 1) ≤ Δ - 1 := by omega
        have h3 : 3 * (2 * (((Δ + 1) / 2 - 1) * (Δ - 2))) ≤ 3 * ((Δ - 1) * (Δ - 2)) := by
          have : 2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) = (2 * ((Δ + 1) / 2 - 1)) * (Δ - 2) := by ring
          rw [this]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (Δ - 2) h2)
        have h4 : 3 * ((8 * Δ - 2) * (Δ - 1)) + 3 * ((Δ - 1) * (Δ - 2)) + 2 * (Δ - 2) ≤
            (27 * Δ - 1) * (Δ - 1) := by
          zify [show 1 ≤ Δ by omega, show 2 ≤ Δ by omega, show 2 ≤ 8 * Δ by omega, show 1 ≤ 27 * Δ by omega]
          have hΔZ : (3 : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hΔ3
          nlinarith only [hΔZ]
        have h5 : 3 * ((Cuts.card * (8 * Δ + 4)) * (Δ - 1)) = (Cuts.card * (24 * Δ + 12)) * (Δ - 1) := by ring
        have h6 : 3 * (((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1)) ≤
            3 * ((8 * Δ - 2) * (Δ - 1)) + 3 * ((Cuts.card * (8 * Δ + 4)) * (Δ - 1)) := by
          have : ((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) ≤
              (8 * Δ - 2) * (Δ - 1) + (Cuts.card * (8 * Δ + 4)) * (Δ - 1) := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Nat.add_le_add_left h1 _)
          omega
        have h7 : ((27 * Δ - 1) + Cuts.card * (24 * Δ + 12)) * (Δ - 1) =
            (27 * Δ - 1) * (Δ - 1) + (Cuts.card * (24 * Δ + 12)) * (Δ - 1) := Nat.add_mul _ _ _
        omega
      have hR : 3 * ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) +
          3 * ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) + 2 * ((Δ - 2 : ℕ) : ℝ) ≤
          ((((27 * Δ - 1) + Cuts.card * (24 * Δ + 12)) * (Δ - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hR hr1_pos.le
      have hlhs : 3 * ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) +
          3 * ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) / (rR - 1) + (2 / (rR - 1)) * ((Δ - 2 : ℕ) : ℝ) =
          (3 * ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) +
          3 * ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) + 2 * ((Δ - 2 : ℕ) : ℝ)) / (rR - 1) := by ring
      linarith only [hdiv, hlhs]
    have hbud : ((((27 * Δ - 1) + Cuts.card * (24 * Δ + 12)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) <
        1 + 2 * (E (a + 1) : ℝ) + 5 * (BadNonDrop.card : ℝ) :=
      tentEven_cut_budget_lt (r := r) hΔ3 hcone hEB1 hCuts_card_le
    have hcut_bill' : ∑ j ∈ D_top, ((2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          ∑ z ∈ L j \ F_full, g z) - (2 / (rR - 1)) * (extra_int : ℝ) ≤
        ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) :=
      hcut_bill
    have hsplit_Da : 3 * (2 / (rR - 1)) * (∑ j ∈ D_all_a, (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          (extra_int : ℝ)) - 3 * ∑ j ∈ D_all_a, ∑ z ∈ L j \ F_full, g z =
        3 * (∑ j ∈ D_top, ((2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
              ∑ z ∈ L j \ F_full, g z) - (2 / (rR - 1)) * (extra_int : ℝ)) +
        3 * ∑ j ∈ D_late, ((2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
              ∑ z ∈ L j \ F_full, g z) := by
      conv_rhs => rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      rw [hD_split, sum_union hD_dj, sum_union hD_dj]
      ring
    have hE_other_nn : (0 : ℝ) ≤ 2 * ((E a : ℝ) + (E (a + 2) : ℝ)) := by positivity
    have hite_mul := mul_le_mul_of_nonneg_left hite_le heps_pos.le
    have hcut3 : 3 * (∑ j ∈ D_top, ((2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          ∑ z ∈ L j \ F_full, g z) - (2 / (rR - 1)) * (extra_int : ℝ)) ≤
        3 * ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by
      have h0 := mul_le_mul_of_nonneg_left hcut_bill' (by norm_num : (0 : ℝ) ≤ 3)
      have hr : 3 * (((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1)) =
          3 * ((((8 * Δ - 2) + (Cuts ∩ Icc 1 hi_top).card * (8 * Δ + 4)) * (Δ - 1) : ℕ) : ℝ) / (rR - 1) := by ring
      linarith only [h0, hr]
    have hlate3 : 3 * ∑ j ∈ D_late, ((2 / (rR - 1)) * (((r - 1 : ℕ) : ℝ) - ((L j ∩ F_full).card : ℝ)) -
          ∑ z ∈ L j \ F_full, g z) ≤
        3 * ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) / (rR - 1) := by
      have h0 := mul_le_mul_of_nonneg_left hDlate_sum (by norm_num : (0 : ℝ) ≤ 3)
      have hr : 3 * (((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) / (rR - 1)) =
          3 * ((2 * (((Δ + 1) / 2 - 1) * (Δ - 2)) : ℕ) : ℝ) / (rR - 1) := by ring
      linarith only [h0, hr]
    linarith only [hSM_lb, hs_mul, hSD_le, hBadF_mul, hBad_profit, hsplit_Da, hcut3, hlate3,
      hite_mul, hcomb_cuts, hbud, hE_other_nn]

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.chdegAt_parabolic_tent_even_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.chdegAt_parabolic_tent_even_23
