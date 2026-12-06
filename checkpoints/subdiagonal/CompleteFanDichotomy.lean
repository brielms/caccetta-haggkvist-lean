import checkpoints.subdiagonal.CollarRelV

/-!
# Subdiagonal `r = q + 1` Complete-Fan Dichotomy & Bi-Regular Closure
(`checkpoints/subdiagonal/CompleteFanDichotomy.lean`)

Extends the `r = q + 1` subdiagonal collar engine (`CollarRelV`) with ZERO edits to
`checkpoints/above_diagonal/`:

1. **`IsCompleteFan` & `qfree_card_succ_outdeg_one`:** Any `q`-free subset `N` of size `q + 1`
   with minimum internal out-degree `≥ 1` has every internal out-degree equal to `1` (a chordless
   directed `C_{q+1}`), and every complete fan `(N, T)` satisfies `dist(T, N) ≥ q`.
2. **Theorem 3 (`subdiag1_forces_complete_fan_ge_236` + `closed_layer_relV_sum_noFan`):**
   If a `q`-free `(q + 1)`-out-regular host `(D, V)` has NO `C_{q+1}` complete fan, then
   `loss = 0` peeling works cleanly even at `|N| = q + 1`, so the full ideal floor
   `|puncture(u, j)| ≥ (q + 1) * j` holds up to `q - q / 2` and `TightPair.tight_pair_host`
   closes `|V| ≤ q * (q + 1)`. Hence EVERY counterexample to `CHdegAt q (q + 1)` (`236 ≤ q`)
   contains a `C_{q+1}` complete fan `(N, T)`.
3. **Girth-Preserving Contraction Deficit (`completeFan_contraction_in_deficit`):**
   Contracting `N → v_N` in ANY `q`-free `(q + 1)`-out-regular host with a complete fan `(N, T)`
   produces a `q`-free host on `|V| - q` vertices and proves
   `q * (q + 1) < V.card + ∑ x ∈ V \ N, ((outN D N x).card - 2)` via `above_diagonal_all` at `r = q`,
   with every `x ∈ ball(T, q - 2)` contributing `0`.
4. **Theorem M1 (`subdiag1_biregular_complete_fan_order`) & Bi-Regular Closure
   (`biregular_subdiag1_ch_ge_236`):**
   Pure-`ℕ` length-`q` walk counting over the `q + 1` pairwise disjoint events
   `W_0 = {v_q ∈ N}` and `W_i = {v_{q-i} ∈ N ∧ v_{q-i+1} ∈ T}` (`1 ≤ i ≤ q`) proves unconditionally
   for ALL `1 ≤ q` that any bi-regular `(q + 1)`-regular `q`-free host containing a complete fan
   has `q * (q + 1) + 1 ≤ |V|`. Combined with Theorem 3, this closes **bi-regular `CHdegAt q (q + 1)`
   for all `236 ≤ q`** (extended down to `53 ≤ q` in `SubdiagonalFinite.lean`)!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Complete Fans, In-Neighborhoods, and Chordless `C_{q+1}` -/

/-- In-neighborhood of `v` inside vertex set `V`. -/
noncomputable def inN (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) : Finset ℕ := by
  classical exact V.filter (fun u => D u v = true)

theorem mem_inN {D : CH.Digraph} {V : Finset ℕ} {u v : ℕ} :
    u ∈ inN D V v ↔ u ∈ V ∧ D u v = true := by
  classical simp [inN]

/-- A `(q + 1)`-cycle complete fan `(N, T)` inside `(D, V)`:
`|N| = q + 1`, `|T| = q`, `Disjoint N T`, every `x ∈ N` has exactly one out-neighbor in `N`
and sends an arc to every vertex in `T`. -/
def IsCompleteFan (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (N T : Finset ℕ) : Prop :=
  N ⊆ V ∧ T ⊆ V ∧ Disjoint N T ∧ N.card = q + 1 ∧ T.card = q ∧
  (∀ x ∈ N, (outN D N x).card = 1 ∧ T ⊆ outN D V x)

/-- In any `q`-free host, a complete fan `(N, T)` has `dist(T, N) ≥ q`: no walk of length `< q`
leads from `T` back to `N`. -/
theorem completeFan_no_short_walk_T_to_N {D : CH.Digraph} {V N T : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (fan : IsCompleteFan D V q N T)
    {t x m : ℕ} (ht : t ∈ T) (hx : x ∈ N) (hm : m < q) :
    ¬ Walk D V t x m := by
  intro w
  obtain ⟨_, hTsub, _, _, _, hfan⟩ := fan
  have hxt : D x t = true := (mem_outN.mp ((hfan x hx).2 ht)).2
  exact free x (m + 1) (by omega) (by omega) (.step (hTsub ht) hxt w)

/-- Every vertex in `ball(t, q - 1)` (`t ∈ T`) lies outside `N`. -/
theorem completeFan_ball_disjoint_N {D : CH.Digraph} {V N T : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (fan : IsCompleteFan D V q N T)
    {t : ℕ} (ht : t ∈ T) :
    Disjoint (ball D V t (q - 1)) N := by
  apply disjoint_left.mpr
  intro x hxb hxN
  obtain ⟨_, m, hm, w⟩ := mem_ball.mp hxb
  exact completeFan_no_short_walk_T_to_N free fan ht hxN (by omega) w

/-- Every vertex in `ball(t, q - 2)` (`t ∈ T`) sends ZERO arcs into `N`. -/
theorem completeFan_ball_no_arc_to_N {D : CH.Digraph} {V N T : Finset ℕ} {q : ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (fan : IsCompleteFan D V q N T)
    {t x : ℕ} (ht : t ∈ T) (hx : x ∈ ball D V t (q - 2)) :
    outN D N x = ∅ := by
  classical
  ext z
  simp only [mem_outN, notMem_empty, iff_false, not_and]
  intro hzN hxz
  obtain ⟨_, m, hm, w⟩ := mem_ball.mp hx
  exact completeFan_no_short_walk_T_to_N free fan ht hzN (by omega) (w.snoc (fan.1 hzN) hxz)

/-- **Chordless `C_{q+1}` lemma:** Any `q`-free subset `N` of size `q + 1` with minimum internal
out-degree `≥ 1` has every internal out-degree equal to `1`. -/
theorem qfree_card_succ_outdeg_one {D : CH.Digraph} {N : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D N q) (hN : N.card = q + 1)
    (hmin : ∀ x ∈ N, 1 ≤ (outN D N x).card) :
    ∀ x ∈ N, (outN D N x).card = 1 := by
  classical
  intro u hu
  have hge1 : 1 ≤ (outN D N u).card := hmin u hu
  by_contra hne
  have hge2 : 2 ≤ (outN D N u).card := by omega
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q = 1 := by omega
    have hsub : outN D N u ⊆ N.erase u := by
      intro y hy
      refine mem_erase.mpr ⟨?_, (mem_outN.mp hy).1⟩
      rintro rfl
      exact loopfree free hq hu (mem_outN.mp hy).2
    have hc := (card_le_card hsub).trans (by rw [card_erase_of_mem hu]; omega : (N.erase u).card ≤ 1)
    omega
  obtain ⟨p, hpN, hpu⟩ : ∃ p ∈ N, D p u = true := by
    by_contra! hno
    let N' := N.erase u
    have hN'card : N'.card = q := by rw [card_erase_of_mem hu]; omega
    have hN'ne : N'.Nonempty := card_pos.mp (by omega)
    obtain ⟨s, hsN', hsink⟩ := exists_sink (free.mono_set (erase_subset u N)) hN'ne
      (by dsimp only [N'] at hN'card; omega)
    have hsN : s ∈ N := mem_of_mem_erase hsN'
    obtain ⟨y, hy⟩ := card_pos.mp (by have := hmin s hsN; omega : 0 < (outN D N s).card)
    have hyN : y ∈ N := (mem_outN.mp hy).1
    have hsy : D s y = true := (mem_outN.mp hy).2
    by_cases hyu : y = u
    · subst hyu; exact hno s hsN hsy
    · exact hsink y (mem_erase.mpr ⟨hyu, hyN⟩) hsy
  have hp_not : p ∉ ball D N u (q - 1) := by
    intro hpb
    obtain ⟨_, m, hm, w⟩ := mem_ball.mp hpb
    exact free u (m + 1) (by omega) (by omega) (w.snoc hu hpu)
  have hball_cap : (ball D N u (q - 1)).card ≤ q := by
    have hsub : ball D N u (q - 1) ⊆ N.erase p :=
      subset_erase.mpr ⟨ball_subset, hp_not⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem hpN] at hc
    omega
  have hgrow : ∀ k, 1 ≤ k → k ≤ q - 1 → k + 2 ≤ (ball D N u k).card := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk_le
      by_cases hk0 : k = 0
      · subst hk0
        rw [ball_card_puncture hu 1, puncture_card, Icc_self, sum_singleton,
            bfs_one_eq_outN free hq hu]
        omega
      · have ih' := ih (by omega) (by omega)
        let Bk := ball D N u k
        have hBk_sub : Bk ⊆ ball D N u (q - 1) := ball_mono (by omega)
        have hBk_le : Bk.card ≤ q := (card_le_card hBk_sub).trans hball_cap
        have hBk_ne : Bk.Nonempty := ⟨u, self_mem_ball hu⟩
        obtain ⟨s, hsBk, hsink⟩ := exists_sink (free.mono_set ball_subset) hBk_ne (by omega)
        have hsN : s ∈ N := ball_subset hsBk
        obtain ⟨y, hy⟩ := card_pos.mp (by have := hmin s hsN; omega : 0 < (outN D N s).card)
        have hyN : y ∈ N := (mem_outN.mp hy).1
        have hsy : D s y = true := (mem_outN.mp hy).2
        have hy_not : y ∉ Bk := fun hyBk => hsink y hyBk hsy
        have hy_next : y ∈ ball D N u (k + 1) := by
          obtain ⟨_, m, hm, w⟩ := mem_ball.mp hsBk
          exact mem_ball.mpr ⟨hyN, m + 1, by omega, w.snoc hyN hsy⟩
        have hsub : insert y Bk ⊆ ball D N u (k + 1) :=
          insert_subset hy_next (ball_mono (Nat.le_succ k))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hy_not] at hc
        dsimp only [Bk] at hc; omega
  have hcontra := hgrow (q - 1) (by omega) le_rfl
  omega

/-! ### 2. Complete-Fan-Free Peeling & Master `RelV` Engine at `r = q + 1` -/

/-- **Complete-Fan-Free Retained Budget (`r = q + 1`):**
Even at `loss = 0` and `N.card = q + 1`, if `(D, V)` contains NO `C_{q+1}` complete fan,
peeling `h` vertices from `N` still maintains `∀ v ∈ U ∪ S, 1 ≤ |outN(U ∪ S, v)|` and
the exact `peelCap` cross-arc budget! -/
theorem closed_shell_retained_budget_of_no_complete_fan
    {D : CH.Digraph} {V U N T : Finset ℕ} {q d h loss : ℕ}
    (free : QFree D V q) (hq : 1 ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V)
    (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 1 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 1 ≤ (outN D V z).card)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (nq : N.card ≤ q * q)
    (h1 : 1 ≤ h) (hsize : h ≤ N.card)
    (width : N.card + d ≤ (q + 1) + h) (d1 : 1 ≤ d)
    (short : T.card + loss < q + 1)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card = q + 1)) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) + (peelCap q N.card - peelCap q (N.card - h)) := by
  classical
  rcases hsafe_or with hsafe | ⟨hloss0, hNcard⟩
  · exact closed_shell_retained_budget_le_sq free hq nv un closedU closedN degU degN
      nq hsize width hsafe d1 short
  · subst hloss0
    have hTle : T.card ≤ q := by omega
    have hpivot : ∃ w0 ∈ N, (outN D N w0).card ≤ 1 ∧
        ((outN D N w0).card = 0 ∨ 1 ≤ (outN D U w0).card) := by
      by_cases hsink : ∃ w0 ∈ N, (outN D N w0).card = 0
      · obtain ⟨w0, hw0, hz⟩ := hsink
        exact ⟨w0, hw0, by omega, Or.inl hz⟩
      · push Not at hsink
        have hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
        have hdeg1 := qfree_card_succ_outdeg_one hq (free.mono_set nv) hNcard hmin1
        by_cases htoU : ∃ w0 ∈ N, 1 ≤ (outN D U w0).card
        · obtain ⟨w0, hw0, hUpos⟩ := htoU
          exact ⟨w0, hw0, by rw [hdeg1 w0 hw0], Or.inr hUpos⟩
        · push Not at htoU
          exfalso
          have hTfull : T.card = q ∧ ∀ x ∈ N, T ⊆ outN D V x := by
            have hall : ∀ x ∈ N, T.card = q ∧ T ⊆ outN D V x := by
              intro x hx
              have hU0 : outN D U x = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp (htoU x hx))
              have hsplit : outN D V x ⊆ outN D N x ∪ outN D T x := by
                intro y hy
                rcases mem_union.mp (closedN x hx hy) with hun | hyT
                · rcases mem_union.mp hun with hyU | hyN
                  · have : y ∈ outN D U x := mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩
                    rw [hU0] at this; exact absurd this (notMem_empty y)
                  · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
                · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
              have hc1 := (degN x hx).trans ((card_le_card hsplit).trans (card_union_le _ _))
              rw [hdeg1 x hx] at hc1
              have hTsub_out : outN D T x ⊆ T := fun y hy => (mem_outN.mp hy).1
              have hTcard_eq : (outN D T x).card = T.card := by
                have := card_le_card hTsub_out; omega
              have hTeq : outN D T x = T := eq_of_subset_of_card_le hTsub_out hTcard_eq.ge
              refine ⟨by omega, ?_⟩
              intro y hy
              rw [← hTeq] at hy
              exact mem_outN.mpr ⟨tv (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < N.card)
            exact ⟨(hall x0 hx0).1, fun x hx => (hall x hx).2⟩
          exact noFan N T ⟨nv, tv, nt, hNcard, hTfull.1, fun x hx => ⟨hdeg1 x hx, hTfull.2 x hx⟩⟩
    obtain ⟨w0, hw0N, hw0_le1, hw0_ok⟩ := hpivot
    let N' := N.erase w0
    have hN'sub : N' ⊆ N := erase_subset w0 N
    have hN'card : N'.card = q := by rw [card_erase_of_mem hw0N, hNcard]; omega
    have hN'le_sq : N'.card ≤ q * q := by rw [hN'card]; exact Nat.le_mul_of_pos_left q hq
    obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
      cheap_segment_le_sq hq (free.mono_set (hN'sub.trans nv)) hN'le_sq (h - 1) (by omega)
    have hw0_notS' : w0 ∉ S' := fun hm => (mem_erase.mp (hS'sub hm)).1 rfl
    let S := insert w0 S'
    have hSsub : S ⊆ N := insert_subset hw0N (hS'sub.trans hN'sub)
    have hScard : S.card = h := by rw [card_insert_of_notMem hw0_notS', hS'card]; omega
    have hdiff_eq : N \ S = N' \ S' := by
      ext y; simp only [S, N', mem_sdiff, mem_insert, mem_erase]; tauto
    have hS'_zero : ∀ z ∈ S', (outN D (N \ S) z).card = 0 := by
      intro z hz
      rw [hdiff_eq]
      have h1 := hS'pt z hz
      rw [hN'card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1
      omega
    have hw0_rem : (outN D (N \ S) w0).card ≤ 1 := by
      have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
        mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      exact (card_le_card hsub).trans hw0_le1
    have hpeel_eq : peelCap q N.card - peelCap q (N.card - h) = 1 := by
      have hsub0 : peelCap q (N.card - h) = 0 := by
        have hle := peelCap_le_of_le_two_q (q := q) (M := N.card - h) (by omega)
        omega
      have hq1 : peelCap q (q + 1) = 1 := by
        unfold peelCap
        have hq0 : peelCap q q = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := q) (by omega); omega
        rw [hq0, Nat.div_self hq]
      rw [hsub0, Nat.sub_zero, hNcard, hq1]
    have htotal : (∑ z ∈ S, (outN D (N \ S) z).card) ≤ 1 := by
      change (∑ z ∈ insert w0 S', (outN D (N \ S) z).card) ≤ 1
      rw [sum_insert hw0_notS', sum_eq_zero hS'_zero, add_zero]
      exact hw0_rem
    have ds : Disjoint U S := un.mono_right hSsub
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
      have size := card_sdiff_add_card_eq_card hSsub
      have := degU v vu
      omega
    have keep : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
      intro z zs
      have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
        intro x hx
        rcases mem_union.mp (closedN z (hSsub zs) hx) with a | xt
        · apply mem_union_left
          rcases mem_union.mp a with xu | xn
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
          · by_cases xs : x ∈ S
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
            · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
        · exact mem_union_right _ xt
      have lc := (card_le_card splitHeads).trans (card_union_le _ _)
      have uc := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
      have := degN z (hSsub zs)
      omega
    have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
      intro v hv
      rcases mem_union.mp hv with vu | vs
      · exact d1.trans (core v vu)
      · rcases mem_insert.mp vs with hvw | vs'
        · rw [hvw]
          rcases hw0_ok with hw0_sink | hw0_toU
          · have hrem0 : (outN D (N \ S) w0).card = 0 := by
              have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
                mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
              have := card_le_card hsub; omega
            have := keep w0 (hvw ▸ vs); omega
          · have hsub : outN D U w0 ⊆ outN D (U ∪ S) w0 := fun y hy =>
              mem_outN.mpr ⟨mem_union_left _ (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            exact hw0_toU.trans (card_le_card hsub)
        · have hrem0 := hS'_zero v vs'
          have := keep v vs; omega
    have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
      sum_eq_zero fun z hz => Nat.sub_eq_zero_of_le (core z hz)
    have costs : (∑ z ∈ S, (d - (outN D (U ∪ S) z).card)) ≤
        h * (d - 1) + (peelCap q N.card - peelCap q (N.card - h)) := by
      calc _ ≤ ∑ z ∈ S, (d - 1 + (outN D (N \ S) z).card) :=
            sum_le_sum fun z hz => by have := keep z hz; omega
        _ = h * (d - 1) + ∑ z ∈ S, (outN D (N \ S) z).card := by
            rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), hScard]
        _ ≤ h * (d - 1) + 1 := Nat.add_le_add_left htotal _
        _ = _ := by rw [hpeel_eq]
    refine ⟨S, hSsub, hScard, pos, ?_⟩
    rw [card_union_of_disjoint ds, sum_union ds, zero, zero_add, hScard, zero_add]
    omega

private theorem walk_in_layers_nf {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ (m j x y : ℕ), 1 ≤ j → j + m ≤ k + 2 → x ∈ (Icc 1 j).biUnion L → Walk D V x y m →
      y ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) x y m) := by
  intro m
  induction m with
  | zero => intro j x y _ _ hx w; cases w; exact ⟨hx, fun _ => .refl _⟩
  | succ m ih =>
    intro j x y hj1 hjm hx w
    cases w with
    | @step _ b _ _ hv hxv w' =>
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv1 : b ∈ (Icc 1 (i + 1)).biUnion L :=
        stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩)
      have hv2 : b ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      obtain ⟨hy, hw'⟩ := ih (j + 1) b y (by omega) (by omega) hv2 w'
      have hidx : j + 1 + m = j + (m + 1) := by omega
      rw [hidx] at hy
      refine ⟨hy, fun hle => ?_⟩
      have hv_in : b ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hw'' := hw' (by omega)
      rw [hidx] at hw''
      exact .step hv_in hxv hw''

private theorem walk_into_US_nf {D : CH.Digraph} {V U S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (hU : U = (Icc 1 k).biUnion L)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j x y : ℕ}, 1 ≤ j → j + m ≤ k + 1 → x ∈ (Icc 1 j).biUnion L → y ∈ U ∪ S →
      Walk D V x y m → Walk D (U ∪ S) x y m := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ w; cases w; exact .refl _
  | succ m ih =>
    intro j x y hj1 hjm hx hy w
    cases w with
    | @step _ b _ _ hv hxv w' =>
      cases m with
      | zero => cases w'; exact .step hy hxv (.refl _)
      | succ m' =>
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hv1 := stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩)
        have hv2 : b ∈ (Icc 1 (j + 1)).biUnion L := by
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        have hvU : b ∈ U := by
          rw [hU]
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        exact .step (mem_union_left _ hvU) hxv (ih (j := j + 1) (by omega) (by omega) hv2 hy w')

/-- **Master Complete-Fan-Free `RelV` Theorem (`r = q + 1`, arbitrary monotone floor `P`):**
Reuses `gSubdiag` and `billSubdiag` with `closed_shell_retained_budget_of_no_complete_fan`,
allowing `loss = 0` even at `N.card = q + 1` whenever `(D, V)` has no `C_{q+1}` complete fan! -/
theorem closed_layer_relV_sum_noFan {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (hNpos : 1 ≤ (L (k + 1)).card)
    (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    let U := (Icc 1 k).biUnion L
    let N := L (k + 1)
    ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q (q + 1) k b N.card loss P ds j ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
  classical
  intro U N
  let T := L (k + 2)
  have hUV : U ⊆ V := by
    intro x hx; obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := by
    apply disjoint_left.mpr; intro x hxU hxN
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T :=
    disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := by
    intro v hv x hx
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    have hx1 := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx1
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show x ∈ L (k + 1) from haeq ▸ hxa)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := by
    intro z hz x hx
    have hx1 := stepL (k + 1) (by omega) le_rfl z hz hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx1
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show x ∈ L (k + 1) from hak1 ▸ hxa))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa)
  have houtR : ∀ j ∈ Icc 1 k, ∀ y ∈ L j,
      ellSubdiag (q + 1) k b N.card loss P j ≤ (U.filter (fun x => RelV D V b y x)).card := by
    intro j hj y hy
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hyV : y ∈ V := sub j hj1 (by omega) hy
    have hy_in : y ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hy⟩
    unfold ellSubdiag
    set t := k - j
    by_cases hbt : b ≤ t
    · simp only [hbt, ↓reduceIte]
      have hsub : puncture D V y b ⊆ U.filter (fun x => RelV D V b y x) := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
        obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
        have hw := bfs_depth m x hxm
        have hmem := (walk_in_layers_nf stepL m j y x hj1 (by omega) hy_in hw).1
        have hxU : x ∈ U := by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
        exact mem_filter.mpr ⟨hxU, hne, m, hmb, hw⟩
      exact (low y hyV b (by omega)).trans (card_le_card hsub)
    · simp only [hbt, ↓reduceIte]
      by_cases htb1 : t = b - 1
      · simp only [htb1, ↓reduceIte]
        have hsub : puncture D V y (t + 1) \ N ⊆ U.filter (fun x => RelV D V b y x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_nf stepL m j y x hj1 (by omega) hy_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              exact (hxN (show x ∈ L (k + 1) from haeq ▸ hxa)).elim
          have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low y hyV (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 1)) (t := N)
        have hc3 := card_le_card hsub
        rw [htb1] at hc1 hc2 hc3
        omega
      · simp only [htb1, ↓reduceIte]
        have hsub : puncture D V y (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V b y x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_nf stepL m j y x hj1 (by omega) hy_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · by_cases hak1 : a = k + 1
              · exact (hxNT (mem_union_left _ (show x ∈ L (k + 1) from hak1 ▸ hxa))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low y hyV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 2)) (t := N ∪ T)
        have hc3 := card_union_le N T
        have hc4 := card_le_card hsub
        dsimp only [T] at hc2 hc3 hc4; omega
  have hinR_ell : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 + ellSubdiag (q + 1) k b N.card loss P j ≤ U.card := by
    intro j hj z hz
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    let inR := U.filter (fun y => RelV D V b y z)
    let outR := U.filter (fun x => RelV D V b z x)
    have hdisj1 : Disjoint inR outR := by
      apply disjoint_left.mpr; intro w h1 h2
      exact relV_asymm free h2b (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hnotin1 : z ∉ inR := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outR := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inR ∪ outR) ⊆ U := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hzU
      · rcases mem_union.mp hx' with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp h2).1
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj1] at hc
    have hlo := houtR j hj z hz
    dsimp only [inR, outR] at hc; omega
  have hinR_d : ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaSubdiag q (q + 1) k b N.card loss d P j ≤ U.card := by
    intro d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    let h := max 1 (N.card + d - (q + 1))
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_of_no_complete_fan (U := U) (N := N) (T := T)
        (d := d) (h := h) (loss := loss) free hq1 hNV hTV hUN hNT hclosedU hclosedN
        (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noFan
        nq (le_max_left _ _) hdh (by dsimp only [h]; omega) (by omega) short hsafe_or
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billSubdiag q (q + 1) loss N.card d := by
      dsimp only [billSubdiag, h] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ a b, F (eMap a) (eMap b) = D a b := fun a b => by rw [hFarc, hpe, hpe]
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hzUS : z ∈ U ∪ S := mem_union_left _ hzU
    have hez : eMap z ∈ Uc := heMem z hzUS
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    let a := q - b
    let t := k - j
    have hpref : ∀ s ≤ min t a, P s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨_, hwkU⟩ := walk_in_layers_nf stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono (by
            intro u hu; obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩))
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ (by
            have hm' := (walk_in_layers_nf stepL m j z w hj1 (by omega) hz_in hwk).1
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hm'
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)), m, hms, hwF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (low z (hUV hzU) s (by omega)).trans hc
    have hjump : t + 1 ≤ a → P (t + 1) + d - (q + 1) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hta
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers_nf stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_nf (L := L) (k := k) rfl stepL hj1 (by omega) hz_in hwUS hwk
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) :=
          mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hne
      have hc1 := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc1
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      have hc3 := card_sdiff_add_card_eq_card sn
      have hlo := low z (hUV hzU) (t + 1) (by omega)
      dsimp only [h] at sc ⊢; omega
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg hPmono (by omega : d ≤ q + 1) hpref hjump hd2 hdq
      (by dsimp only [a]; omega)
    let inR := U.filter (fun y => RelV D V b y z)
    let Pz := puncture F Uc (eMap z) a
    have hdisj_inP : Disjoint (inR.image eMap) Pz := by
      apply disjoint_left.mpr; intro x hx1 hx2
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx1
      obtain ⟨m1, hm1, hm1b, wk1⟩ := relV_walk_pos (mem_filter.mp hw).2
      obtain ⟨m2, hm2, hwm2⟩ := mem_biUnion.mp hx2
      obtain ⟨hm21, hm2a⟩ := mem_Icc.mp hm2
      have wk2F := bfs_depth m2 (eMap w) hwm2
      have wk2D : Walk D V z w m2 := by
        have := proj_walk hpV hFarc wk2F; rwa [hpe, hpe] at this
      exact free z (m2 + m1) (by omega) (by omega) (wk2D.append wk1)
    have hnotin_in : eMap z ∉ inR.image eMap := by
      intro hx; obtain ⟨w, hw, hweq⟩ := mem_image.mp hx
      exact relV_irrefl ((heInj hweq) ▸ (mem_filter.mp hw).2)
    have hsub_Uc : insert (eMap z) (inR.image eMap ∪ Pz) ⊆ Uc := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hez
      · rcases mem_union.mp hx' with h1 | h2
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
          exact heMem w (mem_union_left _ (mem_filter.mp hw).1)
        · exact puncture_sub hez h2
    have hcard := card_le_card hsub_Uc
    rw [card_insert_of_notMem (by simp [Pz, hnotin_in, root_not_mem_puncture]),
      card_union_of_disjoint hdisj_inP, card_image_of_injective _ heInj] at hcard
    have hbase0 : inR.card + 1 ≤ U.card := by
      have hsub0 : insert z inR ⊆ U := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hzU
        · exact (mem_filter.mp hx').1
      have hc0 := card_le_card hsub0
      rw [card_insert_of_notMem (by simp [inR, relV_irrefl])] at hc0
      omega
    dsimp only [deltaSubdiag, a, t, inR, Pz] at hdp hcard hbase0 ⊢
    omega
  have hinR_max : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaMaxSubdiag q (q + 1) k b N.card loss P ds j ≤ U.card := by
    intro j hj z hz
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        (∀ d ∈ l, (U.filter (fun y => RelV D V b y z)).card + 1 +
          deltaSubdiag q (q + 1) k b N.card loss d P j ≤ U.card) →
        (U.filter (fun y => RelV D V b y z)).card + 1 + acc ≤ U.card →
        (U.filter (fun y => RelV D V b y z)).card + 1 +
          l.foldl (fun a d => max a (deltaSubdiag q (q + 1) k b N.card loss d P j)) acc ≤ U.card := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons d rest ih =>
        intro acc hl hacc
        simp only [List.foldl_cons]
        apply ih _ (fun d' hd' => hl d' (List.mem_cons_of_mem d hd'))
        have hd0 := hl d List.mem_cons_self
        omega
    have h0 : (U.filter (fun y => RelV D V b y z)).card + 1 + 0 ≤ U.card := by
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hsub : insert z (U.filter (fun y => RelV D V b y z)) ⊆ U := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hzU
        · exact (mem_filter.mp hx').1
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [relV_irrefl])] at hc
      omega
    exact hfold ds 0 (fun d hd => hinR_d d hd j hj z hz) h0
  have hpoint : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      gSubdiag q (q + 1) k b N.card loss P ds j +
      ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) - 1 + ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    intro j hj z hz
    have h1 := hinR_ell j hj z hz
    have h2 := hinR_max j hj z hz
    have h3 := houtR j hj z hz
    have hmax : (U.filter (fun y => RelV D V b y z)).card + 1 +
        max (ellSubdiag (q + 1) k b N.card loss P j)
          (deltaMaxSubdiag q (q + 1) k b N.card loss P ds j) ≤ U.card := by omega
    dsimp only [gSubdiag]; zify at hmax h3 ⊢; linarith
  have hpair : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun a ha b' hb hne =>
    disj a b' (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne
  have hsum_eq : (∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ)) =
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    exact_mod_cast (sum_outR_eq_sum_inR (U := U) (RelV D V b)).symm
  have hsum_le :
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q (q + 1) k b N.card loss P ds j) +
      ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) +
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    have hL : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q (q + 1) k b N.card loss P ds j =
        ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, gSubdiag q (q + 1) k b N.card loss P ds j := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_const, nsmul_eq_mul]
    rw [hL]
    have hUin : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun y => RelV D V b y z)).card : ℤ) :=
      sum_biUnion hpair
    have hUout : ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun x => RelV D V b z x)).card : ℤ) :=
      sum_biUnion hpair
    have hUconst : (U.card : ℤ) * ((U.card : ℤ) - 1) =
        ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, ((U.card : ℤ) - 1) := by
      rw [← sum_biUnion hpair, sum_const, nsmul_eq_mul]
    rw [hUin, hUout, hUconst, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun z hz => hpoint j hj z hz
  linarith

/-- Low-depth complete-fan-free step at `r = q + 1`. -/
theorem low_depth_noFan_step {D : CH.Digraph} {V : Finset ℕ} {u q k d loss : ℕ}
    (free : QFree D V q) (hq1 : 1 ≤ q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hd1 : 1 ≤ d) (hdq : d ≤ q) (hkq : k + 2 ≤ q)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card)
    (hnq : (bfs D V u (k + 1)).card ≤ q * q)
    (hsafe_or : ((bfs D V u (k + 1)).card - 1) / q ≤ loss ∨
      (loss = 0 ∧ (bfs D V u (k + 1)).card = q + 1))
    (hbud : (puncture D V u k).card + billSubdiag q (q + 1) loss (bfs D V u (k + 1)).card d ≤ q * d) :
    q + 1 ≤ (bfs D V u (k + 2)).card + loss := by
  classical
  by_contra! hshort
  let U := puncture D V u k
  let N := bfs D V u (k + 1)
  let T := bfs D V u (k + 2)
  let h := max 1 (N.card + d - (q + 1))
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  have hUN : Disjoint U N := by
    apply disjoint_left.mpr; intro x hxU hxN
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T := bfs_disj (k + 1) (k + 2) (by omega)
  obtain ⟨S, sn, sc, hpos, hcost⟩ :=
    closed_shell_retained_budget_of_no_complete_fan (U := U) (N := N) (T := T)
      (d := d) (h := h) (loss := loss) free hq1 (bfs_sub hu (k + 1)) (bfs_sub hu (k + 2))
      hUN hNT
      (fun v hv x hx => by have := puncture_step free hu (by omega) hv hx; rwa [puncture_succ] at this)
      (fun z hz x hx => by
        have z1 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ hz
        have := puncture_step free hu (by omega) z1 hx
        rwa [puncture_succ (k := k + 1), puncture_succ (k := k)] at this)
      (fun v hv => deg v (puncture_sub hu hv)) (fun z hz => deg z (bfs_sub hu (k + 1) hz))
      noFan hnq (le_max_left _ _) hdh (by dsimp only [h]; omega) hd1 hshort hsafe_or
  have hUSV : U ∪ S ⊆ V := union_subset (puncture_sub hu) (sn.trans (bfs_sub hu (k + 1)))
  have hUSne : (U ∪ S).Nonempty := (card_pos.mp (by omega : 0 < S.card)).mono subset_union_right
  have hdef := deficiency_bound_of_size (above_diagonal_all hdq) (free.mono_set hUSV) hpos hUSne
  dsimp only [billSubdiag, U, N, h] at hbud hcost hdef
  omega

/-- Without a complete fan, layer 2 from every `u ∈ V` has size at least `q + 1`! -/
theorem noFan_layer2_ge {D : CH.Digraph} {V : Finset ℕ} {u q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T') :
    q + 1 ≤ (bfs D V u 2).card := by
  classical
  let L1 := bfs D V u 1
  let L2 := bfs D V u 2
  have hL1sub : L1 ⊆ V := bfs_sub hu 1
  have hL2sub : L2 ⊆ V := bfs_sub hu 2
  have hL1card : L1.card = q + 1 := by
    dsimp only [L1]; rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
  have hclosed1 : ∀ x ∈ L1, outN D V x ⊆ L1 ∪ L2 := by
    intro x hx y hy
    have hp := puncture_step (k := 1) free hu (by omega)
      (mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hx⟩) hy
    rw [puncture_succ, puncture, Icc_self, singleton_biUnion] at hp
    exact hp
  by_cases hsink : ∃ s ∈ L1, outN D L1 s = ∅
  · obtain ⟨s, hs, h0⟩ := hsink
    have hsub : outN D V s ⊆ L2 := by
      intro y hy
      rcases mem_union.mp (hclosed1 s hs hy) with hy1 | hy2
      · have : y ∈ outN D L1 s := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
        rw [h0] at this; exact absurd this (notMem_empty y)
      · exact hy2
    exact (reg s (hL1sub hs)).ge.trans (card_le_card hsub)
  · push Not at hsink
    have hmin1 : ∀ x ∈ L1, 1 ≤ (outN D L1 x).card := fun x hx => card_pos.mpr (hsink x hx)
    have hdeg1 := qfree_card_succ_outdeg_one (by omega) (free.mono_set hL1sub) hL1card hmin1
    by_contra! hlt
    have hL2le : L2.card ≤ q := by dsimp only [L2]; omega
    have hL2full : L2.card = q ∧ ∀ x ∈ L1, L2 ⊆ outN D V x := by
      have hall : ∀ x ∈ L1, L2.card = q ∧ L2 ⊆ outN D V x := by
        intro x hx
        have hsplit : outN D V x ⊆ outN D L1 x ∪ outN D L2 x := by
          intro y hy
          rcases mem_union.mp (hclosed1 x hx hy) with hy1 | hy2
          · exact mem_union_left _ (mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨hy2, (mem_outN.mp hy).2⟩)
        have hc := (reg x (hL1sub hx)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
        rw [hdeg1 x hx] at hc
        have hsub2 : outN D L2 x ⊆ L2 := fun y hy => (mem_outN.mp hy).1
        have hce : (outN D L2 x).card = L2.card := by have := card_le_card hsub2; omega
        have heq2 : outN D L2 x = L2 := eq_of_subset_of_card_le hsub2 hce.ge
        refine ⟨by omega, fun y hy => ?_⟩
        rw [← heq2] at hy
        exact mem_outN.mpr ⟨hL2sub (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
      obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < L1.card)
      exact ⟨(hall x0 hx0).1, fun x hx => (hall x hx).2⟩
    exact noFan L1 L2 ⟨hL1sub, hL2sub, bfs_disj 1 2 (by decide), hL1card, hL2full.1,
      fun x hx => ⟨hdeg1 x hx, hL2full.2 x hx⟩⟩

/-! ### 3. Ideal `P₀(j) = (q + 1) * j` Algebra & Theorem 3 Symbolic Closure (`236 ≤ q`) -/

/-- Exact convolution identity for `P₀(j) = (q + 1) * j`. -/
theorem p0_conv_closed (q k : ℕ) :
    2 * (∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k - j + 1))) = (q + 1) * (q + 1) * k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ j ∈ Icc 1 (k + 1), (q + 1) * ((q + 1) * (k + 1 - j + 1)) =
        (∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k - j + 1))) + (q + 1) * ((q + 1) * (k + 1)) := by
      rw [sum_Icc_succ_top (by omega)]
      have hshift : ∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k + 1 - j + 1)) =
          (∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k - j + 1))) +
          ∑ _j ∈ Icc 1 k, (q + 1) * (q + 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := (mem_Icc.mp hj).2
        have h1 : k + 1 - j + 1 = (k - j + 1) + 1 := by omega
        rw [h1]; ring
      rw [hshift, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, smul_eq_mul]
      have hlast : k + 1 - (k + 1) + 1 = 1 := by omega
      rw [hlast]; ring
    rw [hsplit, Nat.mul_add, ih]; ring

/-- Exact Abel residual for `P₀(j) = (q + 1) * j` when `nCard + x = (q + 1) + e`. -/
theorem p0_abel_rhs {q k e x nCard : ℕ} (hNx : nCard + x = (q + 1) + e) :
    (((q + 1) * k + x : ℕ) : ℤ) * ((((q + 1) * k + x : ℕ) : ℤ) - 1) -
      ((∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
          (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) +
        (x : ℤ) * (2 * ((((q + 1) : ℕ) : ℤ) - (nCard : ℤ)))) =
    (((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) +
      (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ)) := by
  have hdiff : ∀ j ∈ Icc 1 k,
      (((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hmul : (q + 1) * j = (q + 1) * (j - 1) + (q + 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      ring
    rw [hmul, Nat.cast_add]; ring
  have hsum : ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
        (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) =
      2 * ((∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k - j + 1)) : ℕ) : ℤ) -
        2 * ((q + 1 : ℕ) : ℤ) * (k : ℤ) * (nCard : ℤ) := by
    have h1 : ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
          (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) =
        ∑ j ∈ Icc 1 k, (2 * (((q + 1) * ((q + 1) * (k - j + 1)) : ℕ) : ℤ) -
          2 * ((q + 1 : ℕ) : ℤ) * (nCard : ℤ)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [hdiff j hj]; push_cast; ring
    rw [h1, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
        nsmul_eq_mul, Nat.cast_sum]
    ring
  have hconvZ : (2 : ℤ) * ((∑ j ∈ Icc 1 k, (q + 1) * ((q + 1) * (k - j + 1)) : ℕ) : ℤ) =
      (((q + 1) * (q + 1) * k * (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast p0_conv_closed q k
  have hNxZ : (nCard : ℤ) + (x : ℤ) = (q : ℤ) + 1 + (e : ℤ) := by exact_mod_cast hNx
  rw [hsum, hconvZ]; push_cast
  linear_combination 2 * ((q : ℤ) + 1) * (k : ℤ) * hNxZ

/-- Zero-shift completion-bill bound for `P₀(j) = (q + 1) * j` at `r = q + 1`. -/
theorem billSubdiag_p0_le {q d e nCard x : ℕ}
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (he : e ≤ q)
    (hNx : nCard + x = (q + 1) + e) (hNpos : 1 ≤ nCard) :
    (billSubdiag q (q + 1) e nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by
  unfold billSubdiag; dsimp only
  set h := max 1 (nCard + d - (q + 1))
  have hN3q : nCard ≤ 4 * q := by omega
  have hpeel4 : peelCap q nCard - peelCap q (nCard - h) ≤ (nCard - q) + (nCard - 2 * q) := by
    have h1 := peelCap_le_of_le_four_q (q := q) (M := nCard) hN3q
    have h2 : nCard - 3 * q = 0 := by omega
    omega
  by_cases hhigh : d ≤ e + 1
  · have h0 : d - (e + 1) = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero]
    have hle_max : ((d + q + 2 : ℕ) : ℤ) ≤ ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by
      exact_mod_cast le_max_right (d * d - e * e + 1) (d + q + 2)
    have h1 : ((h + (peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤
        ((d + q + 2 : ℕ) : ℤ) := by
      by_cases hsmall : nCard + d ≤ q + 1
      · have hh : h = 1 := by dsimp only [h]; omega
        have hnq : nCard - q = 0 := by omega
        have hn2q : nCard - 2 * q = 0 := by omega
        omega
      · have hh : h = nCard + d - (q + 1) := by dsimp only [h]; omega
        have hn2q : nCard - 2 * q ≤ 1 := by omega
        omega
    linarith only [h1, hle_max]
  · have hed : e + 1 < d := by omega
    have hN2q : nCard ≤ 2 * q := by omega
    have hpeel_le : peelCap q nCard - peelCap q (nCard - h) ≤ nCard - q := by
      have := peelCap_le_of_le_two_q hN2q; omega
    by_cases hsmall : nCard + d ≤ q + 1
    · have hh : h = 1 := by dsimp only [h]; omega
      have hnq : nCard - q = 0 := by omega
      have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
      rw [hpeel0, Nat.add_zero, hh, one_mul]
      have hle_max : ((d + q + 2 : ℕ) : ℤ) ≤ ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by
        exact_mod_cast le_max_right (d * d - e * e + 1) (d + q + 2)
      have h1 : ((1 + (d - (e + 1)) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ ((d + q + 2 : ℕ) : ℤ) := by omega
      linarith only [h1, hle_max]
    · have hh : h = nCard + d - (q + 1) := by dsimp only [h]; omega
      have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (x : ℤ) := by omega
      have hdeZ : ((d - e : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) := Nat.cast_sub (by omega)
      have hmul_eq : h + h * (d - (e + 1)) = h * (d - e) := by
        have : 1 + (d - (e + 1)) = d - e := by omega
        calc h + h * (d - (e + 1)) = h * (1 + (d - (e + 1))) := by ring
          _ = h * (d - e) := by rw [this]
      have hsqZ : ((d * d - e * e : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e := by
        have : e * e ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.cast_sub this]; push_cast; ring
      have hprod : ((h * (d - e) : ℕ) : ℤ) =
          ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ)) := by
        rw [Nat.cast_mul, hhZ, hdeZ]
      have hle_max : ((d * d - e * e + 1 : ℕ) : ℤ) ≤
          ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) := by
        exact_mod_cast le_max_left (d * d - e * e + 1) (d + q + 2)
      by_cases hnq : nCard ≤ q
      · have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
        rw [hpeel0, Nat.add_zero, hmul_eq]
        have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) :=
          mul_nonneg (Nat.cast_nonneg x) (by omega)
        have henon : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ)) + (x : ℤ) - (e : ℤ) =
            (d : ℤ) * d - (e : ℤ) * e - (e : ℤ) - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) := by ring
        push_cast at hprod hle_max ⊢; linarith only [hprod, hident, hxnon, henon, hsqZ, hle_max]
      · have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ 1 := by
          omega
        rw [hmul_eq, Nat.cast_add]
        have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg x) (by omega)
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ)) =
            (d : ℤ) * d - (e : ℤ) * e - (x : ℤ) * ((d : ℤ) - (e : ℤ)) := by ring
        push_cast at hprod hle_max ⊢; linarith only [hprod, hident, hxnon, hpeelZ, hsqZ, hle_max]

/-- General 1-piece `(d, t, z)` step for `P₀(j) = (q + 1) * j` in a complete-fan-free host
(reusable by both the symbolic `236 ≤ q` proof and finite-box closures!). -/
theorem subdiag1_noFan_step_of_params {D : CH.Digraph} {V : Finset ℕ} {u q k e d t z : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T')
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → (q + 1) * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = (q + 1) * (k + 1) + e)
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (hdk : d ≤ k + 2) (hda : d < q - k)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hz1 : 1 ≤ z) (hzk : z ≤ k)
    (hB_ge2 : 2 * (q + 1) ≤ d * (q - k - d) - 1)
    (hC_ge2 : 2 * (q + 1) ≤ d * (q - k) - d - q - 2)
    (hp1 : t * (t * (t - 1) * (q + 1)) + 2 * t * k * q + 2 * k * k <
      2 * t * t * (d * (q - k - d) - 1))
    (hp2 : z * (z - 1) * (q + 1) + 2 * k * (3 * q) <
      2 * z * (d * (q - k) - d - q - 2)) :
    (q + 1) * (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  have hnxt := puncture_next_card D V u (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hnxt
  by_contra! hfail
  have he : e ≤ q := by
    have hmul : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
    omega
  have hshort : (bfs D V u (k + 2)).card + e < q + 1 := by
    have hmul : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
    omega
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - (q + 1) * k
  have hUcard : (puncture D V u k).card = (q + 1) * k + x := by dsimp only [x]; omega
  set N := bfs D V u (k + 1)
  have hNcard : N.card + x = (q + 1) + e := by
    have := puncture_next_card D V u k
    have hmul : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
    dsimp only [N]; omega
  have hP0_mono : ∀ s, (q + 1) * s ≤ (q + 1) * (s + 1) := fun s => Nat.mul_le_mul_left _ (Nat.le_succ s)
  have hNpos : 1 ≤ N.card := by
    have h1 : q + 1 ≤ (q + 1) * (k + 1) := Nat.le_mul_of_pos_right (q + 1) (by omega)
    exact layer_next_pos_subdiag (P := fun s => (q + 1) * s) (r := q + 1) free hu hk1 (by omega)
      (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
  have hN2q1 : N.card ≤ 2 * q + 1 := by omega
  have hnq : N.card ≤ q * q := by
    have hq3 : 3 ≤ q := by
      have : 2 * (q + 1) ≤ d * (q - k - d) - 1 := hB_ge2
      have : q - k - d < q := by omega
      have : d < q := by omega
      omega
    nlinarith only [hN2q1, hq3]
  have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
    by_cases he0 : e = 0
    · by_cases hNq : N.card ≤ q
      · left; rw [Nat.div_eq_of_lt (by omega)]; omega
      · right; exact ⟨he0, by omega⟩
    · left
      by_cases he1 : e = 1
      · have hlt : N.card - 1 < 2 * q := by omega
        have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        omega
      · have hlt : N.card - 1 < 3 * q := by omega
        have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        omega
  have hrel := closed_layer_relV_sum_noFan (L := bfs D V u) (q := q) (k := k)
    (b := k) (loss := e) (P := fun s => (q + 1) * s) (ds := [d]) free (by omega) hk1 hk1 le_rfl (by omega)
    (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
    (fun v hv => (reg v hv).ge) noFan hP0_mono (fun v hv s hs => low v hv s (by omega))
    hshort hNpos hnq hsafe_or (by intro d' hd'; rw [List.mem_singleton.mp hd']; exact ⟨hd2, hdq⟩)
  have habel := abel_antitone_lower (L := bfs D V u) (P := fun s => (q + 1) * s)
    (g := gSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d]) (k := k) (x := x)
    hk1 (by simp) (fun a _ b _ hne => bfs_disj a b hne)
    (fun j _ hjk => low u hu j (by omega)) hUcard
    (fun j _ hjk => gSubdiag_antitone_j hP0_mono (by omega) (by omega))
  let g := gSubdiag q (q + 1) k k N.card e (fun s => (q + 1) * s) [d]
  let f : ℕ → ℤ := fun j => g j - 2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))
  have hf_sum : (∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * f j) +
      (x : ℤ) * f k ≤
      ((q + 1 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) := by
    have hsplit : (∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * g j) +
        (x : ℤ) * g k =
        ((∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * f j) +
          (x : ℤ) * f k) +
        ((∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
          (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ)))) +
          (x : ℤ) * (2 * ((((q + 1 : ℕ) : ℤ)) - (N.card : ℤ)))) := by
      have h1 : ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * g j =
          (∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * f j) +
          ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) *
            (2 * ((((q + 1) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => by dsimp only [f]; ring
      have h2 : g k = f k + 2 * ((((q + 1 : ℕ) : ℤ)) - (N.card : ℤ)) := by
        dsimp only [f]; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]; ring
      rw [h1, h2]; ring
    have hrhs := p0_abel_rhs (q := q) (k := k) (e := e) (x := x) (nCard := N.card) hNcard
    dsimp only at hrhs hrel
    have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (((q + 1) * k + x : ℕ) : ℤ) := by
      exact_mod_cast hUcard
    rw [hUZ] at hrel
    linarith only [hrel, habel, hsplit, hrhs]
  let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billSubdiag q (q + 1) e N.card d : ℤ) +
      ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ))
  let lb : ℕ → ℤ := fun j => max 0 (H - ((q + 1 : ℕ) : ℤ) * ((k - j : ℕ) : ℤ))
  have hlb_le : ∀ j ∈ Icc 1 k, lb j ≤ f j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    set s := k - j with hs
    have hdm_eq : deltaMaxSubdiag q (q + 1) k k N.card e (fun m => (q + 1) * m) [d] j =
        dpMonoSubdiag q (q + 1) d (q - k) (fun m => (q + 1) * m) s -
          billSubdiag q (q + 1) e N.card d := by
      simp [deltaMaxSubdiag, deltaSubdiag, ← hs]
    have hell_ge : ((((q + 1) * (s + 1) : ℕ) : ℤ) - (N.card : ℤ)) ≤
        (ellSubdiag (q + 1) k k N.card e (fun m => (q + 1) * m) j : ℤ) := by
      unfold ellSubdiag; rw [← hs]
      have h1 : ¬ k ≤ s := by omega
      simp only [h1, ↓reduceIte]
      split_ifs
      · by_cases hle : N.card ≤ (q + 1) * (s + 1)
        · rw [Nat.cast_sub hle]
        · omega
      · have hstep : (q + 1) * (s + 1) ≤ (q + 1) * (s + 2) + e + 1 - (q + 1) := by
          have : (q + 1) * (s + 2) = (q + 1) * (s + 1) + (q + 1) := by ring
          omega
        by_cases hle : N.card ≤ (q + 1) * (s + 2) + e + 1 - (q + 1)
        · rw [Nat.cast_sub hle]; omega
        · omega
    have hf_expand : f j =
        (max (ellSubdiag (q + 1) k k N.card e (fun m => (q + 1) * m) j)
             (deltaMaxSubdiag q (q + 1) k k N.card e (fun m => (q + 1) * m) [d] j) : ℤ) +
        (ellSubdiag (q + 1) k k N.card e (fun m => (q + 1) * m) j : ℤ) -
        2 * ((((q + 1) * (s + 1) : ℕ) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f, g, gSubdiag]; rw [← hs, Nat.cast_add, Nat.cast_max]
    dsimp only [lb]; rw [← hs, hf_expand]
    apply max_le
    · have : (ellSubdiag (q + 1) k k N.card e (fun m => (q + 1) * m) j : ℤ) ≤
          max (ellSubdiag (q + 1) k k N.card e (fun m => (q + 1) * m) j : ℤ)
              (deltaMaxSubdiag q (q + 1) k k N.card e (fun m => (q + 1) * m) [d] j : ℤ) :=
        le_max_left _ _
      linarith only [hell_ge, this]
    · have h1 : (deltaMaxSubdiag q (q + 1) k k N.card e (fun m => (q + 1) * m) [d] j : ℤ) ≤
          max (ellSubdiag (q + 1) k k N.card e (fun m => (q + 1) * m) j : ℤ)
              (deltaMaxSubdiag q (q + 1) k k N.card e (fun m => (q + 1) * m) [d] j : ℤ) :=
        le_max_right _ _
      have hF_dm : (dpMonoSubdiag q (q + 1) d (q - k) (fun m => (q + 1) * m) s : ℤ) -
          (billSubdiag q (q + 1) e N.card d : ℤ) ≤
          (deltaMaxSubdiag q (q + 1) k k N.card e (fun m => (q + 1) * m) [d] j : ℤ) := by
        rw [hdm_eq]
        by_cases hle : billSubdiag q (q + 1) e N.card d ≤
            dpMonoSubdiag q (q + 1) d (q - k) (fun m => (q + 1) * m) s
        · rw [Nat.cast_sub hle]
        · omega
      have hlin := dpMonoSubdiag_ge_linear (q := q) (r := q + 1) (d := d) (a := q - k) (t := s)
        (P := fun m => (q + 1) * m) hd2 (by omega) (by omega) (by simp) (by simp)
      have hlinZ : ((d * (q - k) : ℕ) : ℤ) ≤
          (dpMonoSubdiag q (q + 1) d (q - k) (fun m => (q + 1) * m) s : ℤ) := by
        rw [Nat.mul_comm] at hlin; exact_mod_cast hlin
      have hp_eq : (((q + 1) * (s + 1) : ℕ) : ℤ) =
          ((q + 1 : ℕ) : ℤ) * (s : ℤ) + ((q + 1 : ℕ) : ℤ) := by push_cast; ring
      dsimp only [H]; linarith only [hell_ge, h1, hF_dm, hlinZ, hp_eq]
  have hbill := billSubdiag_p0_le hd2 hdq he hNcard hNpos
  have hNxZ : (N.card : ℤ) - ((q + 1 : ℕ) : ℤ) = (e : ℤ) - (x : ℤ) := by
    have : (N.card : ℤ) + (x : ℤ) = ((q + 1 : ℕ) : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
    linarith only [this]
  have hH_ge : ((d * (q - k) : ℕ) : ℤ) - ((max (d * d - e * e + 1) (d + q + 2) : ℕ) : ℤ) ≤ H := by
    dsimp only [H]; linarith only [hbill, hNxZ]
  let Bnat := d * (q - k - d) - 1
  let Cnat := d * (q - k) - d - q - 2
  have hcasesH : (Bnat : ℤ) + (e : ℤ) ^ 2 ≤ H ∨ (Cnat : ℤ) ≤ H := by
    by_cases hm : d + q + 2 ≤ d * d - e * e + 1
    · left
      have hed : e < d := by
        by_contra hge
        have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
        omega
      rw [max_eq_left hm] at hH_ge
      have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
      have h1 : ((d * d - e * e + 1 : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
      have h2 : ((d * (q - k - d) : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) * d := by
        have hda' : d ≤ q - k := by omega
        rw [Nat.cast_mul, Nat.cast_sub hda', Nat.cast_mul]; ring
      have hB1 : 1 ≤ d * (q - k - d) := by omega
      have h3 : (Bnat : ℤ) = ((d * (q - k - d) : ℕ) : ℤ) - 1 := by
        dsimp only [Bnat]; rw [Nat.cast_sub hB1]; simp
      nlinarith only [hH_ge, h1, h2, h3]
    · right
      rw [max_eq_right (by omega)] at hH_ge
      have hC1 : d + q + 2 ≤ d * (q - k) := by omega
      have h3 : (Cnat : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) - (q : ℤ) - 2 := by
        have hsub : Cnat + (d + q + 2) = d * (q - k) := by dsimp only [Cnat]; omega
        have hZ : (Cnat : ℤ) + ((d + q + 2 : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) := by exact_mod_cast hsub
        push_cast at hZ ⊢; linarith only [hZ]
      push_cast at hH_ge h3; linarith only [hH_ge, h3]
  have hH_big : 2 * ((q + 1 : ℕ) : ℤ) ≤ H := by
    have hBZ : 2 * ((q + 1 : ℕ) : ℤ) ≤ (Bnat : ℤ) := by exact_mod_cast hB_ge2
    have hCZ : 2 * ((q + 1 : ℕ) : ℤ) ≤ (Cnat : ℤ) := by exact_mod_cast hC_ge2
    rcases hcasesH with h | h
    · linarith only [h, hBZ, sq_nonneg (e : ℤ)]
    · linarith only [h, hCZ]
  have hS_le : ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤
      ∑ j ∈ Icc 1 k, ((((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ)) * f j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hdiff : (((q + 1) * j : ℕ) : ℤ) - (((q + 1) * (j - 1) : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) := by
      have hmul : (q + 1) * j = (q + 1) * (j - 1) + (q + 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        ring
      rw [hmul, Nat.cast_add]; ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_left (hlb_le j hj) (Nat.cast_nonneg _)
  have hfk_ge : H ≤ f k := by
    have h1 := hlb_le k (mem_Icc.mpr ⟨hk1, le_rfl⟩)
    dsimp only [lb] at h1
    rw [Nat.sub_self, Nat.cast_zero, mul_zero, sub_zero, max_eq_right (by linarith only [hH_big])] at h1
    exact h1
  have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * (x : ℤ) ≤
      (x : ℤ) * f k := by
    have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
    have h4 : (0 : ℤ) ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)))) := by
      refine mul_nonneg hx0 ?_
      push_cast at hH_big hNxZ ⊢; linarith only [hfk_ge, hH_big, hNxZ, heZ, hx0]
    linarith only [h4]
  have hS_upper : ∑ j ∈ Icc 1 k, lb j ≤ (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) := by
    have h1 : ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤
        ((q + 1 : ℕ) : ℤ) * ((k : ℤ) * ((q : ℤ) + 2 * (e : ℤ))) := by
      linarith only [hf_sum, hS_le, hx_end]
    exact le_of_mul_le_mul_left h1 (by positivity)
  have htail_lb : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      2 * (m : ℤ) * H - (m : ℤ) * ((m : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) ≤ 2 * (∑ j ∈ Icc 1 k, lb j) := by
    intro m hm1 hmk
    have h := last_layers_twoPiece (r := q + 1) (d := q + 1) (R := q + 1) (tcap := 0)
      (k := k) (t := m) (m1 := 1) H le_rfl le_rfl le_rfl hm1 hmk (by omega)
    have hpen : (twoPiecePenalty (q + 1) (q + 1) m 1 : ℤ) =
        (m : ℤ) * ((m : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) := by
      unfold twoPiecePenalty; push_cast [Nat.cast_sub hm1]; ring
    have heq : ∑ j ∈ Icc 1 k, rampBoost H (q + 1) (q + 1) 0 k j = ∑ j ∈ Icc 1 k, lb j := by
      refine sum_congr rfl fun j _ => ?_
      dsimp only [rampBoost, lb]; simp
    rw [hpen, heq] at h; exact h
  rcases hcasesH with hlow | hbig
  · have hlayers := htail_lb t ht1 htk
    have hp1Z : (t : ℤ) * ((t : ℤ) * ((t : ℤ) - 1) * ((q + 1 : ℕ) : ℤ)) +
        2 * (t : ℤ) * (k : ℤ) * (q : ℤ) + 2 * (k : ℤ) ^ 2 < 2 * (t : ℤ) ^ 2 * (Bnat : ℤ) := by
      have hcast : ((t * (t * (t - 1) * (q + 1)) + 2 * t * k * q + 2 * k * k : ℕ) : ℤ) <
          ((2 * t * t * Bnat : ℕ) : ℤ) := Nat.cast_lt.mpr hp1
      push_cast [Nat.cast_sub ht1] at hcast ⊢
      linarith only [hcast]
    have hdebt := mul_le_mul_of_nonneg_left hS_upper (show (0 : ℤ) ≤ 2 * (t : ℤ) by positivity)
    have harea := mul_le_mul_of_nonneg_left hlayers (Nat.cast_nonneg t)
    have hup := mul_le_mul_of_nonneg_left hlow (show (0 : ℤ) ≤ 2 * (t : ℤ) ^ 2 by positivity)
    linarith only [hdebt, harea, hup, hp1Z, sq_nonneg ((t : ℤ) * (e : ℤ) - (k : ℤ))]
  · have hlayers := htail_lb z hz1 hzk
    have hp2Z : (z : ℤ) * ((z : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) + 2 * (k : ℤ) * (3 * (q : ℤ)) <
        2 * (z : ℤ) * (Cnat : ℤ) := by
      have hcast : ((z * (z - 1) * (q + 1) + 2 * k * (3 * q) : ℕ) : ℤ) <
          ((2 * z * Cnat : ℕ) : ℤ) := Nat.cast_lt.mpr hp2
      push_cast [Nat.cast_sub hz1] at hcast ⊢
      linarith only [hcast]
    have hup := mul_le_mul_of_nonneg_left hbig (show (0 : ℤ) ≤ 2 * (z : ℤ) by positivity)
    have hecap : (k : ℤ) * ((q : ℤ) + 2 * (e : ℤ)) ≤ (k : ℤ) * (3 * (q : ℤ)) := by
      have heZ : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast he
      exact mul_le_mul_of_nonneg_left (by linarith only [heZ]) (Nat.cast_nonneg k)
    linarith only [hS_upper, hlayers, hup, hecap, hp2Z]

private theorem noFan_moments_ge_236 {q : ℕ} (hq236 : 236 ≤ q) :
    let d := q / 4 + 1
    2 * (q + 1) ≤ d * (q / 2 + 2 - d) - 1 ∧
    2 * (q + 1) ≤ d * (q / 2 + 2) - d - q - 2 ∧
    16 * (16 * 15 * (q + 1)) + 2 * 16 * (q - q / 2 - 2) * q +
        2 * (q - q / 2 - 2) * (q - q / 2 - 2) <
      2 * 16 * 16 * (d * (q / 2 + 2 - d) - 1) ∧
    29 * 28 * (q + 1) + 2 * (q - q / 2 - 2) * (3 * q) <
      2 * 29 * (d * (q / 2 + 2) - d - q - 2) := by
  intro d
  let v := q / 4 - 59
  have hcases : q = 4 * v + 236 ∨ q = 4 * v + 237 ∨ q = 4 * v + 238 ∨ q = 4 * v + 239 := by
    dsimp only [v]; omega
  rcases hcases with hq | hq | hq | hq
  all_goals
    have hd_eq : d = v + 60 := by dsimp only [d]; omega
    rw [hd_eq]
  · rw [show q / 2 + 2 = 2 * v + 120 by omega, show q - q / 2 - 2 = 2 * v + 116 by omega,
        show 2 * v + 120 - (v + 60) = v + 60 by omega, hq]
    have hsub1 : (v + 60) * (v + 60) - 1 = v * v + 120 * v + 3599 := by
      have : (v + 60) * (v + 60) = (v * v + 120 * v + 3599) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 120) - (v + 60) - (4 * v + 236) - 2 = 2 * v * v + 235 * v + 6902 := by
      have : (v + 60) * (2 * v + 120) = (2 * v * v + 235 * v + 6902) + (v + 60) + (4 * v + 236) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 120 by omega, show q - q / 2 - 2 = 2 * v + 117 by omega,
        show 2 * v + 120 - (v + 60) = v + 60 by omega, hq]
    have hsub1 : (v + 60) * (v + 60) - 1 = v * v + 120 * v + 3599 := by
      have : (v + 60) * (v + 60) = (v * v + 120 * v + 3599) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 120) - (v + 60) - (4 * v + 237) - 2 = 2 * v * v + 235 * v + 6901 := by
      have : (v + 60) * (2 * v + 120) = (2 * v * v + 235 * v + 6901) + (v + 60) + (4 * v + 237) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 121 by omega, show q - q / 2 - 2 = 2 * v + 117 by omega,
        show 2 * v + 121 - (v + 60) = v + 61 by omega, hq]
    have hsub1 : (v + 60) * (v + 61) - 1 = v * v + 121 * v + 3659 := by
      have : (v + 60) * (v + 61) = (v * v + 121 * v + 3659) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 121) - (v + 60) - (4 * v + 238) - 2 = 2 * v * v + 236 * v + 6960 := by
      have : (v + 60) * (2 * v + 121) = (2 * v * v + 236 * v + 6960) + (v + 60) + (4 * v + 238) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 121 by omega, show q - q / 2 - 2 = 2 * v + 118 by omega,
        show 2 * v + 121 - (v + 60) = v + 61 by omega, hq]
    have hsub1 : (v + 60) * (v + 61) - 1 = v * v + 121 * v + 3659 := by
      have : (v + 60) * (v + 61) = (v * v + 121 * v + 3659) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 121) - (v + 60) - (4 * v + 239) - 2 = 2 * v * v + 236 * v + 6959 := by
      have : (v + 60) * (2 * v + 121) = (2 * v * v + 236 * v + 6959) + (v + 60) + (4 * v + 239) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩

/-- Ideal floor `|puncture(u, j)| ≥ (q + 1) * j` up to `q - q / 2` in any complete-fan-free
`(q + 1)`-out-regular `q`-free host (`236 ≤ q`). -/
theorem subdiag1_noFan_floor_ge_236 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq236 : 236 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (noFan : ∀ N' T', ¬ IsCompleteFan D V q N' T') :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, (q + 1) * j ≤ (puncture D V u j).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u hu
    by_cases hj2 : j ≤ 2
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [puncture_zero]
      · rw [Nat.mul_one, puncture_card, Icc_self, sum_singleton,
            bfs_one_eq_outN free (by omega) hu, reg u hu]
      · have h1 : (bfs D V u 1).card = q + 1 := by
          rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
        have h2 := noFan_layer2_ge (by omega) free hu reg noFan
        rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have low : ∀ v ∈ V, ∀ s, s < k + 2 → (q + 1) * s ≤ (puncture D V v s).card :=
        fun v hv s hs => ih s hs (by omega) v hv
      obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
      by_cases hlowk : k < q / 4
      · have hnxt := puncture_next_card D V u (k + 1)
        rw [show k + 1 + 1 = k + 2 by omega] at hnxt
        by_contra! hfail
        have he : e ≤ q := by
          have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
          omega
        have hPge := low u hu k (by omega)
        let x := (puncture D V u k).card - (q + 1) * k
        have hUcard : (puncture D V u k).card = (q + 1) * k + x := by dsimp only [x]; omega
        set N := bfs D V u (k + 1)
        have hNcard : N.card + x = (q + 1) + e := by
          have := puncture_next_card D V u k
          have : (q + 1) * (k + 1) = (q + 1) * k + (q + 1) := by ring
          dsimp only [N]; omega
        have hNpos : 1 ≤ N.card := by
          have h1 : q + 1 ≤ (q + 1) * (k + 1) := Nat.le_mul_of_pos_right (q + 1) (by omega)
          exact layer_next_pos_subdiag (P := fun s => (q + 1) * s) (r := q + 1) free hu (by omega) (by omega)
            (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
        have hN2q1 : N.card ≤ 2 * q + 1 := by omega
        have hnq : N.card ≤ q * q := by nlinarith only [hN2q1, hq236]
        have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card = q + 1) := by
          by_cases he0 : e = 0
          · by_cases hNq : N.card ≤ q
            · left; rw [Nat.div_eq_of_lt (by omega)]; omega
            · right; exact ⟨he0, by omega⟩
          · left
            by_cases he1 : e = 1
            · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
              omega
            · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
              omega
        set dL := q / 2
        have hshift := billSubdiag_p0_le (d := dL) (by dsimp only [dL]; omega)
          (by dsimp only [dL]; omega) he hNcard hNpos
        have hbill_le : x + billSubdiag q (q + 1) e N.card dL ≤ dL * dL + 1 := by
          have hdL_ge : 118 ≤ dL := by dsimp only [dL]; omega
          have hq_le : q ≤ 2 * dL + 1 := by dsimp only [dL]; omega
          have hZ : ((x + billSubdiag q (q + 1) e N.card dL : ℕ) : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
            by_cases hm : dL + q + 2 ≤ dL * dL - e * e + 1
            · rw [max_eq_left hm] at hshift
              by_cases hed : e ≤ dL
              · have hesq : e ≤ e * e := by
                  rcases Nat.eq_zero_or_pos e with rfl | hp
                  · simp
                  · exact Nat.le_mul_of_pos_left e hp
                have hsub : e * e ≤ dL * dL := Nat.mul_le_mul hed hed
                have hcast : ((dL * dL - e * e + 1 : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
                  rw [Nat.cast_add, Nat.cast_sub hsub]
                  have : (e : ℤ) ≤ ((e * e : ℕ) : ℤ) := by exact_mod_cast hesq
                  push_cast at this ⊢; linarith only [this]
                push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
              · have h0 : dL * dL - e * e = 0 :=
                  Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
                rw [h0] at hshift
                have he_le : e ≤ dL * dL := by nlinarith only [hdL_ge, hq_le, he]
                have hcast : (1 : ℤ) + (e : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
                  push_cast; exact_mod_cast (show 1 + e ≤ dL * dL + 1 by omega)
                push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
            · rw [max_eq_right (by omega)] at hshift
              have hsmall : dL + q + 2 + e ≤ dL * dL + 1 := by nlinarith only [hdL_ge, hq_le, he]
              have hcast : ((dL + q + 2 : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL + 1 : ℕ) : ℤ) := by
                exact_mod_cast hsmall
              push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
          exact_mod_cast hZ
        have hbud : (puncture D V u k).card + billSubdiag q (q + 1) e N.card dL ≤ q * dL := by
          rw [hUcard]
          have hk_le : k ≤ q / 4 - 1 := by omega
          have hp_k : (q + 1) * k ≤ (q + 1) * (q / 4 - 1) := Nat.mul_le_mul_left _ hk_le
          have h1 : 4 * (q / 4) ≤ q := by omega
          have h2 : 2 * dL ≤ q := by dsimp only [dL]; omega
          have h3 : q ≤ 2 * dL + 1 := by dsimp only [dL]; omega
          have hq4 : 59 ≤ q / 4 := by omega
          have hsub : (q + 1) * (q / 4 - 1) + (q + 1) = (q + 1) * (q / 4) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          have h4 : (q + 1) * (q / 4 - 1) + (dL * dL + 1) ≤ q * dL := by
            nlinarith only [h1, h2, h3, hq4, hq236, hsub]
          omega
        have hok := low_depth_noFan_step free (by omega) hu (fun v hv => (reg v hv).ge) noFan
          (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) (by omega) hNpos hnq hsafe_or hbud
        have : (q + 1) * (k + 2) = (q + 1) * (k + 1) + (q + 1) := by ring
        omega
      · obtain ⟨hB2, hC2, hp1, hp2⟩ := noFan_moments_ge_236 hq236
        set d := q / 4 + 1
        have ha_lo : q / 2 + 2 ≤ q - k := by omega
        have hk_hi : k ≤ q - q / 2 - 2 := by omega
        have hB_mono : d * (q / 2 + 2 - d) - 1 ≤ d * (q - k - d) - 1 := by
          have := Nat.mul_le_mul_left d (show q / 2 + 2 - d ≤ q - k - d by omega); omega
        have hC_mono : d * (q / 2 + 2) - d - q - 2 ≤ d * (q - k) - d - q - 2 := by
          have := Nat.mul_le_mul_left d ha_lo; omega
        apply subdiag1_noFan_step_of_params (d := d) (t := 16) (z := 29)
          (by omega) free hu reg noFan (by omega) hj low prev
          (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega)
          (by dsimp only [d]; omega) (by decide) (by omega) (by decide) (by omega)
          (hB2.trans hB_mono) (hC2.trans hC_mono)
        · have hm1 : 2 * 16 * k * q ≤ 2 * 16 * (q - q / 2 - 2) * q :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_hi)
          have hm2 : 2 * k * k ≤ 2 * (q - q / 2 - 2) * (q - q / 2 - 2) := by
            rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk_hi hk_hi)
          have hm3 : 2 * 16 * 16 * (d * (q / 2 + 2 - d) - 1) ≤
              2 * 16 * 16 * (d * (q - k - d) - 1) := Nat.mul_le_mul_left _ hB_mono
          have hp1' : 16 * (16 * (16 - 1) * (q + 1)) + 2 * 16 * (q - q / 2 - 2) * q +
              2 * (q - q / 2 - 2) * (q - q / 2 - 2) <
              2 * 16 * 16 * (d * (q / 2 + 2 - d) - 1) := hp1
          omega
        · have hm1 : 2 * k * (3 * q) ≤ 2 * (q - q / 2 - 2) * (3 * q) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_hi)
          have hm2 : 2 * 29 * (d * (q / 2 + 2) - d - q - 2) ≤
              2 * 29 * (d * (q - k) - d - q - 2) := Nat.mul_le_mul_left _ hC_mono
          have hp2' : 29 * (29 - 1) * (q + 1) + 2 * (q - q / 2 - 2) * (3 * q) <
              2 * 29 * (d * (q / 2 + 2) - d - q - 2) := hp2
          omega

/-- **Tight-pair closure from an ideal half-ball floor at `r = q + 1`:**
Reusable bridge from any ideal floor `∀ j ≤ q - q / 2, (q + 1) * j ≤ |puncture(u, j)|` to
`q * (q + 1) < V.card`! -/
theorem subdiag1_order_of_ideal_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq1 : 1 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (floors : ∀ j ≤ q - q / 2, ∀ u ∈ V, (q + 1) * j ≤ (puncture D V u j).card) :
    q * (q + 1) < V.card := by
  by_contra! hV
  let m := q / 2
  have hinner : ∀ v ∈ V, (q + 1) * m + 1 ≤ (ball D V v m).card := by
    intro v hv; rw [ball_card_puncture hv]; have := floors m (by dsimp only [m]; omega) v hv; omega
  have houter : ∀ v ∈ V, (q + 1) * (q - m) + 1 ≤ (ball D V v (q - m)).card := by
    intro v hv; rw [ball_card_puncture hv]; have := floors (q - m) (by dsimp only [m]; omega) v hv; omega
  have hsmall : ∀ v ∈ V, (q + 1) * (q - 2 * m) + 1 ≤ (ball D V v (q - 2 * m)).card := by
    intro v hv
    by_cases hodd : q % 2 = 1
    · rw [show q - 2 * m = 1 by dsimp only [m]; omega, Nat.mul_one, ball_card_puncture hv,
          puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free hq1 hv, reg v hv]
    · rw [show q - 2 * m = 0 by dsimp only [m]; omega, Nat.mul_zero, Nat.zero_add,
          ball_card_puncture hv, puncture_zero, card_empty]
  apply LeanCH.BR.TightPair.tight_pair_host free (by dsimp only [m]; omega) ne hV hinner houter hsmall
  have hmul : q * (q + 1) = (q + 1) * m + (q + 1) * (q - m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by dsimp only [m]; omega), Nat.mul_comm]
  omega

/-- **Theorem 3 Symbolic Tail (`236 ≤ q` — Complete-Fan Dichotomy):**
Every nonempty `q`-free `(q + 1)`-out-regular digraph (`236 ≤ q`) with `|V| ≤ q * (q + 1)`
MUST contain a `C_{q+1}` complete fan `(N, T)`! -/
theorem subdiag1_forces_complete_fan_ge_236 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq236 : 236 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hV : V.card ≤ q * (q + 1)) :
    ∃ N T, IsCompleteFan D V q N T := by
  by_contra! noFan
  have hfloors := subdiag1_noFan_floor_ge_236 hq236 free reg noFan
  have hgt := subdiag1_order_of_ideal_floor (by omega) ne free reg hfloors
  omega

/-! ### 4. Girth-Preserving Contraction Deficit (`N → v_N`) -/

private theorem walk_split_last {D : CH.Digraph} {V : Finset ℕ} :
    ∀ {m a c : ℕ}, a ∈ V → Walk D V a c (m + 1) →
      ∃ b ∈ V, Walk D V a b m ∧ D b c = true
  | 0, a, c, ha, .step _ hac w' => by cases w'; exact ⟨a, ha, .refl a, hac⟩
  | m + 1, a, c, _, .step hb hab w' => by
    obtain ⟨d, hd, w1, hdc⟩ := walk_split_last hb w'
    exact ⟨d, hd, .step hb hab w1, hdc⟩

private theorem walk_end_mem {D : CH.Digraph} {V : Finset ℕ} :
    ∀ {n a b : ℕ}, Walk D V a b (n + 1) → b ∈ V
  | 0, _, _, .step hb _ w0 => by cases w0; exact hb
  | _ + 1, _, _, .step _ _ w0 => walk_end_mem w0

private theorem walk_avoid_or_visit {D' D : CH.Digraph} {V' V : Finset ℕ} {vN : ℕ}
    (hsub : ∀ x ∈ V', x ≠ vN → x ∈ V)
    (harc : ∀ x y, x ≠ vN → y ≠ vN → D' x y = true → D x y = true) :
    ∀ {m a b : ℕ}, a ∈ V' → a ≠ vN → b ≠ vN → Walk D' V' a b m →
      Walk D V a b m ∨
        ∃ m1 m2, m1 + m2 = m ∧ Walk D' V' a vN m1 ∧ Walk D' V' vN b m2
  | 0, _, _, _, _, _, .refl _ => Or.inl (.refl _)
  | m + 1, a, b, _, ha, hb, @Walk.step _ _ _ c _ _ hc hac w' => by
    by_cases hcv : c = vN
    · subst hcv
      exact Or.inr ⟨1, m, by omega, .step hc hac (.refl _), w'⟩
    · rcases walk_avoid_or_visit hsub harc hc hcv hb w' with hD | ⟨m1, m2, hm, w1, w2⟩
      · exact Or.inl (.step (hsub c hc hcv) (harc a c ha hcv hac) hD)
      · exact Or.inr ⟨m1 + 1, m2, by omega, .step hc hac w1, w2⟩

/-- **Girth-Preserving Contraction Deficit (`∀ q ≥ 1`):**
Contracting a `C_{q+1}` complete fan `(N, T)` to a single vertex `v_N` with out-neighborhood `T`
preserves `QFree D' V' q` on `|V| - q` vertices and applies `above_diagonal_all` (`CHdegAt q q`)
to prove `q * (q + 1) < V.card + ∑ x ∈ V \ N, ((outN D N x).card - 2)`! -/
theorem completeFan_contraction_in_deficit {D : CH.Digraph} {V N T : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (fan : IsCompleteFan D V q N T) :
    q * (q + 1) < V.card + ∑ x ∈ V \ N, ((outN D N x).card - 2) := by
  classical
  have ⟨hNV, hTV, hNT, hNcard, hTcard, _⟩ := fan
  let vN := V.sup id + 1
  have hvN_notV : vN ∉ V := fun h => by
    have := le_sup (f := id) h; dsimp only [vN, id] at this; omega
  let V' := insert vN (V \ N)
  have hvN_notDiff : vN ∉ V \ N := fun h => hvN_notV (mem_sdiff.mp h).1
  have hV'card : V'.card + q = V.card := by
    rw [card_insert_of_notMem hvN_notDiff]
    have := card_sdiff_add_card_eq_card hNV
    omega
  let D' : CH.Digraph := fun x y =>
    if x = vN then decide (y ∈ T)
    else if y = vN then decide (∃ z ∈ N, D x z = true)
    else D x y
  -- Step 1: Any walk from `vN` of length `1 ≤ m ≤ q` in `(D', V')` avoids `vN` at the end and lifts to `T`.
  have hfrom_vN : ∀ m, 1 ≤ m → m ≤ q → ∀ y, Walk D' V' vN y m →
      y ≠ vN ∧ ∃ t ∈ T, Walk D V t y (m - 1) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmq y w
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · cases w with
        | step _ hxy w' =>
          cases w'
          have hyT : y ∈ T := by simp only [D', ↓reduceIte, decide_eq_true_eq] at hxy; exact hxy
          exact ⟨fun h => hvN_notV (hTV (h ▸ hyT)), y, hyT, .refl y⟩
      · obtain ⟨u, huV', wu, huy⟩ := walk_split_last (mem_insert_self vN (V \ N)) w
        obtain ⟨hu_ne, t, htT, wt⟩ := ih hmpos (by omega) u wu
        by_cases hyv : y = vN
        · subst hyv
          simp only [D', hu_ne, ↓reduceIte, decide_eq_true_eq] at huy
          obtain ⟨z, hzN, huz⟩ := huy
          exact (completeFan_no_short_walk_T_to_N free fan htT hzN (by omega)
            (wt.snoc (hNV hzN) huz)).elim
        · simp only [D', hu_ne, hyv, ↓reduceIte] at huy
          have hyV : y ∈ V := by
            have hyV' := walk_end_mem w
            rcases mem_insert.mp hyV' with h | h
            · exact (hyv h).elim
            · exact (mem_sdiff.mp h).1
          exact ⟨hyv, t, htT, by rw [show m + 1 - 1 = (m - 1) + 1 by omega]; exact wt.snoc hyV huy⟩
  -- Step 2: `D'` is `q`-free on `V'`.
  have hfree' : QFree D' V' q := by
    intro a m hm1 hmq w
    by_cases hav : a = vN
    · subst hav; exact (hfrom_vN m hm1 hmq vN w).1 rfl
    · have haV' : a ∈ V' := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact walk_end_mem w
      rcases walk_avoid_or_visit
          (fun x hx hne => (mem_sdiff.mp ((mem_insert.mp hx).resolve_left hne)).1)
          (fun x y hx hy hxy => by simp only [D', hx, hy, ↓reduceIte] at hxy; exact hxy)
          haV' hav hav w with hD | ⟨m1, m2, hm, w1, w2⟩
      · exact free a m hm1 hmq hD
      · exact (hfrom_vN m hm1 hmq vN (by rw [← hm, Nat.add_comm]; exact w2.append w1)).1 rfl
  -- Step 3: Out-degree & deficiency bound at `r = q`.
  have hout_vN : (outN D' V' vN).card = q := by
    have heq : outN D' V' vN = T := by
      ext y
      simp only [mem_outN, D', ↓reduceIte, decide_eq_true_eq]
      constructor
      · exact And.right
      · intro hyT
        exact ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨hTV hyT, disjoint_right.mp hNT hyT⟩), hyT⟩
    rw [heq, hTcard]
  have hout_other : ∀ x ∈ V \ N,
      1 ≤ (outN D' V' x).card ∧ q - (outN D' V' x).card ≤ (outN D N x).card - 2 := by
    intro x hx
    have hxV : x ∈ V := (mem_sdiff.mp hx).1
    have hxv : x ≠ vN := fun h => hvN_notV (h ▸ hxV)
    have hsplit : outN D V x = outN D (V \ N) x ∪ outN D N x := by
      ext y; simp only [mem_outN, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hyV, hxy⟩; by_cases hyN : y ∈ N
        · exact Or.inr ⟨hyN, hxy⟩
        · exact Or.inl ⟨⟨hyV, hyN⟩, hxy⟩
      · rintro (⟨⟨hyV, _⟩, hxy⟩ | ⟨hyN, hxy⟩)
        · exact ⟨hyV, hxy⟩
        · exact ⟨hNV hyN, hxy⟩
    have hdisj : Disjoint (outN D (V \ N) x) (outN D N x) := by
      apply disjoint_left.mpr; intro y h1 h2
      exact (mem_sdiff.mp (mem_outN.mp h1).1).2 (mem_outN.mp h2).1
    have hcard_split : (outN D V x).card = (outN D (V \ N) x).card + (outN D N x).card := by
      rw [hsplit, card_union_of_disjoint hdisj]
    have hdiff_sub : outN D (V \ N) x ⊆ outN D' V' x := by
      intro y hy
      obtain ⟨hyD, hxy⟩ := mem_outN.mp hy
      have hyv : y ≠ vN := fun h => hvN_notDiff (h ▸ hyD)
      exact mem_outN.mpr ⟨mem_insert_of_mem hyD, by simp only [D', hxv, hyv, ↓reduceIte]; exact hxy⟩
    by_cases hhit : (outN D N x).Nonempty
    · obtain ⟨z, hz⟩ := hhit
      have hvN_in : vN ∈ outN D' V' x := by
        refine mem_outN.mpr ⟨mem_insert_self vN _, ?_⟩
        simp only [D', hxv, ↓reduceIte, decide_eq_true_eq]
        exact ⟨z, (mem_outN.mp hz).1, (mem_outN.mp hz).2⟩
      have hvN_not : vN ∉ outN D (V \ N) x := fun h => hvN_notDiff (mem_outN.mp h).1
      have hsub : insert vN (outN D (V \ N) x) ⊆ outN D' V' x := insert_subset hvN_in hdiff_sub
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hvN_not] at hc
      have := deg x hxV
      omega
    · have hN0 : (outN D N x).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hhit)
      have hc := card_le_card hdiff_sub
      have := deg x hxV
      omega
  have hpos : ∀ v ∈ V', 1 ≤ (outN D' V' v).card := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv'
    · omega
    · exact (hout_other v hv').1
  have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := q) le_rfl)
    hfree' hpos ⟨vN, mem_insert_self vN _⟩
  rw [sum_insert hvN_notDiff, hout_vN, Nat.sub_self, zero_add] at hdef
  have hsum_le : ∑ x ∈ V \ N, (q - (outN D' V' x).card) ≤
      ∑ x ∈ V \ N, ((outN D N x).card - 2) :=
    sum_le_sum fun x hx => (hout_other x hx).2
  have hqmul : q * (q + 1) = q * q + q := by ring
  omega

/-! ### 5. Theorem M1: Pure-`ℕ` Walk-Counting Complete-Fan Law & Bi-Regular Closure -/

/-- Pure-`ℕ` list-walk predicate inside `(D, V)`. -/
def IsListWalk (D : CH.Digraph) (V : Finset ℕ) : List ℕ → Prop
  | [] => False
  | [v] => v ∈ V
  | a :: b :: rest => a ∈ V ∧ D a b = true ∧ IsListWalk D V (b :: rest)

/-- All length-`m` walks in `(D, V)` starting at `u`. -/
noncomputable def walksFrom (D : CH.Digraph) (V : Finset ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, u => {[u]}
  | m + 1, u => by
    classical exact (outN D V u).biUnion (fun y => (walksFrom D V m y).image (u :: ·))

/-- All length-`m` walks in `(D, V)` ending at `v`. -/
noncomputable def walksTo (D : CH.Digraph) (V : Finset ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, v => {[v]}
  | m + 1, v => by
    classical exact (inN D V v).biUnion (fun x => (walksTo D V m x).image (· ++ [v]))

/-- All length-`m` walks in `(D, V)`. -/
noncomputable def allWalks (D : CH.Digraph) (V : Finset ℕ) (m : ℕ) : Finset (List ℕ) := by
  classical exact V.biUnion (walksFrom D V m)

private theorem isListWalk_head_mem {D : CH.Digraph} {V : Finset ℕ} :
    ∀ {a : ℕ} {rest : List ℕ}, IsListWalk D V (a :: rest) → a ∈ V
  | _, [], h => h
  | _, _ :: _, h => h.1

private theorem isListWalk_append_singleton {D : CH.Digraph} {V : Finset ℕ} {p : List ℕ} {v : ℕ}
    (hpne : p ≠ []) :
    IsListWalk D V (p ++ [v]) ↔
      v ∈ V ∧ ∃ x, p.getLast? = some x ∧ D x v = true ∧ IsListWalk D V p := by
  induction p with
  | nil => exact (hpne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsListWalk, List.getLast?_singleton,
        Option.some.injEq, exists_eq_left']
      tauto
    | cons b tail =>
      simp only [List.cons_append, IsListWalk] at ih ⊢
      have hlast : (a :: b :: tail).getLast? = (b :: tail).getLast? := rfl
      rw [hlast, ih (List.cons_ne_nil b tail)]
      constructor
      · rintro ⟨ha, hab, hv, x, hx, hxv, hrest⟩
        exact ⟨hv, x, hx, hxv, ha, hab, hrest⟩
      · rintro ⟨hv, x, hx, hxv, ha, hab, hrest⟩
        exact ⟨ha, hab, hv, x, hx, hxv, hrest⟩

private theorem isListWalk_append {D : CH.Digraph} {V : Finset ℕ} {p s : List ℕ} {x t : ℕ}
    (hp : IsListWalk D V p) (hs : IsListWalk D V s)
    (hpx : p.getLast? = some x) (hst : s.head? = some t) (hxt : D x t = true) :
    IsListWalk D V (p ++ s) := by
  induction p with
  | nil => exact hp.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hpx
      subst hpx
      cases s with
      | nil => simp at hst
      | cons b tail =>
        simp only [List.head?_cons, Option.some.injEq] at hst
        subst hst
        exact ⟨hp, hxt, hs⟩
    | cons b tail =>
      obtain ⟨ha, hab, hrest⟩ := hp
      exact ⟨ha, hab, ih hrest hpx⟩

private theorem isListWalk_subwalk {D : CH.Digraph} {V : Finset ℕ} :
    ∀ {w : List ℕ}, IsListWalk D V w →
      ∀ {i j : ℕ} (hi : i ≤ j) (hj : j < w.length),
        Walk D V (w[i]'(Nat.lt_of_le_of_lt hi hj)) (w[j]'hj) (j - i)
  | [], h, _, _, _, _ => h.elim
  | [v], _, i, j, hi, hj => by
    have hi0 : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0; exact .refl v
  | a :: b :: rest, ⟨_, hab, hrest⟩, i, j, hi, hj => by
    cases i with
    | zero =>
      cases j with
      | zero => exact .refl a
      | succ j' =>
        have hj' : j' < (b :: rest).length := by simp at hj ⊢; omega
        have hbV : b ∈ V := isListWalk_head_mem hrest
        have hw := isListWalk_subwalk hrest (i := 0) (j := j') (Nat.zero_le j') hj'
        rw [Nat.sub_zero] at hw ⊢
        exact .step hbV hab hw
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < (b :: rest).length := by simp at hj ⊢; omega
        simpa [Nat.succ_sub_succ] using isListWalk_subwalk hrest (i := i') (j := j') (by omega) hj'

private theorem mem_walksFrom_iff {D : CH.Digraph} {V : Finset ℕ} :
    ∀ {m u : ℕ} {w : List ℕ}, u ∈ V →
      (w ∈ walksFrom D V m u ↔ w.length = m + 1 ∧ w.head? = some u ∧ IsListWalk D V w)
  | 0, u, w, hu => by
    simp only [walksFrom, mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, rfl, hu⟩
    · rintro ⟨hlen, hhead, _⟩
      cases w with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hhead; subst hhead; rfl
        | cons _ _ => simp at hlen
  | m + 1, u, w, hu => by
    classical
    simp only [walksFrom, mem_biUnion, mem_image, mem_outN]
    constructor
    · rintro ⟨y, ⟨hyV, huy⟩, w', hw', rfl⟩
      obtain ⟨hlen, hhead, hwalk⟩ := (mem_walksFrom_iff hyV).mp hw'
      refine ⟨by simp [hlen], rfl, ?_⟩
      cases w' with
      | nil => simp at hlen
      | cons b rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact ⟨hu, huy, hwalk⟩
    · rintro ⟨hlen, hhead, hwalk⟩
      cases w with
      | nil => simp at hlen
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases rest with
        | nil => simp at hlen
        | cons b tail =>
          obtain ⟨_, hab, hrest⟩ := hwalk
          have hbV : b ∈ V := isListWalk_head_mem hrest
          exact ⟨b, ⟨hbV, hab⟩, b :: tail,
            (mem_walksFrom_iff hbV).mpr ⟨by simp at hlen ⊢; omega, rfl, hrest⟩, rfl⟩

private theorem mem_walksTo_iff {D : CH.Digraph} {V : Finset ℕ} :
    ∀ {m v : ℕ} {w : List ℕ}, v ∈ V →
      (w ∈ walksTo D V m v ↔ w.length = m + 1 ∧ w.getLast? = some v ∧ IsListWalk D V w)
  | 0, v, w, hv => by
    simp only [walksTo, mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, rfl, hv⟩
    · rintro ⟨hlen, hlast, _⟩
      cases w with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlast; subst hlast; rfl
        | cons _ _ => simp at hlen
  | m + 1, v, w, hv => by
    classical
    simp only [walksTo, mem_biUnion, mem_image, mem_inN]
    constructor
    · rintro ⟨x, ⟨hxV, hxv⟩, w', hw', rfl⟩
      obtain ⟨hlen, hlast, hwalk⟩ := (mem_walksTo_iff hxV).mp hw'
      have hw'ne : w' ≠ [] := fun h => by simp [h] at hlen
      refine ⟨by simp [hlen], by simp, ?_⟩
      exact (isListWalk_append_singleton hw'ne).mpr ⟨hv, x, hlast, hxv, hwalk⟩
    · rintro ⟨hlen, hlast, hwalk⟩
      have hne : w ≠ [] := fun h => by simp [h] at hlen
      let p := w.dropLast
      let b := w.getLast hne
      have hwb : p ++ [b] = w := List.dropLast_append_getLast hne
      rw [← hwb] at hlen hlast hwalk ⊢
      simp at hlast
      subst hlast
      have hpne : p ≠ [] := fun h => by simp [h] at hlen
      obtain ⟨_, x, hpx, hxv, hwp⟩ := (isListWalk_append_singleton hpne).mp hwalk
      have hxV : x ∈ V := by
        have hmem_last : ∀ {l : List ℕ} {z : ℕ}, IsListWalk D V l → l.getLast? = some z → z ∈ V := by
          intro l z hl hz
          induction l with
          | nil => exact hl.elim
          | cons a r ihr =>
            cases r with
            | nil => simp at hz; subst hz; exact hl
            | cons c t => exact ihr hl.2.2 hz
        exact hmem_last hwp hpx
      exact ⟨x, ⟨hxV, hxv⟩, p, (mem_walksTo_iff hxV).mpr ⟨by simp at hlen ⊢; omega, hpx, hwp⟩, rfl⟩

private theorem card_walksFrom {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (outReg : ∀ v ∈ V, (outN D V v).card = r) :
    ∀ m u, u ∈ V → (walksFrom D V m u).card = r ^ m
  | 0, u, _ => by simp [walksFrom]
  | m + 1, u, hu => by
    classical
    simp only [walksFrom]
    rw [card_biUnion]
    · have hsum : ∑ y ∈ outN D V u, ((walksFrom D V m y).image (u :: ·)).card =
          ∑ _y ∈ outN D V u, r ^ m := by
        refine sum_congr rfl fun y hy => ?_
        rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
            card_walksFrom outReg m y (mem_outN.mp hy).1]
      rw [hsum, sum_const, smul_eq_mul, outReg u hu, Nat.pow_succ']
    · intro y1 hy1 y2 hy2 hne
      apply disjoint_left.mpr
      intro w hw1 hw2
      obtain ⟨w1, hw1', rfl⟩ := mem_image.mp hw1
      obtain ⟨w2, hw2', heq⟩ := mem_image.mp hw2
      have hweq : w1 = w2 := (List.cons.inj heq).2.symm
      subst hweq
      have h1 := ((mem_walksFrom_iff (mem_outN.mp hy1).1).mp hw1').2.1
      have h2 := ((mem_walksFrom_iff (mem_outN.mp hy2).1).mp hw2').2.1
      rw [h1] at h2
      exact hne (Option.some.inj h2)

private theorem card_walksTo {D : CH.Digraph} {V : Finset ℕ} {r : ℕ}
    (inReg : ∀ v ∈ V, (inN D V v).card = r) :
    ∀ m v, v ∈ V → (walksTo D V m v).card = r ^ m
  | 0, v, _ => by simp [walksTo]
  | m + 1, v, hv => by
    classical
    simp only [walksTo]
    rw [card_biUnion]
    · have hsum : ∑ x ∈ inN D V v, ((walksTo D V m x).image (· ++ [v])).card =
          ∑ _x ∈ inN D V v, r ^ m := by
        refine sum_congr rfl fun x hx => ?_
        rw [card_image_of_injective _ (fun _ _ h => List.append_cancel_right h),
            card_walksTo inReg m x (mem_inN.mp hx).1]
      rw [hsum, sum_const, smul_eq_mul, inReg v hv, Nat.pow_succ']
    · intro x1 hx1 x2 hx2 hne
      apply disjoint_left.mpr
      intro w hw1 hw2
      obtain ⟨w1, hw1', rfl⟩ := mem_image.mp hw1
      obtain ⟨w2, hw2', heq⟩ := mem_image.mp hw2
      have hweq : w1 = w2 := (List.append_cancel_right heq).symm
      subst hweq
      have h1 := ((mem_walksTo_iff (mem_inN.mp hx1).1).mp hw1').2.1
      have h2 := ((mem_walksTo_iff (mem_inN.mp hx2).1).mp hw2').2.1
      rw [h1] at h2
      exact hne (Option.some.inj h2)

private theorem card_allWalks {D : CH.Digraph} {V : Finset ℕ} {r m : ℕ}
    (outReg : ∀ v ∈ V, (outN D V v).card = r) :
    (allWalks D V m).card = V.card * r ^ m := by
  classical
  unfold allWalks
  rw [card_biUnion]
  · rw [sum_congr rfl (fun u hu => card_walksFrom outReg m u hu), sum_const, smul_eq_mul]
  · intro u1 hu1 u2 hu2 hne
    apply disjoint_left.mpr
    intro w hw1 hw2
    have h1 := ((mem_walksFrom_iff hu1).mp hw1).2.1
    have h2 := ((mem_walksFrom_iff hu2).mp hw2).2.1
    rw [h1] at h2
    exact hne (Option.some.inj h2)

private theorem mem_allWalks_iff {D : CH.Digraph} {V : Finset ℕ} {m : ℕ} {w : List ℕ} :
    w ∈ allWalks D V m ↔ w.length = m + 1 ∧ IsListWalk D V w := by
  classical
  simp only [allWalks, mem_biUnion]
  constructor
  · rintro ⟨u, hu, hw⟩
    obtain ⟨hlen, _, hwalk⟩ := (mem_walksFrom_iff hu).mp hw
    exact ⟨hlen, hwalk⟩
  · rintro ⟨hlen, hwalk⟩
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      have haV : a ∈ V := isListWalk_head_mem hwalk
      exact ⟨a, haV, (mem_walksFrom_iff haV).mpr ⟨hlen, rfl, hwalk⟩⟩

/-- **Theorem M1 (Pure-`ℕ` Walk-Counting Complete-Fan Law, ALL `1 ≤ q`):**
In ANY `q`-free `(q + 1)`-bi-regular digraph containing a `C_{q+1}` complete fan `(N, T)`,
the `q + 1` length-`q` walk events `W_0 = {v_q ∈ N}` and `W_i = {v_{q-i} ∈ N ∧ v_{q-i+1} ∈ T}`
(`1 ≤ i ≤ q`) are pairwise disjoint inside `allWalks D V q`, forcing
`(q * (q + 1) + 1) * (q + 1)^q ≤ V.card * (q + 1)^q`, hence **`q * (q + 1) + 1 ≤ V.card`**! -/
theorem subdiag1_biregular_complete_fan_order {D : CH.Digraph} {V N T : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q)
    (outReg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (inReg : ∀ v ∈ V, (inN D V v).card = q + 1)
    (fan : IsCompleteFan D V q N T) :
    q * (q + 1) + 1 ≤ V.card := by
  classical
  have ⟨hNV, hTV, _, hNcard, hTcard, hfan⟩ := fan
  -- Define the `q + 1` disjoint walk families `W 0`, `W 1`, ..., `W q`.
  let W : ℕ → Finset (List ℕ) := fun i =>
    if i = 0 then N.biUnion (walksTo D V q)
    else N.biUnion (fun x => T.biUnion (fun t =>
      (walksTo D V (q - i) x).biUnion (fun p =>
        (walksFrom D V (i - 1) t).image (fun s => p ++ s))))
  -- 1. Every `W i` (`0 ≤ i ≤ q`) sits inside `allWalks D V q`.
  have hW_sub : ∀ i ∈ Icc 0 q, W i ⊆ allWalks D V q := by
    intro i hi w hw
    obtain ⟨_, hiq⟩ := mem_Icc.mp hi
    dsimp only [W] at hw
    split_ifs at hw with hi0
    · obtain ⟨x, hxN, hwx⟩ := mem_biUnion.mp hw
      obtain ⟨hlen, _, hwalk⟩ := (mem_walksTo_iff (hNV hxN)).mp hwx
      exact mem_allWalks_iff.mpr ⟨hlen, hwalk⟩
    · obtain ⟨x, hxN, hw1⟩ := mem_biUnion.mp hw
      obtain ⟨t, htT, hw2⟩ := mem_biUnion.mp hw1
      obtain ⟨p, hp, hw3⟩ := mem_biUnion.mp hw2
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hw3
      obtain ⟨hplen, hplast, hpwalk⟩ := (mem_walksTo_iff (hNV hxN)).mp hp
      obtain ⟨hslen, hshead, hswalk⟩ := (mem_walksFrom_iff (hTV htT)).mp hs
      have hxt : D x t = true := (mem_outN.mp ((hfan x hxN).2 htT)).2
      exact mem_allWalks_iff.mpr ⟨by simp [hplen, hslen]; omega,
        isListWalk_append hpwalk hswalk hplast hshead hxt⟩
  -- 2. Structural positions of `N` and `T` in `W 0` and `W i` (`1 ≤ i ≤ q`).
  have hW0_pos : ∀ w ∈ W 0, ∃ h : q < w.length, w[q]'h ∈ N ∧ IsListWalk D V w := by
    intro w hw
    dsimp only [W] at hw; simp only [↓reduceIte] at hw
    obtain ⟨x, hxN, hwx⟩ := mem_biUnion.mp hw
    obtain ⟨hlen, hlast, hwalk⟩ := (mem_walksTo_iff (hNV hxN)).mp hwx
    refine ⟨by omega, ?_, hwalk⟩
    have hget : w.getLast? = some (w[q]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : w.length - 1 < w.length)]
      congr 1; simp [hlen]
    rw [hlast] at hget
    exact (Option.some.inj hget) ▸ hxN
  have hWi_pos : ∀ i, 1 ≤ i → i ≤ q → ∀ w ∈ W i,
      ∃ (h1 : q - i < w.length) (h2 : q - i + 1 < w.length),
        w[q - i]'h1 ∈ N ∧ w[q - i + 1]'h2 ∈ T ∧ IsListWalk D V w := by
    intro i hi1 hiq w hw
    dsimp only [W] at hw; simp only [show i ≠ 0 by omega, ↓reduceIte] at hw
    obtain ⟨x, hxN, hw1⟩ := mem_biUnion.mp hw
    obtain ⟨t, htT, hw2⟩ := mem_biUnion.mp hw1
    obtain ⟨p, hp, hw3⟩ := mem_biUnion.mp hw2
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hw3
    obtain ⟨hplen, hplast, hpwalk⟩ := (mem_walksTo_iff (hNV hxN)).mp hp
    obtain ⟨hslen, hshead, hswalk⟩ := (mem_walksFrom_iff (hTV htT)).mp hs
    have hxt : D x t = true := (mem_outN.mp ((hfan x hxN).2 htT)).2
    have hlen : (p ++ s).length = q + 1 := by simp [hplen, hslen]; omega
    refine ⟨by omega, by omega, ?_, ?_, isListWalk_append hpwalk hswalk hplast hshead hxt⟩
    · have hp_elem : (p ++ s)[q - i]'(by omega) = p[q - i]'(by omega) :=
        List.getElem_append_left (by omega)
      rw [hp_elem]
      have hget : p.getLast? = some (p[q - i]'(by omega)) := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega : p.length - 1 < p.length)]
        congr 1; simp [hplen]
      rw [hplast] at hget
      exact (Option.some.inj hget) ▸ hxN
    · have hs_elem : (p ++ s)[q - i + 1]'(by omega) = s[0]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rw [hs_elem]
      have hget : s.head? = some (s[0]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < s.length)]
      rw [hshead] at hget
      exact (Option.some.inj hget) ▸ htT
  -- 3. Pairwise disjointness of `W i` (`0 ≤ i ≤ q`).
  have hW_disj : Set.PairwiseDisjoint (Icc 0 q : Set ℕ) W := by
    have hlt : ∀ i j, i ∈ Icc 0 q → j ∈ Icc 0 q → i < j → Disjoint (W i) (W j) := by
      intro i j hi hj hij
      obtain ⟨_, hiq⟩ := mem_Icc.mp hi
      obtain ⟨_, hjq⟩ := mem_Icc.mp hj
      apply disjoint_left.mpr
      intro w hwi hwj
      obtain ⟨_, h2j, _, hwjT, hwWalk⟩ := hWi_pos j (by omega) hjq w hwj
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · obtain ⟨h0, hw0N, _⟩ := hW0_pos w hwi
        have hsub := isListWalk_subwalk hwWalk (i := q - j + 1) (j := q) (by omega) h0
        exact completeFan_no_short_walk_T_to_N free fan hwjT hw0N (by omega) hsub
      · obtain ⟨h1i, _, hwiN, _, _⟩ := hWi_pos i hipos hiq w hwi
        have hsub := isListWalk_subwalk hwWalk (i := q - j + 1) (j := q - i) (by omega) h1i
        exact completeFan_no_short_walk_T_to_N free fan hwjT hwiN (by omega) hsub
    intro i hi j hj hne
    rcases Nat.lt_or_gt_of_ne hne with hij | hij
    · exact hlt i j hi hj hij
    · exact (hlt j i hj hi hij).symm
  -- 4. Exact cardinalities: `|W 0| = (q + 1) * (q + 1)^q`, `|W i| = q * (q + 1)^q` (`1 ≤ i ≤ q`).
  have hW0_card : (W 0).card = (q + 1) * (q + 1) ^ q := by
    dsimp only [W]; simp only [↓reduceIte]
    rw [card_biUnion]
    · rw [sum_congr rfl (fun x hx => card_walksTo inReg q x (hNV hx)), sum_const, smul_eq_mul, hNcard]
    · intro x1 hx1 x2 hx2 hne
      apply disjoint_left.mpr; intro w hw1 hw2
      have h1 := ((mem_walksTo_iff (hNV hx1)).mp hw1).2.1
      have h2 := ((mem_walksTo_iff (hNV hx2)).mp hw2).2.1
      rw [h1] at h2; exact hne (Option.some.inj h2)
  have hWi_card : ∀ i, 1 ≤ i → i ≤ q → (W i).card = q * (q + 1) ^ q := by
    intro i hi1 hiq
    dsimp only [W]; simp only [show i ≠ 0 by omega, ↓reduceIte]
    have hdisj_x : Set.PairwiseDisjoint (N : Set ℕ) (fun x =>
        T.biUnion (fun t => (walksTo D V (q - i) x).biUnion (fun p =>
          (walksFrom D V (i - 1) t).image (fun s => p ++ s)))) := by
      intro x1 hx1 x2 hx2 hne
      apply disjoint_left.mpr; intro w hw1 hw2
      obtain ⟨t1, ht1, hw1'⟩ := mem_biUnion.mp hw1
      obtain ⟨p1, hp1, hw1''⟩ := mem_biUnion.mp hw1'
      obtain ⟨s1, _, rfl⟩ := mem_image.mp hw1''
      obtain ⟨t2, ht2, hw2'⟩ := mem_biUnion.mp hw2
      obtain ⟨p2, hp2, hw2''⟩ := mem_biUnion.mp hw2'
      obtain ⟨s2, _, heq⟩ := mem_image.mp hw2''
      have hlen1 := ((mem_walksTo_iff (hNV hx1)).mp hp1).1
      have hlen2 := ((mem_walksTo_iff (hNV hx2)).mp hp2).1
      have hpeq : p1 = p2 := (List.append_inj heq.symm (by omega)).1
      subst hpeq
      have h1 := ((mem_walksTo_iff (hNV hx1)).mp hp1).2.1
      have h2 := ((mem_walksTo_iff (hNV hx2)).mp hp2).2.1
      rw [h1] at h2; exact hne (Option.some.inj h2)
    rw [card_biUnion hdisj_x]
    have hinner_x : ∀ x ∈ N,
        (T.biUnion (fun t => (walksTo D V (q - i) x).biUnion (fun p =>
          (walksFrom D V (i - 1) t).image (fun s => p ++ s)))).card =
        q * (q + 1) ^ (q - 1) := by
      intro x hx
      have hdisj_t : Set.PairwiseDisjoint (T : Set ℕ) (fun t =>
          (walksTo D V (q - i) x).biUnion (fun p =>
            (walksFrom D V (i - 1) t).image (fun s => p ++ s))) := by
        intro t1 ht1 t2 ht2 hne
        apply disjoint_left.mpr; intro w hw1 hw2
        obtain ⟨p1, hp1, hw1'⟩ := mem_biUnion.mp hw1
        obtain ⟨s1, hs1, rfl⟩ := mem_image.mp hw1'
        obtain ⟨p2, hp2, hw2'⟩ := mem_biUnion.mp hw2
        obtain ⟨s2, hs2, heq⟩ := mem_image.mp hw2'
        have hlen1 := ((mem_walksTo_iff (hNV hx)).mp hp1).1
        have hlen2 := ((mem_walksTo_iff (hNV hx)).mp hp2).1
        have hseq : s1 = s2 := (List.append_inj heq.symm (by omega)).2
        subst hseq
        have h1 := ((mem_walksFrom_iff (hTV ht1)).mp hs1).2.1
        have h2 := ((mem_walksFrom_iff (hTV ht2)).mp hs2).2.1
        rw [h1] at h2; exact hne (Option.some.inj h2)
      rw [card_biUnion hdisj_t]
      have hinner_t : ∀ t ∈ T,
          ((walksTo D V (q - i) x).biUnion (fun p =>
            (walksFrom D V (i - 1) t).image (fun s => p ++ s))).card =
          (q + 1) ^ (q - 1) := by
        intro t ht
        have hdisj_p : Set.PairwiseDisjoint (walksTo D V (q - i) x : Set (List ℕ)) (fun p =>
            (walksFrom D V (i - 1) t).image (fun s => p ++ s)) := by
          intro p1 hp1 p2 hp2 hne
          apply disjoint_left.mpr; intro w hw1 hw2
          obtain ⟨s1, _, rfl⟩ := mem_image.mp hw1
          obtain ⟨s2, _, heq⟩ := mem_image.mp hw2
          have hlen1 := ((mem_walksTo_iff (hNV hx)).mp hp1).1
          have hlen2 := ((mem_walksTo_iff (hNV hx)).mp hp2).1
          exact hne (List.append_inj heq.symm (by omega)).1
        rw [card_biUnion hdisj_p]
        have hsum_p : ∑ p ∈ walksTo D V (q - i) x,
            ((walksFrom D V (i - 1) t).image (fun s => p ++ s)).card =
            ∑ _p ∈ walksTo D V (q - i) x, (q + 1) ^ (i - 1) := by
          refine sum_congr rfl fun p _ => ?_
          rw [card_image_of_injective _ (fun _ _ h => List.append_cancel_left h),
              card_walksFrom outReg (i - 1) t (hTV ht)]
        rw [hsum_p, sum_const, smul_eq_mul, card_walksTo inReg (q - i) x (hNV hx),
            ← Nat.pow_add, show q - i + (i - 1) = q - 1 by omega]
      rw [sum_congr rfl hinner_t, sum_const, smul_eq_mul, hTcard]
    rw [sum_congr rfl hinner_x, sum_const, smul_eq_mul, hNcard]
    calc (q + 1) * (q * (q + 1) ^ (q - 1))
        = q * ((q + 1) ^ (q - 1) * (q + 1)) := by ring
      _ = q * (q + 1) ^ ((q - 1) + 1) := by rw [Nat.pow_succ]
      _ = q * (q + 1) ^ q := by rw [show q - 1 + 1 = q by omega]
  -- 5. Sum over `Icc 0 q` and cancel `(q + 1)^q > 0`!
  have hU_sub : (Icc 0 q).biUnion W ⊆ allWalks D V q := by
    intro w hw; obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hw; exact hW_sub i hi hwi
  have hle := card_le_card hU_sub
  rw [card_biUnion hW_disj, card_allWalks outReg] at hle
  have hsplit : ∑ i ∈ Icc 0 q, (W i).card = (W 0).card + ∑ i ∈ Icc 1 q, (W i).card := by
    have hIcc : Icc 0 q = insert 0 (Icc 1 q) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
  have hsum_pos : ∑ i ∈ Icc 1 q, (W i).card = q * (q * (q + 1) ^ q) := by
    rw [sum_congr rfl (fun i hi => hWi_card i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2),
        sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, smul_eq_mul]
  rw [hsplit, hW0_card, hsum_pos] at hle
  have hfactor : (q + 1) * (q + 1) ^ q + q * (q * (q + 1) ^ q) = (q * (q + 1) + 1) * (q + 1) ^ q := by
    ring
  rw [hfactor] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (by omega : 0 < q + 1))

/-- **Unconditional All-`q` Bi-Regular Subdiagonal CH (`r = q + 1`, `236 ≤ q`):**
Every nonempty `q`-free `(q + 1)`-bi-regular digraph (`236 ≤ q`) has strictly more than
`q * (q + 1)` vertices! -/
theorem biregular_subdiag1_ch_ge_236 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq236 : 236 ≤ q) (ne : V.Nonempty) (free : QFree D V q)
    (outReg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (inReg : ∀ v ∈ V, (inN D V v).card = q + 1) :
    q * (q + 1) < V.card := by
  by_contra! hV
  obtain ⟨N, T, fan⟩ := subdiag1_forces_complete_fan_ge_236 hq236 ne free outReg hV
  have hge := subdiag1_biregular_complete_fan_order (by omega) free outReg inReg fan
  omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.subdiag1_forces_complete_fan_ge_236' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag1_forces_complete_fan_ge_236
/-- info: 'LeanCH.Subdiagonal.completeFan_contraction_in_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.completeFan_contraction_in_deficit
/-- info: 'LeanCH.Subdiagonal.subdiag1_biregular_complete_fan_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag1_biregular_complete_fan_order
/-- info: 'LeanCH.Subdiagonal.biregular_subdiag1_ch_ge_236' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.biregular_subdiag1_ch_ge_236
