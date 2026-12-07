import checkpoints.subdiagonal.CompleteFanDichotomy

/-!
# General Cycle-Segment Peeling (`PeelSharp`) & Sharp Retained-Budget Engine
(`checkpoints/subdiagonal/PeelSharp.lean`)

Implements **Weapon 1** (General Cycle-Segment Peeling for all `q + 2 ≤ |N| ≤ 2 * q`)
plus the **`e0`-save** (`loss = 0 ∧ |N| = q + 1` has peel cost `0` when `(N, T)` is not a
complete `C_{q+1}`-fan):

1. **`peelSharp q n h`:** Pure computable `ℕ` upper bound on the minimum cross-arc peel cost
   of `h` vertices from a `q`-free set `N` of size `n`.
2. **`peel_q_plus_2_le_one_sharp`:** Every `q`-free set `N` of size `q + 2` (`2 ≤ q`, `2 ≤ h ≤ q + 2`)
   admits `S ⊆ N`, `|S| = h`, sending `≤ 1` total cross-arc into `N \ S`.
3. **`exists_v1_path_of_no_sink`:** If `N` is `q`-free with `q + 1 ≤ |N| ≤ 2 * q` and no sink,
   then `CH(q, 2)` gives `|H| ≤ 2k - 1` (`k = |N| - q`), so pigeonhole on any simple directed
   cycle in `D[N]` (length `≥ q + 1`) produces a `V₁`-path `P ⊆ N` of length `p = min h L`
   (`L = max 1 (q / (2 * k - 1))`) sending at most `1` total cross-arc into `N \ P`!
4. **`peelSharp_segment`:** For all `2 ≤ q`, `QFree D N q`, `|N| ≤ q * q`, `h ≤ |N|`, there exists
   `S ⊆ N` of size `h` with pointwise `(outN D (N \ S) z).card ≤ (N.card - 1) / q` and total
   `∑ z ∈ S, (outN D (N \ S) z).card ≤ peelSharp q N.card h`.
5. **`closed_shell_retained_budget_sharp`:** Plugs `peelSharp` + the `e0`-save (`loss = 0, |N| = q + 1`)
   into the closed-shell retained-budget theorem under local `¬ IsCompleteFan D V q N T`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Computable `peelSharp` Bound -/

/-- Recursive sharp peeling cost upper bound for peeling `h` vertices from a `q`-free set of size `n`. -/
def peelSharp (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | n, h + 1 =>
    if n ≤ q then 0
    else if 2 * q < n then peelCap q n - peelCap q (n - (h + 1))
    else
      let k := n - q
      if k = 1 then 1
      else if k = 2 ∧ 2 ≤ h + 1 then 1
      else
        let L := max 1 (q / (2 * k - 1))
        let p := min (h + 1) L
        min (max (peelSharp q (n - 1) h) (1 + peelSharp q (n - p) (h + 1 - p)))
            (peelCap q n - peelCap q (n - (h + 1)))
termination_by _ h => h
decreasing_by
  · omega
  · have : 1 ≤ min (h + 1) (max 1 (q / (2 * (n - q) - 1))) := by omega
    omega

/-- Sharp retained-budget bill `billSharp q r loss nCard d` using `peelSharp` + `e0`-save. -/
def billSharp (q r loss nCard d : ℕ) : ℕ :=
  let h := max 1 (nCard + d - r)
  let peel := if loss = 0 ∧ nCard = q + 1 then 0 else peelSharp q nCard h
  h + h * (d - (loss + 1)) + peel

theorem peelSharp_le_peelCap (q : ℕ) : ∀ n h, peelSharp q n h ≤ peelCap q n - peelCap q (n - h)
  | n, 0 => by simp [peelSharp]
  | n, h + 1 => by
    conv_lhs => unfold peelSharp
    by_cases h1 : n ≤ q
    · rw [ite_eq_left h1]; exact Nat.zero_le _
    · rw [ite_eq_right h1]
      by_cases h2 : 2 * q < n
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]; dsimp only
        have hq1 : 1 ≤ q := by omega
        have hq0 : peelCap q q = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := q) (by omega); omega
        have hpeel1 : peelCap q (q + 1) = 1 := by
          unfold peelCap; rw [hq0, Nat.div_self hq1]
        by_cases hk1 : n - q = 1
        · rw [ite_eq_left hk1]
          have hn : n = q + 1 := by omega
          have hsub0 : peelCap q (n - (h + 1)) = 0 := by
            have := peelCap_le_of_le_two_q (q := q) (M := n - (h + 1)) (by omega); omega
          rw [hsub0, Nat.sub_zero, hn, hpeel1]
        · rw [ite_eq_right hk1]
          by_cases hk2 : n - q = 2 ∧ 2 ≤ h + 1
          · rw [ite_eq_left hk2]
            have hn : n = q + 2 := by omega
            have hpeel2 : peelCap q (q + 2) = 2 := by
              unfold peelCap; rw [hpeel1, show q + 1 = 1 + 1 * q by omega,
                Nat.add_mul_div_right 1 1 (by omega : 0 < q), Nat.div_eq_of_lt (by omega)]
            have hsub0 : peelCap q (n - (h + 1)) = 0 := by
              have := peelCap_le_of_le_two_q (q := q) (M := n - (h + 1)) (by omega); omega
            rw [hsub0, Nat.sub_zero, hn, hpeel2]; omega
          · rw [ite_eq_right hk2]
            exact Nat.min_le_right _ _

/-! ### 2. Universal Sharp `|N| = q + 2` Peeling & General `V₁`-Path Lemma -/

/-- Every `q`-free subset `N` of size `q + 2` (`2 ≤ q`, `2 ≤ h ≤ q + 2`) admits `S ⊆ N`
of size `h` with pointwise `≤ 1` and total `≤ 1` cross-arcs into `N \ S`. -/
theorem peel_q_plus_2_le_one_sharp {D : CH.Digraph} {N : Finset ℕ} {q h : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D N q) (hN : N.card = q + 2)
    (hh2 : 2 ≤ h) (hhle : h ≤ q + 2) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ z ∈ S, (outN D (N \ S) z).card ≤ 1) ∧
      (∑ z ∈ S, (outN D (N \ S) z).card) ≤ 1 := by
  classical
  have hs1_ex : ∃ s₁ ∈ N, (outN D N s₁).card ≤ 1 := by
    by_contra! hall
    have hch2 := above_diagonal_all (q := q) (r := 2) hq2 D N (card_pos.mp (by omega)) hall free
    omega
  obtain ⟨s₁, hs₁N, hs₁_le1⟩ := hs1_ex
  let N₁ := N.erase s₁
  have hN₁_card : N₁.card = q + 1 := by rw [card_erase_of_mem hs₁N, hN]; omega
  have hs2_ex : ∃ s₂ ∈ N₁,
      (outN D (N \ {s₁, s₂}) s₁).card + (outN D (N \ {s₁, s₂}) s₂).card ≤ 1 := by
    by_cases hsink : ∃ s₂ ∈ N₁, (outN D N₁ s₂).card = 0
    · obtain ⟨s₂, hs₂N₁, hs₂0⟩ := hsink
      refine ⟨s₂, hs₂N₁, ?_⟩
      have hsub1 : outN D (N \ {s₁, s₂}) s₁ ⊆ outN D N s₁ := fun y hy =>
        mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
        obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp (mem_outN.mp hy).1
        exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
      have hc1 := (card_le_card hsub1).trans hs₁_le1
      have hc2 := (card_le_card hsub2).trans hs₂0.le
      omega
    · push Not at hsink
      have hmin1 : ∀ x ∈ N₁, 1 ≤ (outN D N₁ x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
      have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q)
        (free.mono_set (erase_subset s₁ N)) hN₁_card hmin1
      by_cases hs1_zero : (outN D N s₁).card = 0
      · obtain ⟨s₂, hs₂N₁⟩ := card_pos.mp (by omega : 0 < N₁.card)
        refine ⟨s₂, hs₂N₁, ?_⟩
        have hsub1 : outN D (N \ {s₁, s₂}) s₁ ⊆ outN D N s₁ := fun y hy =>
          mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
        have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
          obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp (mem_outN.mp hy).1
          exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
        have hc1 := (card_le_card hsub1).trans hs1_zero.le
        have hc2 := (card_le_card hsub2).trans (hdeg1 s₂ hs₂N₁).le
        omega
      · obtain ⟨s₂, hs₂_eq⟩ := card_eq_one.mp (by omega : (outN D N s₁).card = 1)
        have hs₂_out : s₂ ∈ outN D N s₁ := by rw [hs₂_eq]; exact mem_singleton_self s₂
        have hs₂_ne : s₂ ≠ s₁ := fun he =>
          loopfree free (by omega : 1 ≤ q) hs₁N (he ▸ (mem_outN.mp hs₂_out).2)
        have hs₂N₁ : s₂ ∈ N₁ := mem_erase.mpr ⟨hs₂_ne, (mem_outN.mp hs₂_out).1⟩
        refine ⟨s₂, hs₂N₁, ?_⟩
        have h1_emp : outN D (N \ {s₁, s₂}) s₁ = ∅ := by
          ext y
          simp only [mem_outN, notMem_empty, iff_false, not_and]
          intro hy hs1y
          obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp hy
          have hy_in : y ∈ outN D N s₁ := mem_outN.mpr ⟨hyN, hs1y⟩
          rw [hs₂_eq, mem_singleton] at hy_in
          exact hynot (by simp [hy_in])
        have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
          obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp (mem_outN.mp hy).1
          exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
        have hc2 := (card_le_card hsub2).trans (hdeg1 s₂ hs₂N₁).le
        rw [h1_emp, card_empty]; omega
  obtain ⟨s₂, hs₂N₁, h12_sum⟩ := hs2_ex
  have hs₂_ne : s₂ ≠ s₁ := (mem_erase.mp hs₂N₁).1
  have hs₂N : s₂ ∈ N := mem_of_mem_erase hs₂N₁
  let N₂ := N \ {s₁, s₂}
  have hpair_sub : ({s₁, s₂} : Finset ℕ) ⊆ N := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx'
    · exact hs₁N
    · rw [mem_singleton.mp hx']; exact hs₂N
  have hN₂_card : N₂.card = q := by
    have := card_sdiff_add_card_eq_card hpair_sub
    rw [card_pair hs₂_ne.symm, hN] at this; dsimp only [N₂]; omega
  have hN₂_le_sq : N₂.card ≤ q * q := by rw [hN₂_card]; exact Nat.le_mul_of_pos_left q (by omega)
  obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
    cheap_segment_le_sq (N := N₂) (by omega : 1 ≤ q) (free.mono_set sdiff_subset) hN₂_le_sq (h - 2) (by omega)
  have hdisj_pS : Disjoint ({s₁, s₂} : Finset ℕ) S' := by
    apply disjoint_left.mpr; intro x hxp hxS'
    exact (Finset.mem_sdiff.mp (hS'sub hxS')).2 hxp
  let S := {s₁, s₂} ∪ S'
  have hSsub : S ⊆ N := union_subset hpair_sub (hS'sub.trans sdiff_subset)
  have hScard : S.card = h := by
    rw [card_union_of_disjoint hdisj_pS, card_pair hs₂_ne.symm, hS'card]; omega
  have hrem_eq : N \ S = N₂ \ S' := by
    ext y; simp only [S, N₂, Finset.mem_sdiff, Finset.mem_union]; tauto
  have hS'_zero : ∀ z ∈ S', (outN D (N \ S) z).card = 0 := by
    intro z hz
    rw [hrem_eq]
    have h1 := hS'pt z hz
    rw [hN₂_card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1
    omega
  have hs1_sub : outN D (N \ S) s₁ ⊆ outN D N₂ s₁ := fun y hy =>
    mem_outN.mpr ⟨(Finset.mem_sdiff.mp (hrem_eq ▸ (mem_outN.mp hy).1)).1, (mem_outN.mp hy).2⟩
  have hs2_sub : outN D (N \ S) s₂ ⊆ outN D N₂ s₂ := fun y hy =>
    mem_outN.mpr ⟨(Finset.mem_sdiff.mp (hrem_eq ▸ (mem_outN.mp hy).1)).1, (mem_outN.mp hy).2⟩
  have h12_sub : (outN D (N \ S) s₁).card + (outN D (N \ S) s₂).card ≤ 1 := by
    have h1 := card_le_card hs1_sub; have h2 := card_le_card hs2_sub
    dsimp only [N₂] at h1 h2; omega
  refine ⟨S, hSsub, hScard, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with hp | hzS'
    · rcases mem_insert.mp hp with rfl | hp'
      · omega
      · rw [mem_singleton.mp hp']; omega
    · have := hS'_zero z hzS'; omega
  · change (∑ z ∈ {s₁, s₂} ∪ S', (outN D (N \ S) z).card) ≤ 1
    rw [sum_union hdisj_pS, sum_pair hs₂_ne.symm, sum_eq_zero hS'_zero, add_zero]
    exact h12_sub

/-- **Simple Directed Cycle Existence in a Sink-Free `q`-Free Digraph:**
Every nonempty sink-free `q`-free digraph on `N` contains a simple directed cycle
`c : ℕ → ℕ` of length `m ≥ q + 1`. -/
private theorem exists_simple_cycle_of_no_sink {D : CH.Digraph} {N : Finset ℕ} {q : ℕ}
    (free : QFree D N q) (hne : N.Nonempty) (hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card) :
    ∃ m : ℕ, q + 1 ≤ m ∧ ∃ c : ℕ → ℕ,
      (∀ t < m, c t ∈ N) ∧
      (∀ a < m, ∀ b < m, c a = c b → a = b) ∧
      (∀ t < m, D (c t) (c ((t + 1) % m)) = true) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let nxt : ℕ → ℕ := fun u =>
    if h : (outN D N u).Nonempty then h.choose else u
  have hnxt : ∀ u ∈ N, nxt u ∈ N ∧ D u (nxt u) = true := by
    intro u hu
    have hne_u : (outN D N u).Nonempty := card_pos.mp (by have := hmin1 u hu; omega)
    dsimp only [nxt]; rw [dite_eq_left hne_u]
    exact mem_outN.mp hne_u.choose_spec
  let f : ℕ → ℕ := fun i => nxt^[i] x₀
  have hf_mem : ∀ i, f i ∈ N := by
    intro i; induction i with
    | zero => exact hx₀
    | succ i ih =>
      show nxt^[i + 1] x₀ ∈ N
      rw [Function.iterate_succ_apply']
      exact (hnxt (f i) ih).1
  have hf_arc : ∀ i, D (f i) (f (i + 1)) = true := by
    intro i
    show D (f i) (nxt^[i + 1] x₀) = true
    rw [Function.iterate_succ_apply']
    exact (hnxt (f i) (hf_mem i)).2
  have hf_walk : ∀ i m, Walk D N (f i) (f (i + m)) m := by
    intro i m; induction m with
    | zero => exact .refl (f i)
    | succ m ih =>
      rw [show i + (m + 1) = (i + m) + 1 by omega]
      exact ih.snoc (hf_mem (i + m + 1)) (hf_arc (i + m))
  -- Pigeonhole on `range (N.card + 1) → N` yields some repeat `f a = f b` (`a < b`).
  have hex_rep : ∃ j, ∃ i < j, f i = f j := by
    by_contra! hno
    have hinj : Set.InjOn f (range (N.card + 1) : Set ℕ) := by
      intro a ha b hb hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · exact hno b a hlt hab
      · exact hno a b hgt hab.symm
    have hsub : (range (N.card + 1)).image f ⊆ N := fun y hy => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hf_mem i
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at hc
    omega
  let j := Nat.find hex_rep
  have hj_spec : ∃ i < j, f i = f j := Nat.find_spec hex_rep
  have hj_min : ∀ b < j, ∀ a < b, f a ≠ f b := by
    intro b hbj a hab heq
    exact Nat.find_min hex_rep hbj ⟨a, hab, heq⟩
  obtain ⟨i, hij, hfij⟩ := hj_spec
  let m := j - i
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  let c : ℕ → ℕ := fun t => f (i + t)
  have hc_mem : ∀ t < m, c t ∈ N := fun t _ => hf_mem (i + t)
  have hc_inj : ∀ a < m, ∀ b < m, c a = c b → a = b := by
    intro a ham b hbm hab
    by_contra hne_ab
    rcases lt_or_gt_of_ne hne_ab with hlt | hgt
    · exact hj_min (i + b) (by dsimp only [m] at hbm; omega) (i + a) (by omega) hab
    · exact hj_min (i + a) (by dsimp only [m] at ham; omega) (i + b) (by omega) hab.symm
  have hc_arc : ∀ t < m, D (c t) (c ((t + 1) % m)) = true := by
    intro t htm
    by_cases hlast : t + 1 < m
    · rw [Nat.mod_eq_of_lt hlast]
      show D (f (i + t)) (f (i + (t + 1))) = true
      rw [show i + (t + 1) = (i + t) + 1 by omega]
      exact hf_arc (i + t)
    · have hteq : t + 1 = m := by omega
      rw [hteq, Nat.mod_self]
      show D (f (i + t)) (f (i + 0)) = true
      rw [Nat.add_zero, hfij, show j = (i + t) + 1 by dsimp only [m] at hteq; omega]
      exact hf_arc (i + t)
  have hm_ge : q + 1 ≤ m := by
    by_contra! hlt
    have hwk := hf_walk i m
    rw [show i + m = j by dsimp only [m]; omega, ← hfij] at hwk
    exact free (f i) m hm_pos (by omega) hwk
  exact ⟨m, hm_ge, c, hc_mem, hc_inj, hc_arc⟩

/-- **General `V₁`-Path Peeling Lemma (Weapon 1 Core):**
If `N` is `q`-free (`2 ≤ q`, `q + 1 ≤ |N| ≤ 2 * q`) with no sink, let `k = |N| - q` and
`L = max 1 (q / (2 * k - 1))`. For any `1 ≤ p ≤ L`, there exists `P ⊆ N` of size `p`
sending at most `1` total cross-arc into `N \ P` (and `≤ 1` pointwise). -/
theorem exists_v1_path_of_no_sink {D : CH.Digraph} {N : Finset ℕ} {q p : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D N q)
    (hN_lo : q + 1 ≤ N.card) (hN_hi : N.card ≤ 2 * q)
    (hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card)
    (hp1 : 1 ≤ p) (hpL : p ≤ max 1 (q / (2 * (N.card - q) - 1))) :
    ∃ P ⊆ N, P.card = p ∧
      (∀ z ∈ P, (outN D (N \ P) z).card ≤ 1) ∧
      (∑ z ∈ P, (outN D (N \ P) z).card) ≤ 1 := by
  classical
  set k := N.card - q
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have hkq : k ≤ q := by dsimp only [k]; omega
  let V₁ := N.filter (fun x => (outN D N x).card = 1)
  let H := N \ V₁
  -- By `CH(q, 2)` deficiency bound: `2q + 1 ≤ |N| + |V₁|`, hence `|V₁| ≥ q + 1 - k ≥ 1` and `|H| ≤ 2k - 1`!
  have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
    free hmin1 (card_pos.mp (by omega))
  have hsum_V1 : (∑ x ∈ N, (2 - (outN D N x).card)) = V₁.card := by
    have hsplit : ∑ x ∈ N, (2 - (outN D N x).card) =
        ∑ x ∈ N, (if (outN D N x).card = 1 then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      have hx1 := hmin1 x hx
      by_cases h1 : (outN D N x).card = 1
      · rw [ite_eq_left h1, h1]
      · rw [ite_eq_right h1]; omega
    rw [hsplit, sum_boole, Nat.cast_id]
  have hV1_ge : q + 1 - k ≤ V₁.card := by
    rw [hsum_V1] at hdef; dsimp only [k]; omega
  have hH_le : H.card ≤ 2 * k - 1 := by
    have hpart := card_sdiff_add_card_eq_card (filter_subset (fun x => (outN D N x).card = 1) N)
    dsimp only [H, V₁, k] at hpart hV1_ge ⊢; omega
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < V₁.card)
    obtain ⟨hvN, hv1⟩ := mem_filter.mp hv
    refine ⟨{v}, singleton_subset_iff.mpr hvN, card_singleton v, ?_, ?_⟩
    · intro z hz; rw [mem_singleton.mp hz]
      have hsub : outN D (N \ {v}) v ⊆ outN D N v := fun y hy =>
        mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      exact (card_le_card hsub).trans hv1.le
    · rw [sum_singleton]
      have hsub : outN D (N \ {v}) v ⊆ outN D N v := fun y hy =>
        mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      exact (card_le_card hsub).trans hv1.le
  · -- `2 ≤ p ≤ q / (2 * k - 1)`: extract a simple directed cycle `c` of length `m ≥ q + 1`!
    set L := q / (2 * k - 1)
    have hpL' : p ≤ L := by
      have : p ≤ max 1 L := hpL
      omega
    have hL2 : 2 ≤ L := by omega
    obtain ⟨m, hm_ge, c, hc_mem, hc_inj, hc_arc⟩ :=
      exists_simple_cycle_of_no_sink free (card_pos.mp (by omega)) hmin1
    have hLm : L < m := by
      have : L ≤ q := Nat.div_le_self q (2 * k - 1)
      omega
    -- Produce a length-`p` contiguous `V₁`-block `(g, a)` with `a + p ≤ m`!
    have hblock : ∃ g : ℕ → ℕ, ∃ a : ℕ, a + p ≤ m ∧
        (∀ t < m, g t ∈ N) ∧
        (∀ u < m, ∀ v < m, g u = g v → u = v) ∧
        (∀ r < p, g (a + r) ∈ V₁) ∧
        (∀ r < p - 1, D (g (a + r)) (g (a + (r + 1))) = true) := by
      by_cases hallV1 : ∀ t < m, c t ∈ V₁
      · refine ⟨c, 0, by omega, hc_mem, hc_inj, fun r hr => by simpa using hallV1 r (by omega), ?_⟩
        intro r hr
        have h1 := hc_arc r (by omega)
        rw [Nat.mod_eq_of_lt (by omega : r + 1 < m)] at h1
        simpa using h1
      · push Not at hallV1
        obtain ⟨t₀, ht₀m, ht₀_notV1⟩ := hallV1
        have ht₀H : c t₀ ∈ H := Finset.mem_sdiff.mpr ⟨hc_mem t₀ ht₀m, ht₀_notV1⟩
        let g : ℕ → ℕ := fun t => c ((t₀ + t) % m)
        have hg_mem : ∀ t < m, g t ∈ N := fun t _ => hc_mem _ (Nat.mod_lt _ (by omega))
        have hg_inj : ∀ u < m, ∀ v < m, g u = g v → u = v := by
          intro u hum v hvm huv
          have hmod := hc_inj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) huv
          have hsub : (t₀ + u) % m = (t₀ + v) % m := hmod
          by_cases hu : t₀ + u < m <;> by_cases hv : t₀ + v < m
          · rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hsub; omega
          · rw [Nat.mod_eq_of_lt hu, show (t₀ + v) % m = t₀ + v - m by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hsub; omega
          · rw [Nat.mod_eq_of_lt hv, show (t₀ + u) % m = t₀ + u - m by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hsub; omega
          · rw [show (t₀ + u) % m = t₀ + u - m by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
              show (t₀ + v) % m = t₀ + v - m by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at hsub; omega
        have hg_arc : ∀ t < m, D (g t) (g ((t + 1) % m)) = true := by
          intro t htm
          have h1 := hc_arc ((t₀ + t) % m) (Nat.mod_lt _ (by omega))
          have hmod_eq : ((t₀ + t) % m + 1) % m = (t₀ + (t + 1) % m) % m := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [hmod_eq] at h1
          exact h1
        let B := (range m).filter (fun t => g t ∈ H)
        have h0B : 0 ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega), by
          dsimp only [g]; rw [Nat.add_zero, Nat.mod_eq_of_lt ht₀m]; exact ht₀H⟩
        have hB_le : B.card ≤ 2 * k - 1 := by
          have hinjB : Set.InjOn g (B : Set ℕ) := fun u hu v hv =>
            hg_inj u (mem_range.mp (mem_filter.mp hu).1) v (mem_range.mp (mem_filter.mp hv).1)
          have hsubB : B.image g ⊆ H := fun y hy => by
            obtain ⟨t, htB, rfl⟩ := mem_image.mp hy; exact (mem_filter.mp htB).2
          have hc := card_le_card hsubB
          rw [card_image_of_injOn hinjB] at hc
          exact hc.trans hH_le
        -- Counting contradiction: if every `t ∈ range m` were within `< L` of its preceding `b ∈ B`,
        -- then `m ≤ |B| * L ≤ (2k - 1) * (q / (2k - 1)) ≤ q < m`!
        have hex_gap : ∃ t ∈ range m, ∃ b ∈ B, b + L ≤ t ∧ ∀ u ∈ B, u ≤ t → u ≤ b := by
          by_contra! hno
          have hcov : range m ⊆ B.biUnion (fun b => Ico b (b + L)) := by
            intro t ht
            let Bt := B.filter (fun u => u ≤ t)
            have hBt_ne : Bt.Nonempty := ⟨0, mem_filter.mpr ⟨h0B, Nat.zero_le t⟩⟩
            let b := Bt.max' hBt_ne
            have hb_mem : b ∈ Bt := max'_mem Bt hBt_ne
            obtain ⟨hbB, hbt⟩ := mem_filter.mp hb_mem
            have hb_max : ∀ u ∈ B, u ≤ t → u ≤ b := fun u huB hut =>
              le_max' Bt u (mem_filter.mpr ⟨huB, hut⟩)
            have hlt_bL : t < b + L := by
              by_contra! hge
              exact absurd (hno t ht b hbB hge) (by push Not; exact hb_max)
            exact mem_biUnion.mpr ⟨b, hbB, mem_Ico.mpr ⟨hbt, hlt_bL⟩⟩
          have hc1 := card_le_card hcov
          rw [card_range] at hc1
          have hc2 := card_biUnion_le (s := B) (t := fun b => Ico b (b + L))
          have hsum_L : ∑ b ∈ B, (Ico b (b + L)).card = B.card * L := by
            have hpt : ∀ b ∈ B, (Ico b (b + L)).card = L := fun b _ => by rw [Nat.card_Ico]; omega
            rw [sum_congr rfl hpt, sum_const, smul_eq_mul]
          have hmul1 : B.card * L ≤ (2 * k - 1) * L := Nat.mul_le_mul_right L hB_le
          have hmul2 : (2 * k - 1) * L ≤ q := Nat.mul_div_le q (2 * k - 1)
          omega
        obtain ⟨t, htm_mem, b, _, hbLt, hb_max⟩ := hex_gap
        have htm : t < m := mem_range.mp htm_mem
        refine ⟨g, b + 1, by omega, hg_mem, hg_inj, ?_, ?_⟩
        · intro r hr
          have hnotB : b + 1 + r ∉ B := fun hmem => by
            have := hb_max (b + 1 + r) hmem (by omega); omega
          have hmemN : g (b + 1 + r) ∈ N := hg_mem (b + 1 + r) (by omega)
          by_contra hnotV1
          exact hnotB (mem_filter.mpr ⟨mem_range.mpr (by omega), Finset.mem_sdiff.mpr ⟨hmemN, hnotV1⟩⟩)
        · intro r hr
          have h1 := hg_arc (b + 1 + r) (by omega)
          rw [Nat.mod_eq_of_lt (by omega : b + 1 + r + 1 < m)] at h1
          simpa [Nat.add_assoc] using h1
    obtain ⟨g, a, hapm, hg_mem, hg_inj, hg_V1, hg_arc⟩ := hblock
    let P := (range p).image (fun r => g (a + r))
    have hPsub : P ⊆ N := fun y hy => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
      exact hg_mem (a + r) (by have := mem_range.mp hr; omega)
    have hPinj : Set.InjOn (fun r => g (a + r)) (range p : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := hg_inj (a + r₁) (by have := mem_range.mp hr₁; omega)
        (a + r₂) (by have := mem_range.mp hr₂; omega) heq
      omega
    have hPcard : P.card = p := by rw [card_image_of_injOn hPinj, card_range]
    have hP_nonlast : ∀ r < p - 1, outN D (N \ P) (g (a + r)) = ∅ := by
      intro r hr
      have hv1 : (outN D N (g (a + r))).card = 1 := (mem_filter.mp (hg_V1 r (by omega))).2
      have hnext_in_out : g (a + (r + 1)) ∈ outN D N (g (a + r)) :=
        mem_outN.mpr ⟨hg_mem (a + (r + 1)) (by omega), hg_arc r hr⟩
      have hnext_in_P : g (a + (r + 1)) ∈ P :=
        mem_image.mpr ⟨r + 1, mem_range.mpr (by omega), rfl⟩
      have hout_eq : outN D N (g (a + r)) = {g (a + (r + 1))} := by
        obtain ⟨y, hy⟩ := card_eq_one.mp hv1
        have : g (a + (r + 1)) = y := by rw [hy] at hnext_in_out; exact mem_singleton.mp hnext_in_out
        rw [hy, this]
      ext y
      simp only [mem_outN, notMem_empty, iff_false, not_and]
      intro hy hyarc
      obtain ⟨hyN, hynotP⟩ := Finset.mem_sdiff.mp hy
      have : y ∈ outN D N (g (a + r)) := mem_outN.mpr ⟨hyN, hyarc⟩
      rw [hout_eq, mem_singleton] at this
      exact hynotP (this ▸ hnext_in_P)
    have hP_le1 : ∀ r < p, (outN D (N \ P) (g (a + r))).card ≤ 1 := by
      intro r hr
      have hv1 : (outN D N (g (a + r))).card = 1 := (mem_filter.mp (hg_V1 r hr)).2
      have hsub : outN D (N \ P) (g (a + r)) ⊆ outN D N (g (a + r)) := fun y hy =>
        mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      exact (card_le_card hsub).trans hv1.le
    refine ⟨P, hPsub, hPcard, ?_, ?_⟩
    · intro z hz
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
      exact hP_le1 r (mem_range.mp hr)
    · rw [sum_image hPinj]
      have hsplit : range p = insert (p - 1) (range (p - 1)) := by
        ext r; simp only [mem_range, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hzero : ∑ r ∈ range (p - 1), (outN D (N \ P) (g (a + r))).card = 0 :=
        sum_eq_zero fun r hr => by rw [hP_nonlast r (mem_range.mp hr), card_empty]
      rw [hzero, add_zero]
      exact hP_le1 (p - 1) (by omega)

/-! ### 3. Master Sharp Peeling Theorem (`peelSharp_segment`) -/

/-- **General Cycle-Segment Peeling Theorem (ALL `2 ≤ q`, `|N| ≤ q * q`, `h ≤ |N|`):**
Every `q`-free subset `N` of size `≤ q * q` admits `S ⊆ N` of size `h` with pointwise
cross-degree `≤ (N.card - 1) / q` and total cross-arcs `≤ peelSharp q N.card h`. -/
theorem peelSharp_segment {D : CH.Digraph} {q : ℕ} (hq2 : 2 ≤ q) :
    ∀ h (N : Finset ℕ), QFree D N q → N.card ≤ q * q → h ≤ N.card →
      ∃ S ⊆ N, S.card = h ∧
        (∀ z ∈ S, (outN D (N \ S) z).card ≤ (N.card - 1) / q) ∧
        (∑ z ∈ S, (outN D (N \ S) z).card) ≤ peelSharp q N.card h := by
  classical
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro N free hNsq hhN
    cases h with
    | zero =>
      exact ⟨∅, empty_subset N, card_empty, fun _ hz => (notMem_empty _ hz).elim, by simp [peelSharp]⟩
    | succ h =>
      by_cases hle_q : N.card ≤ q
      · obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
          cheap_segment_le_sq (by omega : 1 ≤ q) free hNsq (h + 1) hhN
        have hpeel0 : peelCap q N.card - peelCap q (N.card - (h + 1)) = 0 := by
          have := peelCap_le_of_le_two_q (q := q) (M := N.card) (by omega); omega
        refine ⟨S, hSsub, hScard, hSpt, ?_⟩
        unfold peelSharp; rw [ite_eq_left hle_q]; omega
      · by_cases hgt2q : 2 * q < N.card
        · obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
            cheap_segment_le_sq (by omega : 1 ≤ q) free hNsq (h + 1) hhN
          refine ⟨S, hSsub, hScard, hSpt, ?_⟩
          unfold peelSharp; rw [ite_eq_right hle_q, ite_eq_left hgt2q]; exact hSsum
        · -- Core band: `q + 1 ≤ N.card ≤ 2 * q` (so `(N.card - 1) / q = 1`!)
          have hdiv1 : (N.card - 1) / q = 1 := by
            have h1 : 1 * q ≤ N.card - 1 := by omega
            have h2 : N.card - 1 < 2 * q := by omega
            have hge := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr h1
            have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr h2
            omega
          set k := N.card - q
          by_cases hk1 : k = 1
          · obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
              cheap_segment_le_sq (by omega : 1 ≤ q) free hNsq (h + 1) hhN
            have hpeel1 : peelCap q N.card - peelCap q (N.card - (h + 1)) = 1 := by
              have hq0 : peelCap q q = 0 := by
                have := peelCap_le_of_le_two_q (q := q) (M := q) (by omega); omega
              have hq1 : peelCap q (q + 1) = 1 := by
                unfold peelCap; rw [hq0, Nat.div_self (by omega)]
              have hsub0 : peelCap q (N.card - (h + 1)) = 0 := by
                have := peelCap_le_of_le_two_q (q := q) (M := N.card - (h + 1)) (by omega); omega
              have hN1 : N.card = q + 1 := by dsimp only [k] at hk1; omega
              rw [hsub0, Nat.sub_zero, hN1, hq1]
            refine ⟨S, hSsub, hScard, hSpt, ?_⟩
            unfold peelSharp; rw [ite_eq_right hle_q, ite_eq_right hgt2q]
            dsimp only; rw [ite_eq_left hk1]; omega
          · by_cases hk2 : k = 2 ∧ 2 ≤ h + 1
            · obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ :=
                peel_q_plus_2_le_one_sharp hq2 free (by dsimp only [k] at hk2; omega) hk2.2 (by dsimp only [k] at hk2; omega)
              refine ⟨S, hSsub, hScard, fun z hz => by rw [hdiv1]; exact hSpt z hz, ?_⟩
              unfold peelSharp; rw [ite_eq_right hle_q, ite_eq_right hgt2q]
              dsimp only; rw [ite_eq_right hk1, ite_eq_left hk2]; exact hSsum
            · -- Inductive case: compare `max(sink, V₁-path)` against `peelCap`!
              set L := max 1 (q / (2 * k - 1))
              set p := min (h + 1) L
              have hp1 : 1 ≤ p := by dsimp only [p, L]; omega
              have hp_le_h : p ≤ h + 1 := Nat.min_le_left _ _
              have hp_le_L : p ≤ L := Nat.min_le_right _ _
              have hps_unfold : peelSharp q N.card (h + 1) =
                  min (max (peelSharp q (N.card - 1) h) (1 + peelSharp q (N.card - p) (h + 1 - p)))
                      (peelCap q N.card - peelCap q (N.card - (h + 1))) := by
                conv_lhs => unfold peelSharp
                rw [ite_eq_right hle_q, ite_eq_right hgt2q]
                dsimp only
                rw [ite_eq_right hk1, ite_eq_right hk2]
              rw [hps_unfold]
              by_cases hcap_wins : peelCap q N.card - peelCap q (N.card - (h + 1)) ≤
                  max (peelSharp q (N.card - 1) h) (1 + peelSharp q (N.card - p) (h + 1 - p))
              · rw [min_eq_right hcap_wins]
                exact cheap_segment_le_sq (by omega : 1 ≤ q) free hNsq (h + 1) hhN
              · rw [min_eq_left (by omega)]
                by_cases hsink : ∃ w ∈ N, (outN D N w).card = 0
                · -- Branch 1: peel sink `w` at cost `0`!
                  obtain ⟨w, hwN, hw0⟩ := hsink
                  let N' := N.erase w
                  have hN'card : N'.card = N.card - 1 := by rw [card_erase_of_mem hwN]
                  obtain ⟨S', hS'sub, hS'card, hS'pt, hS'sum⟩ :=
                    ih h (by omega) N' (free.mono_set (erase_subset w N)) (by omega) (by omega)
                  have hw_notS' : w ∉ S' := fun hm => (mem_erase.mp (hS'sub hm)).1 rfl
                  let S := insert w S'
                  have hSsub : S ⊆ N := insert_subset hwN (hS'sub.trans (erase_subset w N))
                  have hScard : S.card = h + 1 := by rw [card_insert_of_notMem hw_notS', hS'card]
                  have hrem : N \ S = N' \ S' := by
                    ext y; simp only [S, N', Finset.mem_sdiff, mem_insert, mem_erase]; tauto
                  have hw_rem0 : (outN D (N \ S) w).card = 0 := by
                    have hsub : outN D (N \ S) w ⊆ outN D N w := fun y hy =>
                      mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
                    have := (card_le_card hsub).trans hw0.le; omega
                  have hS'_le1 : ∀ z ∈ S', (outN D (N \ S) z).card ≤ (N.card - 1) / q := by
                    intro z hz; rw [hrem]
                    exact (hS'pt z hz).trans (Nat.div_le_div_right (by omega))
                  refine ⟨S, hSsub, hScard, ?_, ?_⟩
                  · intro z hz; rcases mem_insert.mp hz with rfl | hzS'
                    · omega
                    · exact hS'_le1 z hzS'
                  · change (∑ z ∈ insert w S', (outN D (N \ S) z).card) ≤ _
                    rw [sum_insert hw_notS', hw_rem0, zero_add]
                    have hsum_eq : ∑ z ∈ S', (outN D (N \ S) z).card =
                        ∑ z ∈ S', (outN D (N' \ S') z).card :=
                      sum_congr rfl fun z _ => by rw [hrem]
                    rw [hsum_eq]
                    exact (hS'sum.trans (by rw [hN'card])).trans (le_max_left _ _)
                · -- Branch 2: no sink in `N` ⇒ peel `V₁`-path `P` of size `p` at cost `≤ 1`!
                  push Not at hsink
                  have hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
                  obtain ⟨P, hPsub, hPcard, hPpt, hPsum⟩ :=
                    exists_v1_path_of_no_sink hq2 free (by omega) (by omega) hmin1 hp1 hp_le_L
                  let N' := N \ P
                  have hN'card : N'.card = N.card - p := by
                    have := card_sdiff_add_card_eq_card hPsub; dsimp only [N']; omega
                  obtain ⟨S', hS'sub, hS'card, hS'pt, hS'sum⟩ :=
                    ih (h + 1 - p) (by omega) N' (free.mono_set sdiff_subset) (by omega) (by omega)
                  have hdisj_PS' : Disjoint P S' := disjoint_left.mpr fun x hxP hxS' =>
                    (Finset.mem_sdiff.mp (hS'sub hxS')).2 hxP
                  let S := P ∪ S'
                  have hSsub : S ⊆ N := union_subset hPsub (hS'sub.trans sdiff_subset)
                  have hScard : S.card = h + 1 := by
                    rw [card_union_of_disjoint hdisj_PS', hPcard, hS'card]; omega
                  have hrem : N \ S = N' \ S' := by
                    ext y; simp only [S, N', Finset.mem_sdiff, mem_union]; tauto
                  have hrem_sub : N \ S ⊆ N \ P := fun y hy =>
                    Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
                      fun hyP => (Finset.mem_sdiff.mp hy).2 (mem_union_left _ hyP)⟩
                  have hP_le : ∀ z ∈ P, (outN D (N \ S) z).card ≤ (outN D (N \ P) z).card := fun z _ =>
                    card_le_card fun y hy => mem_outN.mpr ⟨hrem_sub (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
                  refine ⟨S, hSsub, hScard, ?_, ?_⟩
                  · intro z hz
                    rcases mem_union.mp hz with hzP | hzS'
                    · rw [hdiv1]; exact (hP_le z hzP).trans (hPpt z hzP)
                    · rw [hrem]; exact (hS'pt z hzS').trans (Nat.div_le_div_right (by omega))
                  · change (∑ z ∈ P ∪ S', (outN D (N \ S) z).card) ≤ _
                    rw [sum_union hdisj_PS']
                    have hsumP : ∑ z ∈ P, (outN D (N \ S) z).card ≤ 1 :=
                      (sum_le_sum hP_le).trans hPsum
                    have hsumS' : ∑ z ∈ S', (outN D (N \ S) z).card ≤ peelSharp q (N.card - p) (h + 1 - p) := by
                      have heq : ∑ z ∈ S', (outN D (N \ S) z).card =
                          ∑ z ∈ S', (outN D (N' \ S') z).card :=
                        sum_congr rfl fun z _ => by rw [hrem]
                      rw [heq, ← hN'card]; exact hS'sum
                    exact (Nat.add_le_add hsumP hsumS').trans (le_max_right _ _)

/-! ### 4. Sharp Retained-Budget Theorem (`peelSharp` + `e0`-Save + Local `noPairFan`) -/

/-- **Sharp Closed-Shell Retained-Budget Theorem (`r = q + 1`, `2 ≤ q`):**
Combines `peelSharp_segment` (Weapon 1) AND the exact **`e0`-save** (`loss = 0, |N| = q + 1`
incurs `0` peel cost whenever `(N, T)` is not a complete `C_{q+1}`-fan)! -/
theorem closed_shell_retained_budget_sharp
    {D : CH.Digraph} {V U N T : Finset ℕ} {q d h loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V)
    (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 1 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 1 ≤ (outN D V z).card)
    (noPairFan : ¬ IsCompleteFan D V q N T)
    (nq : N.card ≤ q * q)
    (h1 : 1 ≤ h) (hsize : h ≤ N.card)
    (width : N.card + d ≤ (q + 1) + h) (d1 : 1 ≤ d)
    (short : T.card + loss < q + 1)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card = q + 1)) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) +
          (if loss = 0 ∧ N.card = q + 1 then 0 else peelSharp q N.card h) := by
  classical
  by_cases he0 : loss = 0 ∧ N.card = q + 1
  · -- Exact `e0`-save branch (`loss = 0, |N| = q + 1`): peel cost is **0**, NOT 1!
    obtain ⟨hloss0, hNcard⟩ := he0
    subst hloss0
    rw [ite_eq_left ⟨rfl, hNcard⟩, add_zero]
    have hTle : T.card ≤ q := by omega
    have hpivot : ∃ w0 ∈ N, (outN D N w0).card ≤ 1 ∧
        ((outN D N w0).card = 0 ∨ 1 ≤ (outN D U w0).card) := by
      by_cases hsink : ∃ w0 ∈ N, (outN D N w0).card = 0
      · obtain ⟨w0, hw0, hz⟩ := hsink; exact ⟨w0, hw0, by omega, Or.inl hz⟩
      · push Not at hsink
        have hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
        have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set nv) hNcard hmin1
        by_cases htoU : ∃ w0 ∈ N, 1 ≤ (outN D U w0).card
        · obtain ⟨w0, hw0, hUpos⟩ := htoU; exact ⟨w0, hw0, by rw [hdeg1 w0 hw0], Or.inr hUpos⟩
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
              intro y hy; rw [← hTeq] at hy
              exact mem_outN.mpr ⟨tv (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < N.card)
            exact ⟨(hall x0 hx0).1, fun x hx => (hall x hx).2⟩
          exact noPairFan ⟨nv, tv, nt, hNcard, hTfull.1, fun x hx => ⟨hdeg1 x hx, hTfull.2 x hx⟩⟩
    obtain ⟨w0, hw0N, _, hw0_ok⟩ := hpivot
    let N' := N.erase w0
    have hN'card : N'.card = q := by rw [card_erase_of_mem hw0N, hNcard]; omega
    have hN'le_sq : N'.card ≤ q * q := by rw [hN'card]; exact Nat.le_mul_of_pos_left q (by omega)
    obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
      cheap_segment_le_sq (N := N') (by omega : 1 ≤ q) (free.mono_set ((erase_subset w0 N).trans nv)) hN'le_sq (h - 1) (by omega)
    have hw0_notS' : w0 ∉ S' := fun hm => (mem_erase.mp (hS'sub hm)).1 rfl
    let S := insert w0 S'
    have hSsub : S ⊆ N := insert_subset hw0N (hS'sub.trans (erase_subset w0 N))
    have hScard : S.card = h := by rw [card_insert_of_notMem hw0_notS', hS'card]; omega
    have hdiff_eq : N \ S = N' \ S' := by
      ext y; simp only [S, N', Finset.mem_sdiff, mem_insert, mem_erase]; tauto
    have hS'_zero : ∀ z ∈ S', (outN D (N \ S) z).card = 0 := by
      intro z hz; rw [hdiff_eq]
      have h1 := hS'pt z hz
      rw [hN'card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1; omega
    have ds : Disjoint U S := un.mono_right hSsub
    have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
      intro v vu
      have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
        intro x hx
        obtain ⟨xa, xmiss⟩ := Finset.mem_sdiff.mp hx
        refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
        rcases mem_union.mp (closedU v vu xa) with a | a
        · exact mem_union_left _ a
        · by_cases xs : x ∈ S
          · exact mem_union_right _ xs
          · exact (xmiss (Finset.mem_sdiff.mpr ⟨a, xs⟩)).elim
      have hcap := card_le_card hsub
      have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
      have size := card_sdiff_add_card_eq_card hSsub
      have := degU v vu; omega
    have keep : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
      intro z zs
      have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
        intro x hx
        rcases mem_union.mp (closedN z (hSsub zs) hx) with a | xt
        · refine mem_union_left _ ?_
          rcases mem_union.mp a with xu | xn
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
          · by_cases xs : x ∈ S
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
            · exact mem_union_right _ (mem_outN.mpr ⟨Finset.mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
        · exact mem_union_right _ xt
      have hc := (degN z (hSsub zs)).trans
        ((card_le_card splitHeads).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
      omega
    have hS_pos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := by
      intro z zs
      rcases mem_insert.mp zs with hzw | hzS'
      · rw [hzw]
        rcases hw0_ok with hw0z | hw0U
        · have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
            mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
          have h0 : (outN D (N \ S) w0).card = 0 := by have := (card_le_card hsub).trans hw0z.le; omega
          have := keep w0 (mem_insert_self w0 S'); omega
        · have hsub : outN D U w0 ⊆ outN D (U ∪ S) w0 := fun y hy =>
            mem_outN.mpr ⟨mem_union_left _ (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
          exact hw0U.trans (card_le_card hsub)
      · have := keep z (mem_insert_of_mem hzS'); have := hS'_zero z hzS'; omega
    refine ⟨S, hSsub, hScard, ?_, ?_⟩
    · intro v hv
      rcases mem_union.mp hv with vu | vs
      · exact d1.trans (core v vu)
      · exact hS_pos v vs
    · rw [card_union_of_disjoint ds, hScard, sum_union ds]
      have zeroU : ∑ v ∈ U, (d - (outN D (U ∪ S) v).card) = 0 :=
        sum_eq_zero fun v vu => Nat.sub_eq_zero_of_le (core v vu)
      have sumS : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ h * (d - 1) := by
        calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
            ≤ ∑ _z ∈ S, (d - 1) := sum_le_sum fun z zs => Nat.sub_le_sub_left (hS_pos z zs) d
          _ = h * (d - 1) := by rw [sum_const, smul_eq_mul, hScard]
      rw [zeroU, zero_add, Nat.zero_add]; omega
  · -- General branch: `(N.card - 1) / q ≤ loss` ⇒ apply `peelSharp_segment`!
    rw [ite_eq_right he0]
    have hsafe : (N.card - 1) / q ≤ loss := hsafe_or.resolve_right he0
    obtain ⟨S, hSsub, hScard, hSpt, hSsum⟩ := peelSharp_segment hq2 h N (free.mono_set nv) nq hsize
    have ds : Disjoint U S := un.mono_right hSsub
    have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
      intro v vu
      have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
        intro x hx
        obtain ⟨xa, xmiss⟩ := Finset.mem_sdiff.mp hx
        refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
        rcases mem_union.mp (closedU v vu xa) with a | a
        · exact mem_union_left _ a
        · by_cases xs : x ∈ S
          · exact mem_union_right _ xs
          · exact (xmiss (Finset.mem_sdiff.mpr ⟨a, xs⟩)).elim
      have hcap := card_le_card hsub
      have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
      have size := card_sdiff_add_card_eq_card hSsub
      have := degU v vu; omega
    have keep : ∀ z ∈ S, loss + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
      intro z zs
      have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
        intro x hx
        rcases mem_union.mp (closedN z (hSsub zs) hx) with a | xt
        · refine mem_union_left _ ?_
          rcases mem_union.mp a with xu | xn
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
          · by_cases xs : x ∈ S
            · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
            · exact mem_union_right _ (mem_outN.mpr ⟨Finset.mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
        · exact mem_union_right _ xt
      have hc := (degN z (hSsub zs)).trans
        ((card_le_card splitHeads).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
      omega
    refine ⟨S, hSsub, hScard, ?_, ?_⟩
    · intro v hv
      rcases mem_union.mp hv with vu | vs
      · exact d1.trans (core v vu)
      · have h1 := keep v vs; have h2 := (hSpt v vs).trans hsafe; omega
    · rw [card_union_of_disjoint ds, hScard, sum_union ds]
      have zeroU : ∑ v ∈ U, (d - (outN D (U ∪ S) v).card) = 0 :=
        sum_eq_zero fun v vu => Nat.sub_eq_zero_of_le (core v vu)
      have boundS : ∀ z ∈ S, d - (outN D (U ∪ S) z).card ≤ (d - (loss + 1)) + (outN D (N \ S) z).card := by
        intro z zs; have := keep z zs; omega
      have sumS : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ h * (d - (loss + 1)) + peelSharp q N.card h := by
        calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
            ≤ ∑ z ∈ S, ((d - (loss + 1)) + (outN D (N \ S) z).card) := sum_le_sum boundS
          _ = (∑ _z ∈ S, (d - (loss + 1))) + ∑ z ∈ S, (outN D (N \ S) z).card := sum_add_distrib
          _ = h * (d - (loss + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
                rw [sum_const, smul_eq_mul, hScard]
          _ ≤ h * (d - (loss + 1)) + peelSharp q N.card h := Nat.add_le_add_left hSsum _
      rw [zeroU, zero_add]; omega

end LeanCH.Subdiagonal
