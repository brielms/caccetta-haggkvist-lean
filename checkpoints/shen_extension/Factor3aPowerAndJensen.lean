import checkpoints.shen_extension.PairPowerDomination
import checkpoints.shen_extension.MinimalPowerDescent
import LeanCH.BR.BRNearBoundaryRows

/-!
# Factor 3a (`SharedParent`): All-`q` `k`-Fold Ancestor Explosion and Global Jensen (`q = 3, 4`)

Lean 4.35.0.

On a `q`-free `s`-out-regular digraph `D` on `V` of order `|V| = q * (s - 1) + 2`
satisfying `∀ t, 0 < t → t < s → NoHost q t` (available on every minimal counterexample
via `MinimalPowerDescent.lower_host`):

1. **All-`q` `k`-fold cover (`k_fold_cover`)**: every proper subset `S ⊂ V` with `2 ≤ |S|`
   has a vertex `w ∈ V` hitting at least `(S.card - 2) / q + 2` targets in `S`, obtained
   by deleting a subset `S₀ ⊆ S` of size `q * (k - 1) + 2` and invoking `NoHost q (s - k)`.
2. **Iterated parent compression (`minParents`, `greedy_parent_cover`, `multi_step_ancestor`)**:
   iterating `k_fold_cover` covers any proper `S ⊂ V` in 1 step by at most `minParents q |S|`
   parents, and gives a single common ancestor at exact distance `d` whenever
   `(minParents q)^[d] |S| ≤ 1`.
3. **All-`q` degree & domination upgrades**:
   - `indegree_k_fold_lower` and `degree_k_fold_lower`: `1 < (minParents q)^[q - 1] s`
     (giving `6 ≤ s` at `q = 3`, `12 ≤ s` at `q = 4`, `56 ≤ s` at `q = 5`, `3966 ≤ s` at `q = 6`,
     replacing `JointBankBinaryReturn`'s `2^(q - 1) < s`).
   - `power_domination_k_fold`: upgrades `PairPowerDomination.power_domination` from `2^(q/2)`
     to any `t` with `(minParents q)^[q / 2] t ≤ 1`.
   - `common_in_head_cap`: for every `p, w ∈ V`,
     `1 < (minParents q)^[q - 2] (1 + minParents q (|inN p| - |outN (inN p) w|))`,
     giving `(outN D (inN D V p) w).card + 3 ≤ (inN D V p).card` at `q = 3` and `+ 8` at `q = 4`.
4. **Global Jensen + shortest-cycle savings (`q = 3` and `q = 4`)**:
   - `shortest_cycle_nonadj_savings`: every nonempty `QFree D A 3` set with `min_indeg ≥ 1`
     contains a shortest cycle of length `L ≥ 4` whose first two diagonals `{c₀, c₂}, {c₁, c₃}`
     are non-adjacent in both directions, giving `2 * ∑ u ∈ A, |inN A u| + 4 ≤ |A| * (|A| - 1)`.
   - `shared_parent_q3_gt_ten`: at `q = 3`, summing the local Jensen quadratic bound over all
     `p ∈ V` forces `0 ≤ s^2 - 11 * s + 8`, which combined with `6 ≤ s` forces **`11 ≤ s`**
     (killing `s = 2..10`, including the first open CH degree `s = 10, n = 29`!).
   - `shared_parent_q4_gt_sixteen`: at `q = 4`, `B₂(p)` ball growth + `q4_in_head_cap` (`K₄ = 8`)
     forces **`17 ≤ s`** (killing `s = 2..16`).
   - `shared_parent_q5_gt_66`: at `q = 5`, `B₃(p)` ball growth + `q5_in_head_cap` (`K₅ = 44`)
     forces **`67 ≤ s`** (killing `s = 2..66`).
   - `shared_parent_q6_gt_4490`: at `q = 6`, `B₄(p)` ball growth + `q6_in_head_cap` (`K₆ = 3304`)
     forces **`4491 ≤ s`** (killing `s = 2..4490`, 21× beyond `PairPowerDomination`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Factor3aPowerAndJensen
open Finset BRq2 BRq3 BR45 BypassRepair BypassBankReplay JointShortcutReplay
open PairPowerDomination MinimalPowerDescent

/-! ### Section 1: Greedy parent-cover function `minParents` -/

/-- Upper bound on the number of parents needed to cover a proper subset of size `n`
in one step via `k_fold_cover`. -/
def minParents (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | m + 3 => 1 + minParents q ((m + 1) - (m + 1) / q)
termination_by n => n
decreasing_by exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)

theorem minParents_zero (q : ℕ) : minParents q 0 = 0 := by simp [minParents]

theorem minParents_one (q : ℕ) : minParents q 1 = 1 := by simp [minParents]

theorem minParents_two (q : ℕ) : minParents q 2 = 1 := by simp [minParents]

theorem minParents_step {q n : ℕ} (hn : 3 ≤ n) :
    minParents q n = 1 + minParents q (n - ((n - 2) / q + 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsub : (m + 3) - ((m + 3 - 2) / q + 2) = (m + 1) - (m + 1) / q := by
    rw [show m + 3 - 2 = m + 1 by omega]
    omega
  rw [hsub]
  simp only [minParents]

private theorem div_succ_le (a q : ℕ) : (a + 1) / q ≤ a / q + 1 := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hpos : 0 < q := Nat.pos_of_ne_zero hq
    have h1 : q * (a / q) + a % q = a := Nat.div_add_mod a q
    have h2 : q * ((a + 1) / q) + (a + 1) % q = a + 1 := Nat.div_add_mod (a + 1) q
    have hr : a % q < q := Nat.mod_lt a hpos
    by_contra! hgt
    have hge2 : a / q + 2 ≤ (a + 1) / q := by omega
    have hmul : q * (a / q + 2) ≤ q * ((a + 1) / q) := Nat.mul_le_mul_left q hge2
    rw [Nat.mul_add] at hmul
    omega

private theorem minParents_succ_mono (q : ℕ) : ∀ n, minParents q n ≤ minParents q (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [minParents]
    | 1 => simp [minParents]
    | 2 => simp [minParents]
    | m + 3 =>
      rw [minParents_step (by omega : 3 ≤ m + 3), minParents_step (by omega : 3 ≤ m + 4)]
      have hlo : (m + 1) / q ≤ (m + 2) / q := Nat.div_le_div_right (Nat.le_succ _)
      have hhi : (m + 2) / q ≤ (m + 1) / q + 1 := div_succ_le (m + 1) q
      have hle : (m + 1) / q ≤ m + 1 := Nat.div_le_self (m + 1) q
      have h0a : 0 ≤ (m + 1) / q := Nat.zero_le _
      have h0b : 0 ≤ (m + 2) / q := Nat.zero_le _
      rw [show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega]
      set u := (m + 3) - ((m + 1) / q + 2)
      set v := (m + 4) - ((m + 2) / q + 2)
      have huv : v = u ∨ v = u + 1 := by omega
      rcases huv with heq | heq
      · rw [heq]
      · rw [heq]
        exact Nat.add_le_add_left (ih u (by omega)) 1

theorem minParents_mono {q a b : ℕ} (h : a ≤ b) : minParents q a ≤ minParents q b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (minParents_succ_mono q _)

theorem iter_minParents_mono {q d a b : ℕ} (h : a ≤ b) :
    (minParents q)^[d] a ≤ (minParents q)^[d] b := by
  induction d with
  | zero => exact h
  | succ d ih =>
    simp only [Function.iterate_succ_apply']
    exact minParents_mono ih

theorem minParents_le_self (q : ℕ) : ∀ n, minParents q n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [minParents]
    | 1 => simp [minParents]
    | 2 => simp [minParents]
    | m + 3 =>
      rw [minParents_step (by omega : 3 ≤ m + 3)]
      have h0 : 0 ≤ (m + 3 - 2) / q := Nat.zero_le _
      have hlt : (m + 3) - ((m + 3 - 2) / q + 2) < m + 3 := by omega
      have hih := ih _ hlt
      omega

theorem minParents_le_pred {q n : ℕ} (hn : 2 ≤ n) : minParents q n ≤ n - 1 := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => simp [minParents]
  | m + 3 =>
    rw [minParents_step (by omega : 3 ≤ m + 3)]
    have h0 : 0 ≤ (m + 3 - 2) / q := Nat.zero_le _
    have hself := minParents_le_self q ((m + 3) - ((m + 3 - 2) / q + 2))
    omega

private theorem minParents_step_bound {q a b k : ℕ} (hk : minParents q b ≤ k)
    (ha : 3 ≤ a) (hb : a - ((a - 2) / q + 2) ≤ b) :
    minParents q a ≤ k + 1 := by
  rw [minParents_step ha]
  have hm := minParents_mono (q := q) hb
  omega

/-! ### Section 2: All-`q` `k`-fold cover and multi-step ancestor compression -/

/-- Every proper subset `S ⊂ V` with `2 ≤ |S|` has a vertex in `V` hitting at least
`(S.card - 2) / q + 2` vertices of `S`, by invoking `NoHost q (s - k)` on the complement
of a subset of size `q * (k - 1) + 2`. -/
theorem k_fold_cover {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    {S : Finset ℕ} (sub : S ⊆ V) (two : 2 ≤ S.card) (strict : S.card < V.card) :
    ∃ w ∈ V, (S.card - 2) / q + 2 ≤ (outN D S w).card := by
  classical
  set r := (S.card - 2) / q
  set k := r + 1
  have hr0 : 0 ≤ r := Nat.zero_le _
  have hdiv : q * r + (S.card - 2) % q = S.card - 2 := Nat.div_add_mod (S.card - 2) q
  have hr_lt : r < s - 1 := by
    by_contra! hge
    have hmul : q * (s - 1) ≤ q * r := Nat.mul_le_mul_left q hge
    omega
  have hk_lt : k < s := by omega
  have hsk_pos : 0 < s - k := by omega
  have hsk_lt : s - k < s := by omega
  have hS0_le : q * r + 2 ≤ S.card := by omega
  obtain ⟨S0, hS0S, hS0card⟩ := exists_subset_card_eq hS0_le
  have hS0V : S0 ⊆ V := hS0S.trans sub
  set U := V \ S0
  have hUcard : U.card = q * (s - k) := by
    have hsub : U.card = V.card - S0.card := card_sdiff_of_subset hS0V
    have hmul : q * (s - 1) = q * (s - k) + q * r := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  have hUpos : 0 < U.card := by
    rw [hUcard]
    exact Nat.mul_pos (by omega) hsk_pos
  have hUne : U.Nonempty := card_pos.mp hUpos
  have hno := lower (s - k) hsk_pos hsk_lt D U hUne hUcard.le (free.mono_set sdiff_subset)
  push Not at hno
  obtain ⟨w, hwU, hwdeg⟩ := hno
  have hwV : w ∈ V := (mem_sdiff.mp hwU).1
  have hsplit : (outN D V w).card = (outN D U w).card + (outN D S0 w).card := by
    have hunion : U ∪ S0 = V := sdiff_union_of_subset hS0V
    have hdisj : Disjoint U S0 := disjoint_sdiff_self_left
    rw [← card_outN_union hdisj, hunion]
  have hS0_hit : k + 1 ≤ (outN D S0 w).card := by
    rw [reg w hwV] at hsplit
    omega
  have hmono : outN D S0 w ⊆ outN D S w := fun z hz =>
    mem_outN.mpr ⟨hS0S (mem_outN.mp hz).1, (mem_outN.mp hz).2⟩
  exact ⟨w, hwV, hS0_hit.trans (card_le_card hmono)⟩

/-- Self-contained pair cover on `V` (including `u = v`) from `k_fold_cover`. -/
theorem pair_cover_of_k_fold {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    {u v : ℕ} (uv : u ∈ V) (vv : v ∈ V) :
    ∃ w ∈ V, D w u = true ∧ D w v = true := by
  classical
  have hV4 : 4 ≤ V.card := by
    have hmul : 2 * 1 ≤ q * (s - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hdistinct : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ w ∈ V, D w a = true ∧ D w b = true := by
    intro a ha b hb hab
    have hsub : ({a, b} : Finset ℕ) ⊆ V := insert_subset ha (singleton_subset_iff.mpr hb)
    have hcard : ({a, b} : Finset ℕ).card = 2 := card_pair hab
    obtain ⟨w, hwV, hwcard⟩ := k_fold_cover hq hs free reg order lower hsub (by omega) (by omega)
    rw [hcard] at hwcard
    have h0 : 0 ≤ (2 - 2) / q := Nat.zero_le _
    have heq : outN D ({a, b} : Finset ℕ) w = {a, b} :=
      eq_of_subset_of_card_le outN_subset (by omega)
    have ha' : a ∈ outN D ({a, b} : Finset ℕ) w := by rw [heq]; exact mem_insert_self a {b}
    have hb' : b ∈ outN D ({a, b} : Finset ℕ) w := by
      rw [heq]; exact mem_insert_of_mem (mem_singleton_self b)
    exact ⟨w, hwV, (mem_outN.mp ha').2, (mem_outN.mp hb').2⟩
  by_cases huv : u = v
  · subst huv
    have hne : (V.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem uv]; omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨w, hwV, hwu, _⟩ := hdistinct u uv x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
    exact ⟨w, hwV, hwu, hwu⟩
  · exact hdistinct u uv v vv huv

/-- Greedy 1-step parent cover of any proper subset `S ⊂ V` using at most `minParents q S.card`
vertices of `V`. -/
theorem greedy_parent_cover {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    {S : Finset ℕ} (sub : S ⊆ V) (strict : S.card < V.card) :
    ∃ P ⊆ V, P.card ≤ minParents q S.card ∧ ∀ a ∈ S, ∃ w ∈ P, D w a = true := by
  classical
  suffices h : ∀ n, ∀ S ⊆ V, S.card = n → n < V.card →
      ∃ P ⊆ V, P.card ≤ minParents q n ∧ ∀ a ∈ S, ∃ w ∈ P, D w a = true from
    h S.card S sub rfl strict
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S sub hcard strict
    match n with
    | 0 =>
      have hS : S = ∅ := card_eq_zero.mp hcard
      subst hS
      exact ⟨∅, empty_subset V, by simp [minParents], fun _ ha => absurd ha (notMem_empty _)⟩
    | 1 =>
      obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
      have haV : a ∈ V := sub (mem_singleton_self a)
      obtain ⟨w, hwV, hwa, _⟩ := pair_cover_of_k_fold hq hs free reg order lower haV haV
      refine ⟨{w}, singleton_subset_iff.mpr hwV, by simp [minParents], fun x hx => ?_⟩
      rw [mem_singleton.mp hx]
      exact ⟨w, mem_singleton_self w, hwa⟩
    | 2 =>
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
      have haV : a ∈ V := sub (mem_insert_self a {b})
      have hbV : b ∈ V := sub (mem_insert_of_mem (mem_singleton_self b))
      obtain ⟨w, hwV, hwa, hwb⟩ := pair_cover_of_k_fold hq hs free reg order lower haV hbV
      refine ⟨{w}, singleton_subset_iff.mpr hwV, by simp [minParents], fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | hxb
      · exact ⟨w, mem_singleton_self w, hwa⟩
      · rw [mem_singleton.mp hxb]
        exact ⟨w, mem_singleton_self w, hwb⟩
    | m + 3 =>
      obtain ⟨w, hwV, hwcard⟩ :=
        k_fold_cover hq hs free reg order lower sub (by omega) (by omega)
      rw [hcard] at hwcard
      have h0 : 0 ≤ (m + 3 - 2) / q := Nat.zero_le _
      set S' := S \ outN D S w
      have hS'sub : S' ⊆ V := sdiff_subset.trans sub
      have hS'card : S'.card = S.card - (outN D S w).card := card_sdiff_of_subset outN_subset
      have hS'le : S'.card ≤ (m + 3) - ((m + 3 - 2) / q + 2) := by omega
      have hS'lt : S'.card < m + 3 := by omega
      obtain ⟨P', hP'V, hP'card, hP'cov⟩ := ih S'.card hS'lt S' hS'sub rfl (by omega)
      have hmp := minParents_mono (q := q) hS'le
      refine ⟨insert w P', insert_subset hwV hP'V, ?_, fun a ha => ?_⟩
      · rw [minParents_step (by omega : 3 ≤ m + 3)]
        have hcard_ins := card_insert_le w P'
        omega
      · by_cases hhit : a ∈ outN D S w
        · exact ⟨w, mem_insert_self w P', (mem_outN.mp hhit).2⟩
        · obtain ⟨u, huP', hua⟩ := hP'cov a (mem_sdiff.mpr ⟨ha, hhit⟩)
          exact ⟨u, mem_insert_of_mem huP', hua⟩

/-- Any proper subset `S ⊂ V` whose size compresses to at most `1` under `d` iterations of
`minParents q` has a single common ancestor at exact walk length `d`. -/
theorem multi_step_ancestor {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (d : ℕ) {S : Finset ℕ} (sub : S ⊆ V) (strict : S.card < V.card)
    (small : (minParents q)^[d] S.card ≤ 1) :
    ∃ w ∈ V, ∀ a ∈ S, Walk D V w a d := by
  classical
  have hVne : V.Nonempty := card_pos.mp (by omega)
  induction d generalizing S with
  | zero =>
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha⟩ := hne
      refine ⟨a, sub ha, fun b hb => ?_⟩
      have heq : b = a := card_le_one.mp small b hb a ha
      rw [heq]
      exact Walk.refl a
    · obtain ⟨w, hwV⟩ := hVne
      exact ⟨w, hwV, fun a ha => False.elim (hne ⟨a, ha⟩)⟩
  | succ d ih =>
    obtain ⟨P, hPV, hPcard, hPcov⟩ := greedy_parent_cover hq hs free reg order lower sub strict
    have hPstrict : P.card < V.card :=
      lt_of_le_of_lt (hPcard.trans (minParents_le_self q S.card)) strict
    have hPsmall : (minParents q)^[d] P.card ≤ 1 := by
      have h1 := iter_minParents_mono (q := q) (d := d) hPcard
      rw [← Function.iterate_succ_apply (minParents q) d S.card] at h1
      exact h1.trans small
    obtain ⟨w, hwV, hwalk⟩ := ih hPV hPstrict hPsmall
    refine ⟨w, hwV, fun a ha => ?_⟩
    obtain ⟨u, huP, hua⟩ := hPcov a ha
    exact (hwalk u huP).snoc (sub ha) hua

/-! ### Section 3: All-`q` degree floors, domination upgrade, and head-cap law -/

/-- Every in-neighborhood `inN D V p` resists `(q - 1)` iterations of `minParents q`. -/
theorem indegree_k_fold_lower {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    {p : ℕ} (pv : p ∈ V) :
    1 < (minParents q)^[q - 1] (inN D V p).card := by
  classical
  by_contra! hsmall
  have hsub : inN D V p ⊆ V := fun _ h => (mem_inN.mp h).1
  have hpnot : p ∉ inN D V p := fun h => loopfree free (by omega) pv (mem_inN.mp h).2
  have hstrict : (inN D V p).card < V.card := by
    have her : inN D V p ⊆ V.erase p := fun z hz =>
      mem_erase.mpr ⟨fun h => hpnot (h ▸ hz), hsub hz⟩
    have hc := card_le_card her
    rw [card_erase_of_mem pv] at hc
    have hVpos : 0 < V.card := by omega
    omega
  obtain ⟨w, hwV, hwalk⟩ :=
    multi_step_ancestor hq hs free reg order lower (q - 1) hsub hstrict hsmall
  obtain ⟨u, huV, hup, huw⟩ := pair_cover_of_k_fold hq hs free reg order lower pv hwV
  have hcyc : Walk D V w w (q - 1 + 1) := (hwalk u (mem_inN.mpr ⟨huV, hup⟩)).snoc hwV huw
  exact free w (q - 1 + 1) (by omega) (by omega) hcyc

/-- Global all-`q` degree lower bound: `1 < (minParents q)^[q - 1] s`. -/
theorem degree_k_fold_lower {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t) :
    1 < (minParents q)^[q - 1] s := by
  classical
  have hVne : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨p, pv, hps⟩ : ∃ p ∈ V, (inN D V p).card ≤ s := by
    by_contra! hgt
    have hlt : ∑ v ∈ V, (outN D V v).card < ∑ v ∈ V, (inN D V v).card :=
      sum_lt_sum_of_nonempty hVne (fun v hv => by rw [reg v hv]; exact hgt v hv)
    exact (ne_of_lt hlt) (Compose.ThinRigid.sum_out_eq_sum_in D V)
  exact lt_of_lt_of_le (indegree_k_fold_lower hq hs free reg order lower pv)
    (iter_minParents_mono hps)

/-- `q = 3` immediate floor from `degree_k_fold_lower`: `6 ≤ s` (beats `2^(3-1) + 1 = 5`). -/
theorem shared_parent_q3_ge_six {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 3 t) :
    6 ≤ s := by
  by_contra! hle
  have hm2 : minParents 3 2 ≤ 1 := by simp [minParents]
  have h1 : minParents 3 5 ≤ 2 := minParents_step_bound hm2 (by omega) (by omega)
  have h2 : (minParents 3)^[2] 5 ≤ 1 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    exact (minParents_mono h1).trans hm2
  have hdeg : 1 < (minParents 3)^[2] s := degree_k_fold_lower (by omega : 2 ≤ 3) hs free reg order lower
  have hmono := iter_minParents_mono (q := 3) (d := 2) (by omega : s ≤ 5)
  omega

/-- `q = 4` immediate floor from `degree_k_fold_lower`: `12 ≤ s` (beats `degree_nine`'s `10 ≤ s`). -/
theorem shared_parent_q4_ge_twelve {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 4 t) :
    12 ≤ s := by
  by_contra! hle
  have hm2 : minParents 4 2 ≤ 1 := by simp [minParents]
  have hm4 : minParents 4 4 ≤ 2 := minParents_step_bound hm2 (by omega) (by omega)
  have hm7 : minParents 4 7 ≤ 3 := minParents_step_bound hm4 (by omega) (by omega)
  have hm11 : minParents 4 11 ≤ 4 := minParents_step_bound hm7 (by omega) (by omega)
  have h3 : (minParents 4)^[3] 11 ≤ 1 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    exact (minParents_mono ((minParents_mono hm11).trans hm4)).trans hm2
  have hdeg : 1 < (minParents 4)^[3] s := degree_k_fold_lower (by omega : 2 ≤ 4) hs free reg order lower
  have hmono := iter_minParents_mono (q := 4) (d := 3) (by omega : s ≤ 11)
  omega

private theorem mp5_4 : minParents 5 4 ≤ 2 :=
  minParents_step_bound (b := 2) (by simp [minParents]) (by omega) (by omega)

private theorem mp5_10 : minParents 5 10 ≤ 4 := by
  have hm7 : minParents 5 7 ≤ 3 := minParents_step_bound mp5_4 (by omega) (by omega)
  exact minParents_step_bound hm7 (by omega) (by omega)

private theorem mp5_43 : minParents 5 43 ≤ 9 := by
  have hm14 : minParents 5 14 ≤ 5 := minParents_step_bound mp5_10 (by omega) (by omega)
  have hm19 : minParents 5 19 ≤ 6 := minParents_step_bound hm14 (by omega) (by omega)
  have hm25 : minParents 5 25 ≤ 7 := minParents_step_bound hm19 (by omega) (by omega)
  have hm33 : minParents 5 33 ≤ 8 := minParents_step_bound hm25 (by omega) (by omega)
  exact minParents_step_bound hm33 (by omega) (by omega)

/-- `q = 5` immediate floor from `degree_k_fold_lower`: `56 ≤ s` (3.3× over `2^4 + 1 = 17`). -/
theorem shared_parent_q5_ge_fifty_six {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 5) (reg : OutEq s D V)
    (order : V.card = 5 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 5 t) :
    56 ≤ s := by
  by_contra! hle
  have hm2 : minParents 5 2 ≤ 1 := by simp [minParents]
  have hm55 : minParents 5 55 ≤ 10 := minParents_step_bound mp5_43 (by omega) (by omega)
  have h4 : (minParents 5)^[4] 55 ≤ 1 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    have s1 := (minParents_mono hm55).trans mp5_10
    have s2 := (minParents_mono s1).trans mp5_4
    exact (minParents_mono s2).trans hm2
  have hdeg : 1 < (minParents 5)^[4] s := degree_k_fold_lower (by omega : 2 ≤ 5) hs free reg order lower
  have hmono := iter_minParents_mono (q := 5) (d := 4) (by omega : s ≤ 55)
  omega

private theorem mp6_4 : minParents 6 4 ≤ 2 :=
  minParents_step_bound (b := 2) (by simp [minParents]) (by omega) (by omega)

private theorem mp6_9 : minParents 6 9 ≤ 4 := by
  have hm6 : minParents 6 6 ≤ 3 := minParents_step_bound mp6_4 (by omega) (by omega)
  exact minParents_step_bound hm6 (by omega) (by omega)

private theorem mp6_34 : minParents 6 34 ≤ 9 := by
  have hm12 : minParents 6 12 ≤ 5 := minParents_step_bound mp6_9 (by omega) (by omega)
  have hm16 : minParents 6 16 ≤ 6 := minParents_step_bound hm12 (by omega) (by omega)
  have hm21 : minParents 6 21 ≤ 7 := minParents_step_bound hm16 (by omega) (by omega)
  have hm27 : minParents 6 27 ≤ 8 := minParents_step_bound hm21 (by omega) (by omega)
  exact minParents_step_bound hm27 (by omega) (by omega)

private theorem mp6_3303 : minParents 6 3303 ≤ 33 := by
  have hm42 : minParents 6 42 ≤ 10 := minParents_step_bound mp6_34 (by omega) (by omega)
  have hm52 : minParents 6 52 ≤ 11 := minParents_step_bound hm42 (by omega) (by omega)
  have hm64 : minParents 6 64 ≤ 12 := minParents_step_bound hm52 (by omega) (by omega)
  have hm78 : minParents 6 78 ≤ 13 := minParents_step_bound hm64 (by omega) (by omega)
  have hm95 : minParents 6 95 ≤ 14 := minParents_step_bound hm78 (by omega) (by omega)
  have hm116 : minParents 6 116 ≤ 15 := minParents_step_bound hm95 (by omega) (by omega)
  have hm141 : minParents 6 141 ≤ 16 := minParents_step_bound hm116 (by omega) (by omega)
  have hm171 : minParents 6 171 ≤ 17 := minParents_step_bound hm141 (by omega) (by omega)
  have hm207 : minParents 6 207 ≤ 18 := minParents_step_bound hm171 (by omega) (by omega)
  have hm250 : minParents 6 250 ≤ 19 := minParents_step_bound hm207 (by omega) (by omega)
  have hm302 : minParents 6 302 ≤ 20 := minParents_step_bound hm250 (by omega) (by omega)
  have hm364 : minParents 6 364 ≤ 21 := minParents_step_bound hm302 (by omega) (by omega)
  have hm438 : minParents 6 438 ≤ 22 := minParents_step_bound hm364 (by omega) (by omega)
  have hm527 : minParents 6 527 ≤ 23 := minParents_step_bound hm438 (by omega) (by omega)
  have hm634 : minParents 6 634 ≤ 24 := minParents_step_bound hm527 (by omega) (by omega)
  have hm762 : minParents 6 762 ≤ 25 := minParents_step_bound hm634 (by omega) (by omega)
  have hm916 : minParents 6 916 ≤ 26 := minParents_step_bound hm762 (by omega) (by omega)
  have hm1101 : minParents 6 1101 ≤ 27 := minParents_step_bound hm916 (by omega) (by omega)
  have hm1323 : minParents 6 1323 ≤ 28 := minParents_step_bound hm1101 (by omega) (by omega)
  have hm1589 : minParents 6 1589 ≤ 29 := minParents_step_bound hm1323 (by omega) (by omega)
  have hm1908 : minParents 6 1908 ≤ 30 := minParents_step_bound hm1589 (by omega) (by omega)
  have hm2291 : minParents 6 2291 ≤ 31 := minParents_step_bound hm1908 (by omega) (by omega)
  have hm2751 : minParents 6 2751 ≤ 32 := minParents_step_bound hm2291 (by omega) (by omega)
  exact minParents_step_bound hm2751 (by omega) (by omega)

/-- `q = 6` immediate floor from `degree_k_fold_lower`: `3966 ≤ s` (120× over `2^5 + 1 = 33`). -/
theorem shared_parent_q6_ge_3966 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 6) (reg : OutEq s D V)
    (order : V.card = 6 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 6 t) :
    3966 ≤ s := by
  by_contra! hle
  have hm2 : minParents 6 2 ≤ 1 := by simp [minParents]
  have hm3965 : minParents 6 3965 ≤ 34 := minParents_step_bound mp6_3303 (by omega) (by omega)
  have h5 : (minParents 6)^[5] 3965 ≤ 1 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    have s1 := (minParents_mono hm3965).trans mp6_34
    have s2 := (minParents_mono s1).trans mp6_9
    have s3 := (minParents_mono s2).trans mp6_4
    exact (minParents_mono s3).trans hm2
  have hdeg : 1 < (minParents 6)^[5] s := degree_k_fold_lower (by omega : 2 ≤ 6) hs free reg order lower
  have hmono := iter_minParents_mono (q := 6) (d := 5) (by omega : s ≤ 3965)
  omega

/-- All-`q` Szekeres–Erdős power-domination upgrade: replaces `2^(q / 2)` by any `t`
compressing to `≤ 1` in `q / 2` steps of `minParents q`. -/
theorem power_domination_k_fold {D : CH.Digraph} {V : Finset ℕ} {q s t : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t', 0 < t' → t' < s → NoHost q t')
    (ht_pos : 0 < t) (ht_lt : t < V.card) (ht_comp : (minParents q)^[q / 2] t ≤ 1) :
    (t + 2) * 2 ^ (t - 1) ≤ q * (s - 1) + 3 := by
  classical
  let k := q / 2
  let H : CH.Digraph := fun a b => decide (Walk D V a b k)
  have hdom : (t + 2) * 2 ^ (t - 1) ≤ V.card + 1 := by
    apply domination_order (D := H) t ht_pos
    · intro a _ b _ e f
      have ab : Walk D V a b k := of_decide_eq_true e
      have ba : Walk D V b a k := of_decide_eq_true f
      exact free a (k + k) (by omega) (by omega) (ab.append ba)
    · intro S hSV hSt
      have hsmall : (minParents q)^[k] S.card ≤ 1 :=
        (iter_minParents_mono hSt).trans ht_comp
      obtain ⟨w, hwV, hwalk⟩ :=
        multi_step_ancestor hq hs free reg order lower k hSV (lt_of_le_of_lt hSt ht_lt) hsmall
      exact ⟨w, hwV, fun u hu => decide_eq_true (hwalk u hu)⟩
  omega

/-- All-`q` common-in-head cap: no vertex `w ∈ V` can cover almost all of `inN D V p`,
since otherwise `{w}` plus a greedy cover of the uncovered remainder compresses to a
common ancestor of `inN D V p` in `q - 1` steps. -/
theorem common_in_head_cap {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    {p w : ℕ} (pv : p ∈ V) (wv : w ∈ V) :
    1 < (minParents q)^[q - 2] (1 + minParents q ((inN D V p).card - (outN D (inN D V p) w).card)) := by
  classical
  by_contra! hsmall
  set A := inN D V p
  set S := A \ outN D A w
  have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
  have hpnot : p ∉ A := fun h => loopfree free (by omega) pv (mem_inN.mp h).2
  have hAlt : A.card < V.card := by
    have her : A ⊆ V.erase p := fun z hz => mem_erase.mpr ⟨fun h => hpnot (h ▸ hz), hAV hz⟩
    have hc := card_le_card her
    rw [card_erase_of_mem pv] at hc
    have hVpos : 0 < V.card := by omega
    omega
  have hScard : S.card = A.card - (outN D A w).card := card_sdiff_of_subset outN_subset
  have hSsub : S ⊆ V := sdiff_subset.trans hAV
  have hSlt : S.card < V.card := lt_of_le_of_lt (card_le_card sdiff_subset) hAlt
  obtain ⟨P, hPV, hPcard, hPcov⟩ := greedy_parent_cover (by omega) hs free reg order lower hSsub hSlt
  set Q := insert w P
  have hQV : Q ⊆ V := insert_subset wv hPV
  have hQcard : Q.card ≤ 1 + minParents q S.card := by
    have hins : Q.card ≤ P.card + 1 := card_insert_le w P
    omega
  have hV5 : 5 ≤ V.card := by
    have hmul : 3 * 1 ≤ q * (s - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hQlt : Q.card < V.card := by
    by_cases hS2 : 2 ≤ S.card
    · have hpred := minParents_le_pred (q := q) hS2
      omega
    · have hS1 : minParents q S.card ≤ 1 := by
        have h1 : minParents q S.card ≤ minParents q 1 := minParents_mono (by omega)
        simp only [minParents] at h1
        exact h1
      omega
  have hQsmall : (minParents q)^[q - 2] Q.card ≤ 1 := by
    rw [← hScard] at hsmall
    exact (iter_minParents_mono hQcard).trans hsmall
  obtain ⟨r, hrV, hrwalk⟩ :=
    multi_step_ancestor (by omega) hs free reg order lower (q - 2) hQV hQlt hQsmall
  obtain ⟨a, haV, hap, har⟩ := pair_cover_of_k_fold (by omega) hs free reg order lower pv hrV
  have haA : a ∈ A := mem_inN.mpr ⟨haV, hap⟩
  have hwalk_ra : Walk D V r a (q - 2 + 1) := by
    by_cases hwa : a ∈ outN D A w
    · exact (hrwalk w (mem_insert_self w P)).snoc haV (mem_outN.mp hwa).2
    · obtain ⟨u, huP, hua⟩ := hPcov a (mem_sdiff.mpr ⟨haA, hwa⟩)
      exact (hrwalk u (mem_insert_of_mem huP)).snoc haV hua
  have hcyc : Walk D V r r (q - 2 + 1 + 1) := hwalk_ra.snoc hrV har
  exact free r (q - 2 + 1 + 1) (by omega) (by omega) hcyc

/-- `q = 3` head cap: every `w ∈ V` misses at least `3` vertices of `inN D V p`. -/
theorem q3_in_head_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 3 t)
    {p w : ℕ} (pv : p ∈ V) (wv : w ∈ V) :
    (outN D (inN D V p) w).card + 3 ≤ (inN D V p).card := by
  have hcap := common_in_head_cap (by omega : 3 ≤ 3) hs free reg order lower pv wv
  change 1 < minParents 3 (1 + minParents 3 ((inN D V p).card - (outN D (inN D V p) w).card)) at hcap
  have hsub : (outN D (inN D V p) w).card ≤ (inN D V p).card := card_le_card outN_subset
  by_contra! hlt
  have hr : (inN D V p).card - (outN D (inN D V p) w).card ≤ 2 := by omega
  have hmp1 : minParents 3 ((inN D V p).card - (outN D (inN D V p) w).card) ≤ 1 :=
    (minParents_mono hr).trans (by simp [minParents])
  have hmp2 : minParents 3 (1 + minParents 3 ((inN D V p).card - (outN D (inN D V p) w).card)) ≤ 1 :=
    (minParents_mono (by omega : 1 + minParents 3 _ ≤ 2)).trans (by simp [minParents])
  omega

/-- `q = 4` head cap: every `w ∈ V` misses at least `8` vertices of `inN D V p`. -/
theorem q4_in_head_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 4 t)
    {p w : ℕ} (pv : p ∈ V) (wv : w ∈ V) :
    (outN D (inN D V p) w).card + 8 ≤ (inN D V p).card := by
  have hcap : 1 < (minParents 4)^[2] (1 + minParents 4 ((inN D V p).card - (outN D (inN D V p) w).card)) :=
    common_in_head_cap (by omega : 3 ≤ 4) hs free reg order lower pv wv
  have hsub : (outN D (inN D V p) w).card ≤ (inN D V p).card := card_le_card outN_subset
  by_contra! hlt
  have hr : (inN D V p).card - (outN D (inN D V p) w).card ≤ 7 := by omega
  have hm2 : minParents 4 2 ≤ 1 := by simp [minParents]
  have hm4 : minParents 4 4 ≤ 2 := minParents_step_bound hm2 (by omega) (by omega)
  have hm7 : minParents 4 7 ≤ 3 := minParents_step_bound hm4 (by omega) (by omega)
  have hmp1 : minParents 4 ((inN D V p).card - (outN D (inN D V p) w).card) ≤ 3 :=
    (minParents_mono hr).trans hm7
  have hmp2 : (minParents 4)^[2] (1 + minParents 4 ((inN D V p).card - (outN D (inN D V p) w).card)) ≤ 1 := by
    have hle4 : 1 + minParents 4 ((inN D V p).card - (outN D (inN D V p) w).card) ≤ 4 := by omega
    have hit := iter_minParents_mono (q := 4) (d := 2) hle4
    have h4 : (minParents 4)^[2] 4 ≤ 1 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      exact (minParents_mono hm4).trans hm2
    exact hit.trans h4
  omega

/-- `q = 5` head cap: every `w ∈ V` misses at least `44` vertices of `inN D V p`. -/
theorem q5_in_head_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 5) (reg : OutEq s D V)
    (order : V.card = 5 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 5 t)
    {p w : ℕ} (pv : p ∈ V) (wv : w ∈ V) :
    (outN D (inN D V p) w).card + 44 ≤ (inN D V p).card := by
  have hcap : 1 < (minParents 5)^[3] (1 + minParents 5 ((inN D V p).card - (outN D (inN D V p) w).card)) :=
    common_in_head_cap (by omega : 3 ≤ 5) hs free reg order lower pv wv
  have hsub : (outN D (inN D V p) w).card ≤ (inN D V p).card := card_le_card outN_subset
  by_contra! hlt
  have hr : (inN D V p).card - (outN D (inN D V p) w).card ≤ 43 := by omega
  have hm2 : minParents 5 2 ≤ 1 := by simp [minParents]
  have hmp1 : minParents 5 ((inN D V p).card - (outN D (inN D V p) w).card) ≤ 9 :=
    (minParents_mono hr).trans mp5_43
  have hmp2 : (minParents 5)^[3] (1 + minParents 5 ((inN D V p).card - (outN D (inN D V p) w).card)) ≤ 1 := by
    have hle10 : 1 + minParents 5 ((inN D V p).card - (outN D (inN D V p) w).card) ≤ 10 := by omega
    have hit := iter_minParents_mono (q := 5) (d := 3) hle10
    have h10 : (minParents 5)^[3] 10 ≤ 1 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      exact (minParents_mono ((minParents_mono mp5_10).trans mp5_4)).trans hm2
    exact hit.trans h10
  omega

/-- `q = 6` head cap: every `w ∈ V` misses at least `3304` vertices of `inN D V p`. -/
theorem q6_in_head_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 6) (reg : OutEq s D V)
    (order : V.card = 6 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 6 t)
    {p w : ℕ} (pv : p ∈ V) (wv : w ∈ V) :
    (outN D (inN D V p) w).card + 3304 ≤ (inN D V p).card := by
  have hcap : 1 < (minParents 6)^[4] (1 + minParents 6 ((inN D V p).card - (outN D (inN D V p) w).card)) :=
    common_in_head_cap (by omega : 3 ≤ 6) hs free reg order lower pv wv
  have hsub : (outN D (inN D V p) w).card ≤ (inN D V p).card := card_le_card outN_subset
  by_contra! hlt
  have hr : (inN D V p).card - (outN D (inN D V p) w).card ≤ 3303 := by omega
  have hm2 : minParents 6 2 ≤ 1 := by simp [minParents]
  have hmp1 : minParents 6 ((inN D V p).card - (outN D (inN D V p) w).card) ≤ 33 :=
    (minParents_mono hr).trans mp6_3303
  have hmp2 : (minParents 6)^[4] (1 + minParents 6 ((inN D V p).card - (outN D (inN D V p) w).card)) ≤ 1 := by
    have hle34 : 1 + minParents 6 ((inN D V p).card - (outN D (inN D V p) w).card) ≤ 34 := by omega
    have hit := iter_minParents_mono (q := 6) (d := 4) hle34
    have h34 : (minParents 6)^[4] 34 ≤ 1 := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
      have s1 := (minParents_mono mp6_34).trans mp6_9
      have s2 := (minParents_mono s1).trans mp6_4
      exact (minParents_mono s2).trans hm2
    exact hit.trans h34
  omega

/-! ### Section 4: Orientation edge bound, shortest-cycle savings, and Global Jensen (`q = 3, 4, 5, 6`) -/

private theorem fwd_card_eq_sum_in {D : CH.Digraph} {A : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D A q) :
    (A.offDiag.filter (fun e => D e.1 e.2 = true)).card = ∑ u ∈ A, (inN D A u).card := by
  classical
  have heq : A.offDiag.filter (fun e => D e.1 e.2 = true) =
      (A ×ˢ A).filter (fun e => D e.1 e.2 = true) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_product]
    refine ⟨fun ⟨⟨hx, hy, _⟩, hxy⟩ => ⟨⟨hx, hy⟩, hxy⟩, fun ⟨⟨hx, hy⟩, hxy⟩ => ?_⟩
    refine ⟨⟨hx, hy, ?_⟩, hxy⟩
    rintro rfl
    exact loopfree free hq hx hxy
  rw [heq, Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [inN, Finset.card_filter]

private theorem bwd_card_eq_sum_in {D : CH.Digraph} {A : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D A q) :
    (A.offDiag.filter (fun e => D e.2 e.1 = true)).card = ∑ u ∈ A, (inN D A u).card := by
  classical
  have heq : A.offDiag.filter (fun e => D e.2 e.1 = true) =
      (A ×ˢ A).filter (fun e => D e.2 e.1 = true) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_product]
    refine ⟨fun ⟨⟨hx, hy, _⟩, hyx⟩ => ⟨⟨hx, hy⟩, hyx⟩, fun ⟨⟨hx, hy⟩, hyx⟩ => ?_⟩
    refine ⟨⟨hx, hy, ?_⟩, hyx⟩
    rintro rfl
    exact loopfree free hq hx hyx
  rw [heq, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [inN, Finset.card_filter]

/-- Any `2`-free induced digraph on `A` has at most `|A| * (|A| - 1) / 2` arcs. -/
theorem oriented_double_edges_le {D : CH.Digraph} {A : Finset ℕ} (free : QFree D A 2) :
    2 * (∑ u ∈ A, (inN D A u).card) ≤ A.card * (A.card - 1) := by
  classical
  set fwd := A.offDiag.filter (fun e => D e.1 e.2 = true)
  set bwd := A.offDiag.filter (fun e => D e.2 e.1 = true)
  have hdisj : Disjoint fwd bwd := by
    rw [disjoint_left]
    intro e he1 he2
    have hmem := mem_offDiag.mp (mem_filter.mp he1).1
    exact digonfree free le_rfl hmem.1 hmem.2.1 (mem_filter.mp he1).2 (mem_filter.mp he2).2
  have hsub : fwd ∪ bwd ⊆ A.offDiag := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, fwd_card_eq_sum_in (by omega) free,
      bwd_card_eq_sum_in (by omega) free, offDiag_card] at hcard
  have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- Every nonempty `3`-free vertex set `A` with minimum internal in-degree `≥ 1` contains a
shortest cycle of length `L ≥ 4` whose two diagonals `{c₀, c₂}` and `{c₁, c₃}` are missing in
both directions, saving at least `4` ordered off-diagonal pairs. -/
theorem shortest_cycle_nonadj_savings {D : CH.Digraph} {A : Finset ℕ}
    (free : QFree D A 3) (hne : A.Nonempty) (hmin : ∀ u ∈ A, 1 ≤ (inN D A u).card) :
    2 * (∑ u ∈ A, (inN D A u).card) + 4 ≤ A.card * (A.card - 1) := by
  classical
  -- Step 1: Extract a positive closed walk in `D[A]` via `exists_sink` on the reversed digraph.
  let E : CH.Digraph := fun x y => D y x
  have hex : ∃ L, 1 ≤ L ∧ ∃ v ∈ A, Walk D A v v L := by
    have hnot : ¬ QFree E A A.card := by
      intro hfreeE
      obtain ⟨t, htA, htsink⟩ := exists_sink hfreeE hne le_rfl
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (inN D A t).card by have := hmin t htA; omega)
      exact htsink z (mem_inN.mp hz).1 (mem_inN.mp hz).2
    unfold QFree at hnot
    push Not at hnot
    obtain ⟨v, m, hm1, _, w⟩ := hnot
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨_, _, hvA, _⟩ := w.unsnoc
    exact ⟨m' + 1, hm1, v, hvA, w.reverse_of_mem hvA⟩
  -- Step 2: Take a shortest closed walk of length `L ≥ 4` and inspect its first four vertices.
  let L := Nat.find hex
  have hL_spec : 1 ≤ L ∧ ∃ v ∈ A, Walk D A v v L := Nat.find_spec hex
  have hL_min : ∀ m, m < L → ¬ (1 ≤ m ∧ ∃ v ∈ A, Walk D A v v m) :=
    fun m hm => Nat.find_min hex hm
  obtain ⟨v, hvA, w⟩ := hL_spec.2
  have hL4 : 4 ≤ L := by
    by_contra! hle
    exact free v L hL_spec.1 (by omega) w
  obtain ⟨f, hf0, hfL, hfe⟩ := w.toFun
  have hmem : ∀ i, i ≤ L → f i ∈ A := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rwa [hf0]
    · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using (hfe (i - 1) (by omega)).1
  have hne_idx : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j hij hjL heq
    have wc := walk_between hfe hij.le (by omega : j ≤ L)
    rw [← heq] at wc
    exact hL_min (j - i) (by omega) ⟨by omega, f i, hmem i (by omega), wc⟩
  set c0 := f 0
  set c1 := f 1
  set c2 := f 2
  set c3 := f 3
  have hc0 : c0 ∈ A := hmem 0 (by omega)
  have hc1 : c1 ∈ A := hmem 1 (by omega)
  have hc2 : c2 ∈ A := hmem 2 (by omega)
  have hc3 : c3 ∈ A := hmem 3 (by omega)
  have h01 : c0 ≠ c1 := hne_idx 0 1 (by omega) (by omega)
  have h02 : c0 ≠ c2 := hne_idx 0 2 (by omega) (by omega)
  have h03 : c0 ≠ c3 := hne_idx 0 3 (by omega) (by omega)
  have h12 : c1 ≠ c2 := hne_idx 1 2 (by omega) (by omega)
  have h13 : c1 ≠ c3 := hne_idx 1 3 (by omega) (by omega)
  have h23 : c2 ≠ c3 := hne_idx 2 3 (by omega) (by omega)
  have he01 : D c0 c1 = true := (hfe 0 (by omega)).2
  have he12 : D c1 c2 = true := (hfe 1 (by omega)).2
  have he23 : D c2 c3 = true := (hfe 2 (by omega)).2
  have hno20 : D c2 c0 ≠ true := fun h20 =>
    free c0 3 (by omega) le_rfl (.step hc1 he01 (.step hc2 he12 (.step hc0 h20 (.refl c0))))
  have hno31 : D c3 c1 ≠ true := fun h31 =>
    free c1 3 (by omega) le_rfl (.step hc2 he12 (.step hc3 he23 (.step hc1 h31 (.refl c1))))
  have hno02 : D c0 c2 ≠ true := by
    intro h02_arc
    have w2L : Walk D A c2 c0 (L - 2) := by
      have wt := walk_between hfe (by omega : 2 ≤ L) le_rfl
      rwa [hfL, ← hf0] at wt
    exact hL_min (L - 2 + 1) (by omega) ⟨by omega, c0, hc0, Walk.step hc2 h02_arc w2L⟩
  have hno13 : D c1 c3 ≠ true := by
    intro h13_arc
    have w3L : Walk D A c3 c0 (L - 3) := by
      have wt := walk_between hfe (by omega : 3 ≤ L) le_rfl
      rwa [hfL, ← hf0] at wt
    have w31 : Walk D A c3 c1 (L - 3 + 1) := w3L.snoc hc1 he01
    exact hL_min (L - 3 + 1 + 1) (by omega) ⟨by omega, c1, hc1, Walk.step hc3 h13_arc w31⟩
  -- Step 3: Pack `fwd`, `bwd`, and the 4 missing diagonal pairs disjointly into `A.offDiag`.
  set fwd := A.offDiag.filter (fun e => D e.1 e.2 = true)
  set bwd := A.offDiag.filter (fun e => D e.2 e.1 = true)
  set miss : Finset (ℕ × ℕ) := {(c0, c2), (c2, c0), (c1, c3), (c3, c1)}
  have hdisj_fb : Disjoint fwd bwd := by
    rw [disjoint_left]
    intro e he1 he2
    have hmemE := mem_offDiag.mp (mem_filter.mp he1).1
    exact digonfree free (by omega) hmemE.1 hmemE.2.1 (mem_filter.mp he1).2 (mem_filter.mp he2).2
  have hmiss_sub : miss ⊆ A.offDiag := by
    intro e he
    simp only [miss, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_offDiag.mpr ⟨hc0, hc2, h02⟩
    · exact mem_offDiag.mpr ⟨hc2, hc0, h02.symm⟩
    · exact mem_offDiag.mpr ⟨hc1, hc3, h13⟩
    · exact mem_offDiag.mpr ⟨hc3, hc1, h13.symm⟩
  have hdisj_m : Disjoint (fwd ∪ bwd) miss := by
    rw [disjoint_right]
    intro e he hfb
    simp only [miss, mem_insert, mem_singleton] at he
    rcases mem_union.mp hfb with hf | hb
    · have harc := (mem_filter.mp hf).2
      rcases he with rfl | rfl | rfl | rfl
      · exact hno02 harc
      · exact hno20 harc
      · exact hno13 harc
      · exact hno31 harc
    · have harc := (mem_filter.mp hb).2
      rcases he with rfl | rfl | rfl | rfl
      · exact hno20 harc
      · exact hno02 harc
      · exact hno31 harc
      · exact hno13 harc
  have hmiss_card : miss.card = 4 := by
    have hp1 : (c0, c2) ∉ ({(c2, c0), (c1, c3), (c3, c1)} : Finset (ℕ × ℕ)) := by
      simp [h02, h01, h03]
    have hp2 : (c2, c0) ∉ ({(c1, c3), (c3, c1)} : Finset (ℕ × ℕ)) := by
      simp [h12.symm, h23]
    have hp3 : (c1, c3) ≠ (c3, c1) := by simp [h13]
    simp only [miss]
    rw [card_insert_of_notMem hp1, card_insert_of_notMem hp2, card_pair hp3]
  have hsub : (fwd ∪ bwd) ∪ miss ⊆ A.offDiag :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) hmiss_sub
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj_m, card_union_of_disjoint hdisj_fb,
      fwd_card_eq_sum_in (by omega) free, bwd_card_eq_sum_in (by omega) free,
      hmiss_card, offDiag_card] at hcard
  have hmul : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- Double-counting identity on any `s`-out-regular carrier:
`∑ p ∈ V, ∑ u ∈ inN D V p, (inN D V u).card = s * (s * V.card)`. -/
private theorem sum_in_in_eq {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} (reg : OutEq s D V) :
    ∑ p ∈ V, ∑ u ∈ inN D V p, (inN D V u).card = s * (s * V.card) := by
  classical
  have h1 : ∀ p ∈ V, ∑ u ∈ inN D V p, (inN D V u).card =
      ∑ u ∈ V, if D u p = true then (inN D V u).card else 0 := by
    intro p _
    rw [inN, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ u ∈ V, (∑ p ∈ V, if D u p = true then (inN D V u).card else 0) =
      s * (inN D V u).card := by
    intro u hu
    rw [← Finset.sum_filter, ← outN, Finset.sum_const, smul_eq_mul, reg u hu]
  have hio : ∑ u ∈ V, (inN D V u).card = ∑ u ∈ V, (outN D V u).card :=
    (Compose.ThinRigid.sum_out_eq_sum_in D V).symm
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, hio]
  rw [Finset.sum_congr rfl (fun u hu => reg u hu), Finset.sum_const, smul_eq_mul,
      Nat.mul_comm V.card s]

private theorem sum_in_eq {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} (reg : OutEq s D V) :
    ∑ p ∈ V, (inN D V p).card = s * V.card := by
  have hio : ∑ p ∈ V, (inN D V p).card = ∑ u ∈ V, (outN D V u).card :=
    (Compose.ThinRigid.sum_out_eq_sum_in D V).symm
  rw [hio,
      Finset.sum_congr rfl (fun u hu => reg u hu), Finset.sum_const, smul_eq_mul,
      Nat.mul_comm V.card s]

/-- **Factor 3a `q = 3` Global Jensen Kill (`s = 2..10`)**:
On `|V| = 3 * (s - 1) + 2` with `OutEq s D V`, `QFree D V 3`, and `∀ 0 < t < s, NoHost 3 t`,
necessarily `11 ≤ s` (eliminating the first open CH degree `s = 10, n = 29` on Factor 3a). -/
theorem shared_parent_q3_gt_ten {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 3 t) :
    11 ≤ s := by
  classical
  have hs6 : 6 ≤ s := shared_parent_q3_ge_six hs free reg order lower
  have hlocal : ∀ p ∈ V,
      2 * (∑ u ∈ inN D V p, ((inN D V u).card : ℤ)) ≤
        (2 * (s : ℤ) + 1) * ((inN D V p).card : ℤ) + ((s : ℤ) ^ 2 - 12 * (s : ℤ) + 8) := by
    intro p pv
    set A := inN D V p
    set O := outN D V p
    set R := V \ insert p (O ∪ A)
    have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
    have hOV : O ⊆ V := outN_subset
    have hpO : p ∉ O := fun h => loopfree free (by omega) pv (mem_outN.mp h).2
    have hpA : p ∉ A := fun h => loopfree free (by omega) pv (mem_inN.mp h).2
    have hdisjOA : Disjoint O A := by
      rw [disjoint_left]
      intro x hxO hxA
      exact digonfree free (by omega) pv (hOV hxO) (mem_outN.mp hxO).2 (mem_inN.mp hxA).2
    have hBsub : insert p (O ∪ A) ⊆ V := insert_subset pv (union_subset hOV hAV)
    have hBcard : (insert p (O ∪ A)).card = 1 + s + A.card := by
      rw [card_insert_of_notMem (by simp [hpO, hpA]), card_union_of_disjoint hdisjOA, reg p pv]
      omega
    have hB_le : 1 + s + A.card ≤ V.card := by
      rw [← hBcard]
      exact card_le_card hBsub
    have hRcard : R.card = 2 * s - 2 - A.card := by
      rw [card_sdiff_of_subset hBsub, hBcard]
      omega
    have hA_le : A.card ≤ 2 * s - 2 := by omega
    have hA3 : 3 ≤ A.card := by
      have hcap : (outN D A p).card + 3 ≤ A.card := q3_in_head_cap hs free reg order lower pv pv
      omega
    have hdisjAR : Disjoint A R := by
      rw [disjoint_right]
      intro x hxR hxA
      exact (mem_sdiff.mp hxR).2 (mem_insert_of_mem (mem_union_right O hxA))
    have hin_split : ∀ u ∈ A, (inN D V u).card = (inN D A u).card + (inN D R u).card := by
      intro u huA
      have huV : u ∈ V := hAV huA
      have hup : D u p = true := (mem_inN.mp huA).2
      have heq : inN D V u = inN D A u ∪ inN D R u := by
        ext x
        simp only [mem_union, mem_inN]
        constructor
        · rintro ⟨hxV, hxu⟩
          by_cases hxA : x ∈ A
          · exact Or.inl ⟨hxA, hxu⟩
          · refine Or.inr ⟨mem_sdiff.mpr ⟨hxV, ?_⟩, hxu⟩
            intro hmem
            rcases mem_insert.mp hmem with rfl | hxOA
            · exact digonfree free (by omega) pv huV hxu hup
            · rcases mem_union.mp hxOA with hxO | hxA'
              · exact free p 3 (by omega) le_rfl
                  (.step hxV (mem_outN.mp hxO).2 (.step huV hxu (.step pv hup (.refl p))))
              · exact hxA hxA'
        · rintro (⟨hxA, hxu⟩ | ⟨hxR, hxu⟩)
          · exact ⟨hAV hxA, hxu⟩
          · exact ⟨(mem_sdiff.mp hxR).1, hxu⟩
      have hdisj_in : Disjoint (inN D A u) (inN D R u) := Finset.disjoint_filter_filter hdisjAR
      rw [heq, card_union_of_disjoint hdisj_in]
    have hsum_split : ∑ u ∈ A, (inN D V u).card =
        (∑ u ∈ A, (inN D A u).card) + (∑ u ∈ A, (inN D R u).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hin_split
    have hcross_eq : ∑ u ∈ A, (inN D R u).card = ∑ w ∈ R, (outN D A w).card := by
      simpa only [inN, outN] using BR45.dcount A R (fun u w => D w u = true)
    have hcross_le : ∑ w ∈ R, (outN D A w).card ≤ R.card * (A.card - 3) := by
      have hterm : ∀ w ∈ R, (outN D A w).card ≤ A.card - 3 := by
        intro w hwR
        have hcap : (outN D A w).card + 3 ≤ A.card := q3_in_head_cap hs free reg order lower pv (mem_sdiff.mp hwR).1
        omega
      calc ∑ w ∈ R, (outN D A w).card ≤ ∑ _w ∈ R, (A.card - 3) := Finset.sum_le_sum hterm
        _ = R.card * (A.card - 3) := BR45.sum_const' R (A.card - 3)
    have hmin_in : ∀ u ∈ A, 1 ≤ (inN D A u).card := by
      intro u huA
      obtain ⟨w, hwV, hwu, hwp⟩ :=
        pair_cover_of_k_fold (by omega : 2 ≤ 3) hs free reg order lower (hAV huA) pv
      exact card_pos.mpr ⟨w, mem_inN.mpr ⟨mem_inN.mpr ⟨hwV, hwp⟩, hwu⟩⟩
    have hinner := shortest_cycle_nonadj_savings (free.mono_set hAV) (card_pos.mp (by omega)) hmin_in
    have hnat : 2 * (∑ u ∈ A, (inN D V u).card) + 4 ≤
        A.card * (A.card - 1) + 2 * (R.card * (A.card - 3)) := by
      omega
    have hZ : ((2 * (∑ u ∈ A, (inN D V u).card) + 4 : ℕ) : ℤ) ≤
        ((A.card * (A.card - 1) + 2 * (R.card * (A.card - 3)) : ℕ) : ℤ) :=
      Nat.cast_le.mpr hnat
    have hd1 : ((A.card - 1 : ℕ) : ℤ) = (A.card : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ A.card)]; norm_num
    have hd3 : ((A.card - 3 : ℕ) : ℤ) = (A.card : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ A.card)]; norm_num
    have hRz : (R.card : ℤ) = 2 * (s : ℤ) - 2 - (A.card : ℤ) := by
      rw [hRcard, Nat.cast_sub hA_le, Nat.cast_sub (by omega : 2 ≤ 2 * s)]
      push_cast
      ring
    push_cast at hZ
    rw [hd1, hd3, hRz] at hZ
    have hsq : 0 ≤ ((A.card : ℤ) - (s : ℤ)) ^ 2 := sq_nonneg _
    have hid :
        (A.card : ℤ) * ((A.card : ℤ) - 1) +
          2 * ((2 * (s : ℤ) - 2 - (A.card : ℤ)) * ((A.card : ℤ) - 3)) - 4 =
        -((A.card : ℤ) - (s : ℤ)) ^ 2 +
          (2 * (s : ℤ) + 1) * (A.card : ℤ) + ((s : ℤ) ^ 2 - 12 * (s : ℤ) + 8) := by ring
    linarith
  -- Sum `hlocal` over all `p ∈ V`.
  have hsum := Finset.sum_le_sum hlocal
  have hlhs : ∑ p ∈ V, 2 * (∑ u ∈ inN D V p, ((inN D V u).card : ℤ)) =
      2 * ((s : ℤ) * ((s : ℤ) * (V.card : ℤ))) := by
    rw [← Finset.mul_sum]
    have hcast : ∑ p ∈ V, ∑ u ∈ inN D V p, ((inN D V u).card : ℤ) =
        ((∑ p ∈ V, ∑ u ∈ inN D V p, (inN D V u).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, sum_in_in_eq reg]
    push_cast; rfl
  have hrhs : ∑ p ∈ V, ((2 * (s : ℤ) + 1) * ((inN D V p).card : ℤ) +
        ((s : ℤ) ^ 2 - 12 * (s : ℤ) + 8)) =
      (2 * (s : ℤ) + 1) * ((s : ℤ) * (V.card : ℤ)) +
        (V.card : ℤ) * ((s : ℤ) ^ 2 - 12 * (s : ℤ) + 8) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcast : ∑ p ∈ V, ((inN D V p).card : ℤ) = ((∑ p ∈ V, (inN D V p).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, sum_in_eq reg]
    push_cast; ring
  rw [hlhs, hrhs] at hsum
  have hVpos : (0 : ℤ) < (V.card : ℤ) := by exact_mod_cast (by omega : 0 < V.card)
  have hfac : 0 ≤ (V.card : ℤ) * ((s : ℤ) ^ 2 - 11 * (s : ℤ) + 8) := by
    have hdiff : (V.card : ℤ) * ((s : ℤ) ^ 2 - 11 * (s : ℤ) + 8) =
        ((2 * (s : ℤ) + 1) * ((s : ℤ) * (V.card : ℤ)) +
          (V.card : ℤ) * ((s : ℤ) ^ 2 - 12 * (s : ℤ) + 8)) -
        2 * ((s : ℤ) * ((s : ℤ) * (V.card : ℤ))) := by ring
    linarith
  have hpoly : 0 ≤ (s : ℤ) ^ 2 - 11 * (s : ℤ) + 8 :=
    nonneg_of_mul_nonneg_right hfac hVpos
  by_contra! hs10
  have hs10z : (s : ℤ) ≤ 10 := by omega
  have hprod : 0 ≤ ((s : ℤ) - 6) * (10 - (s : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have hid2 : (s : ℤ) ^ 2 - 11 * (s : ℤ) + 8 =
      -(((s : ℤ) - 6) * (10 - (s : ℤ))) + (5 * (s : ℤ) - 52) := by ring
  linarith

/-- All-`q` ball-growth linear step from `NoHost q t` on `(ball D V p r).erase p`:
for `1 ≤ r ≤ q - 3`, `q * |B'_{r+1}| ≥ (q - 1) * |B'_r| + q * s + 1`. -/
theorem ball_growth_linear_step {D : CH.Digraph} {V : Finset ℕ} {q s r p : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (pv : p ∈ V) (hr1 : 1 ≤ r) (hrq : r ≤ q - 3) :
    (q - 1) * ((ball D V p r).erase p).card + q * s + 1 ≤
      q * ((ball D V p (r + 1)).erase p).card := by
  classical
  set Br := (ball D V p r).erase p
  set Br1 := (ball D V p (r + 1)).erase p
  have hBrV : Br ⊆ V := fun z hz => (mem_ball.mp (mem_erase.mp hz).2).1
  have hOsub : outN D V p ⊆ Br := by
    intro y hy
    have hyV := (mem_outN.mp hy).1
    have hpy := (mem_outN.mp hy).2
    have hne : y ≠ p := fun h => loopfree free (by omega) pv (h ▸ hpy)
    exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨hyV, 1, hr1, .step hyV hpy (.refl y)⟩⟩
  have hBr_ge_s : s ≤ Br.card := by
    rw [← reg p pv]
    exact card_le_card hOsub
  have hBr_ne : Br.Nonempty := card_pos.mp (by omega)
  -- `Br` is disjoint from `{p}` and `inN D V p` (nonempty by `pair_cover_of_k_fold`), so `|Br| ≤ q*(s-1)`.
  have hBr_le_qs1 : Br.card ≤ q * (s - 1) := by
    obtain ⟨u, huV, hup, _⟩ := pair_cover_of_k_fold (by omega) hs free reg order lower pv pv
    have hup_ne : u ≠ p := fun h => loopfree free (by omega) pv (h ▸ hup)
    have hu_not : u ∉ Br := by
      intro huBr
      obtain ⟨_, j, hj, w⟩ := mem_ball.mp (mem_erase.mp huBr).2
      exact free p (j + 1) (by omega) (by omega) (w.snoc pv hup)
    have hsub : Br ⊆ (V.erase p).erase u := by
      intro z hz
      exact mem_erase.mpr ⟨fun h => hu_not (h ▸ hz), mem_erase.mpr ⟨(mem_erase.mp hz).1, hBrV hz⟩⟩
    have hc := card_le_card hsub
    have hu_er : u ∈ V.erase p := mem_erase.mpr ⟨hup_ne, huV⟩
    rw [card_erase_of_mem hu_er, card_erase_of_mem pv, order] at hc
    omega
  set d := (Br.card - 1) / q
  set t := d + 1
  have hd0 : 0 ≤ d := Nat.zero_le _
  have hdiv : q * d + (Br.card - 1) % q = Br.card - 1 := Nat.div_add_mod (Br.card - 1) q
  have hmod : (Br.card - 1) % q < q := Nat.mod_lt (Br.card - 1) (by omega)
  have ht_lt : t < s := by
    by_contra! hge
    have hmul : q * (s - 1) ≤ q * d := Nat.mul_le_mul_left q (by omega)
    omega
  have hBr_le_qt : Br.card ≤ q * t := by
    rw [show q * t = q * d + q by rw [Nat.mul_add, Nat.mul_one]]
    omega
  have hno := lower t (by omega) ht_lt D Br hBr_ne hBr_le_qt (free.mono_set hBrV)
  push Not at hno
  obtain ⟨z, hzBr, hzdeg⟩ := hno
  have hzV : z ∈ V := hBrV hzBr
  obtain ⟨_, jz, hjz, wz⟩ := mem_ball.mp (mem_erase.mp hzBr).2
  have hp_not_z : p ∉ outN D V z := by
    intro hpz
    exact free p (jz + 1) (by omega) (by omega) (wz.snoc pv (mem_outN.mp hpz).2)
  have hsub_u : Br ∪ outN D V z ⊆ Br1 := by
    intro y hy
    rcases mem_union.mp hy with hyBr | hyz
    · obtain ⟨hne, hyb⟩ := mem_erase.mp hyBr
      obtain ⟨hyV, jy, hjy, wy⟩ := mem_ball.mp hyb
      exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨hyV, jy, by omega, wy⟩⟩
    · have hyV := (mem_outN.mp hyz).1
      have hzy := (mem_outN.mp hyz).2
      have hne : y ≠ p := fun h => hp_not_z (h ▸ hyz)
      exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨hyV, jz + 1, by omega, wz.snoc hyV hzy⟩⟩
  have hinter : Br ∩ outN D V z = outN D Br z := by
    ext y
    simp only [mem_inter, mem_outN]
    exact ⟨fun ⟨hyBr, _, hzy⟩ => ⟨hyBr, hzy⟩, fun ⟨hyBr, hzy⟩ => ⟨hyBr, hBrV hyBr, hzy⟩⟩
  have hcard_u := card_le_card hsub_u
  have hinc := card_union_add_card_inter Br (outN D V z)
  rw [hinter, reg z hzV] at hinc
  have hstep_nat : Br.card + s ≤ Br1.card + d := by omega
  have hmul_step : q * (Br.card + s) ≤ q * (Br1.card + d) := Nat.mul_le_mul_left q hstep_nat
  have hq_split : q * Br.card = (q - 1) * Br.card + Br.card := by
    have hmul := Nat.add_mul (q - 1) 1 Br.card
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.one_mul] at hmul
  rw [Nat.mul_add, Nat.mul_add] at hmul_step
  omega

/-- Exact radius-1 ball size: `((ball D V p 1).erase p).card = s`. -/
private theorem ball_one_erase_card {D : CH.Digraph} {V : Finset ℕ} {q s p : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (reg : OutEq s D V) (pv : p ∈ V) :
    ((ball D V p 1).erase p).card = s := by
  have heq : (ball D V p 1).erase p = outN D V p := by
    ext z
    simp only [mem_erase, mem_ball_one pv]
    constructor
    · rintro ⟨hne, rfl | hz⟩
      · exact absurd rfl hne
      · exact hz
    · intro hz
      exact ⟨fun h => loopfree free hq pv (h ▸ (mem_outN.mp hz).2), Or.inr hz⟩
  rw [heq, reg p pv]

/-- **Unified All-`q` Scaled Global Jensen Inequality**:
Given a head-cap `K ≥ 1` and a scaled complement bound `Q * (V.card - |ball p (q-2)|) ≤ Mnum`
(`Q > 0`), summing the local Jensen quadratic bound over all `p ∈ V` yields
`0 ≤ (2 * Mnum + Q * (2 * K - 1 - 3 * s)) * s - 2 * K * Mnum`. -/
theorem global_jensen_scaled {D : CH.Digraph} {V : Finset ℕ} {q s K Q Mnum : ℕ}
    (hq : 3 ≤ q) (_hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2)
    (hK1 : 1 ≤ K) (hQ : 0 < Q)
    (hM : ∀ p ∈ V, Q * (V.card - (ball D V p (q - 2)).card) ≤ Mnum)
    (hcap : ∀ p ∈ V, ∀ w ∈ V, (outN D (inN D V p) w).card + K ≤ (inN D V p).card) :
    0 ≤ (2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 3 * (s : ℤ))) * (s : ℤ) -
      2 * (K : ℤ) * (Mnum : ℤ) := by
  classical
  have hlocal : ∀ p ∈ V,
      2 * (Q : ℤ) * (∑ u ∈ inN D V p, ((inN D V u).card : ℤ)) ≤
        (2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 2 * (s : ℤ))) * ((inN D V p).card : ℤ) +
          ((Q : ℤ) * (s : ℤ) ^ 2 - 2 * (K : ℤ) * (Mnum : ℤ)) := by
    intro p pv
    set A := inN D V p
    set B := ball D V p (q - 2)
    set R := V \ (B ∪ A)
    have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
    have hBV : B ⊆ V := fun _ h => (mem_ball.mp h).1
    have hdisjBA : Disjoint B A := by
      rw [disjoint_left]
      intro u huB huA
      obtain ⟨_, j, hj, w⟩ := mem_ball.mp huB
      exact free p (j + 1) (by omega) (by omega) (w.snoc pv (mem_inN.mp huA).2)
    have hnoBA : ∀ x ∈ B, ∀ u ∈ A, D x u ≠ true := by
      intro x hxB u huA hxu
      obtain ⟨_, j, hj, w⟩ := mem_ball.mp hxB
      exact free p (j + 2) (by omega) (by omega)
        ((w.snoc (hAV huA) hxu).snoc pv (mem_inN.mp huA).2)
    have hBA_le : B.card + A.card ≤ V.card := by
      rw [← card_union_of_disjoint hdisjBA]
      exact card_le_card (union_subset hBV hAV)
    have hRcard : R.card = V.card - B.card - A.card := by
      rw [card_sdiff_of_subset (union_subset hBV hAV), card_union_of_disjoint hdisjBA]
      omega
    have hMp := hM p pv
    have hQA_le : Q * A.card ≤ Mnum :=
      (Nat.mul_le_mul_left Q (by omega : A.card ≤ V.card - B.card)).trans hMp
    have hQR_le : Q * R.card ≤ Mnum - Q * A.card := by
      have hsub : Q * R.card = Q * (V.card - B.card) - Q * A.card := by
        rw [hRcard, Nat.mul_sub_left_distrib]
      rw [hsub]
      exact Nat.sub_le_sub_right hMp _
    have hAK : K ≤ A.card := by
      have hc : (outN D A p).card + K ≤ A.card := hcap p pv p pv
      omega
    have hdisjAR : Disjoint A R := by
      rw [disjoint_right]
      intro x hxR hxA
      exact (mem_sdiff.mp hxR).2 (mem_union_right B hxA)
    have hin_split : ∀ u ∈ A, (inN D V u).card = (inN D A u).card + (inN D R u).card := by
      intro u huA
      have heq : inN D V u = inN D A u ∪ inN D R u := by
        ext x
        simp only [mem_union, mem_inN]
        constructor
        · rintro ⟨hxV, hxu⟩
          by_cases hxA : x ∈ A
          · exact Or.inl ⟨hxA, hxu⟩
          · refine Or.inr ⟨mem_sdiff.mpr ⟨hxV, ?_⟩, hxu⟩
            intro hmem
            rcases mem_union.mp hmem with hxB | hxA'
            · exact hnoBA x hxB u huA hxu
            · exact hxA hxA'
        · rintro (⟨hxA, hxu⟩ | ⟨hxR, hxu⟩)
          · exact ⟨hAV hxA, hxu⟩
          · exact ⟨(mem_sdiff.mp hxR).1, hxu⟩
      have hdisj_in : Disjoint (inN D A u) (inN D R u) := Finset.disjoint_filter_filter hdisjAR
      rw [heq, card_union_of_disjoint hdisj_in]
    have hsum_split : ∑ u ∈ A, (inN D V u).card =
        (∑ u ∈ A, (inN D A u).card) + (∑ u ∈ A, (inN D R u).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hin_split
    have hcross_eq : ∑ u ∈ A, (inN D R u).card = ∑ w ∈ R, (outN D A w).card := by
      simpa only [inN, outN] using BR45.dcount A R (fun u w => D w u = true)
    have hcross_le : ∑ w ∈ R, (outN D A w).card ≤ R.card * (A.card - K) := by
      have hterm : ∀ w ∈ R, (outN D A w).card ≤ A.card - K := by
        intro w hwR
        have hc : (outN D A w).card + K ≤ A.card := hcap p pv w (mem_sdiff.mp hwR).1
        omega
      calc ∑ w ∈ R, (outN D A w).card ≤ ∑ _w ∈ R, (A.card - K) := Finset.sum_le_sum hterm
        _ = R.card * (A.card - K) := BR45.sum_const' R (A.card - K)
    have hfree2 : QFree D A 2 := fun a m hm1 hm2 w =>
      (free.mono_set hAV) a m hm1 (by omega) w
    have hinner := oriented_double_edges_le hfree2
    have hnat0 : 2 * (∑ u ∈ A, (inN D V u).card) ≤
        A.card * (A.card - 1) + 2 * (R.card * (A.card - K)) := by omega
    have hnat1 : Q * (2 * (∑ u ∈ A, (inN D V u).card)) ≤
        Q * (A.card * (A.card - 1) + 2 * (R.card * (A.card - K))) :=
      Nat.mul_le_mul_left Q hnat0
    have hnat2 : Q * (2 * (R.card * (A.card - K))) ≤ 2 * ((Mnum - Q * A.card) * (A.card - K)) := by
      have hassoc : Q * (2 * (R.card * (A.card - K))) = 2 * ((Q * R.card) * (A.card - K)) := by ring
      rw [hassoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (A.card - K) hQR_le)
    have hnat : 2 * Q * (∑ u ∈ A, (inN D V u).card) ≤
        Q * (A.card * (A.card - 1)) + 2 * ((Mnum - Q * A.card) * (A.card - K)) := by
      rw [Nat.mul_add] at hnat1
      have hcomm : 2 * Q * (∑ u ∈ A, (inN D V u).card) = Q * (2 * (∑ u ∈ A, (inN D V u).card)) := by
        ring
      omega
    have hZ : ((2 * Q * (∑ u ∈ A, (inN D V u).card) : ℕ) : ℤ) ≤
        ((Q * (A.card * (A.card - 1)) + 2 * ((Mnum - Q * A.card) * (A.card - K)) : ℕ) : ℤ) :=
      Nat.cast_le.mpr hnat
    have hd1 : ((A.card - 1 : ℕ) : ℤ) = (A.card : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ A.card)]; norm_num
    have hdK : ((A.card - K : ℕ) : ℤ) = (A.card : ℤ) - (K : ℤ) := Nat.cast_sub hAK
    have hMQ : ((Mnum - Q * A.card : ℕ) : ℤ) = (Mnum : ℤ) - (Q : ℤ) * (A.card : ℤ) := by
      rw [Nat.cast_sub hQA_le, Nat.cast_mul]
    push_cast at hZ
    rw [hd1, hdK, hMQ] at hZ
    have hsq : 0 ≤ (Q : ℤ) * ((A.card : ℤ) - (s : ℤ)) ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg _)
    have hid :
        (Q : ℤ) * ((A.card : ℤ) * ((A.card : ℤ) - 1)) +
          2 * (((Mnum : ℤ) - (Q : ℤ) * (A.card : ℤ)) * ((A.card : ℤ) - (K : ℤ))) =
        -((Q : ℤ) * ((A.card : ℤ) - (s : ℤ)) ^ 2) +
          (2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 2 * (s : ℤ))) * (A.card : ℤ) +
          ((Q : ℤ) * (s : ℤ) ^ 2 - 2 * (K : ℤ) * (Mnum : ℤ)) := by ring
    linarith
  have hsum := Finset.sum_le_sum hlocal
  have hlhs : ∑ p ∈ V, 2 * (Q : ℤ) * (∑ u ∈ inN D V p, ((inN D V u).card : ℤ)) =
      2 * (Q : ℤ) * ((s : ℤ) * ((s : ℤ) * (V.card : ℤ))) := by
    rw [← Finset.mul_sum]
    have hcast : ∑ p ∈ V, ∑ u ∈ inN D V p, ((inN D V u).card : ℤ) =
        ((∑ p ∈ V, ∑ u ∈ inN D V p, (inN D V u).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, sum_in_in_eq reg]
    push_cast; rfl
  have hrhs : ∑ p ∈ V, ((2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 2 * (s : ℤ))) *
          ((inN D V p).card : ℤ) + ((Q : ℤ) * (s : ℤ) ^ 2 - 2 * (K : ℤ) * (Mnum : ℤ))) =
      (2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 2 * (s : ℤ))) * ((s : ℤ) * (V.card : ℤ)) +
        (V.card : ℤ) * ((Q : ℤ) * (s : ℤ) ^ 2 - 2 * (K : ℤ) * (Mnum : ℤ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcast : ∑ p ∈ V, ((inN D V p).card : ℤ) = ((∑ p ∈ V, (inN D V p).card : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, sum_in_eq reg]
    push_cast; ring
  rw [hlhs, hrhs] at hsum
  have hVpos : (0 : ℤ) < (V.card : ℤ) := by
    have hVp : 0 < V.card := by omega
    exact_mod_cast hVp
  have hfac : 0 ≤ (V.card : ℤ) *
      ((2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 3 * (s : ℤ))) * (s : ℤ) -
        2 * (K : ℤ) * (Mnum : ℤ)) := by
    have hdiff : (V.card : ℤ) *
          ((2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 3 * (s : ℤ))) * (s : ℤ) -
            2 * (K : ℤ) * (Mnum : ℤ)) =
        ((2 * (Mnum : ℤ) + (Q : ℤ) * (2 * (K : ℤ) - 1 - 2 * (s : ℤ))) * ((s : ℤ) * (V.card : ℤ)) +
          (V.card : ℤ) * ((Q : ℤ) * (s : ℤ) ^ 2 - 2 * (K : ℤ) * (Mnum : ℤ))) -
        2 * (Q : ℤ) * ((s : ℤ) * ((s : ℤ) * (V.card : ℤ))) := by ring
    linarith
  exact nonneg_of_mul_nonneg_right hfac hVpos

/-- **Factor 3a `q = 4` Global Jensen Kill (`s = 2..16`)**:
On `|V| = 4 * (s - 1) + 2` with `OutEq s D V`, `QFree D V 4`, and `∀ 0 < t < s, NoHost 4 t`,
necessarily `17 ≤ s`. -/
theorem shared_parent_q4_gt_sixteen {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 4 t) :
    17 ≤ s := by
  have hs12 : 12 ≤ s := shared_parent_q4_ge_twelve hs free reg order lower
  have hM : ∀ p ∈ V, 4 * (V.card - (ball D V p 2).card) ≤ 9 * s - 13 := by
    intro p pv
    have hb1 := ball_one_erase_card (by omega) free reg pv
    have hb2 : 3 * ((ball D V p 1).erase p).card + 4 * s + 1 ≤ 4 * ((ball D V p 2).erase p).card :=
      ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
    rw [hb1] at hb2
    have hcard : (ball D V p 2).card = ((ball D V p 2).erase p).card + 1 :=
      (card_erase_add_one (self_mem_ball pv)).symm
    have hble : (ball D V p 2).card ≤ V.card := card_le_card (fun _ h => (mem_ball.mp h).1)
    omega
  have hj := global_jensen_scaled (q := 4) (K := 8) (Q := 4) (Mnum := 9 * s - 13)
    (by omega) hs free reg order (by omega) (by omega) hM
    (fun p pv w wv => q4_in_head_cap hs free reg order lower pv wv)
  have hMz : ((9 * s - 13 : ℕ) : ℤ) = 9 * (s : ℤ) - 13 := by
    rw [Nat.cast_sub (by omega : 13 ≤ 9 * s)]; push_cast; ring
  rw [hMz] at hj
  norm_num at hj
  by_contra! hs16
  have hs16z : (s : ℤ) ≤ 16 := by omega
  have hprod : 0 ≤ ((s : ℤ) - 12) * (16 - (s : ℤ)) := mul_nonneg (by omega) (by omega)
  have hid :
      (2 * (9 * (s : ℤ) - 13) + (4 : ℤ) * (2 * (8 : ℤ) - 1 - 3 * (s : ℤ))) * (s : ℤ) -
        2 * (8 : ℤ) * (9 * (s : ℤ) - 13) =
      -(6 * (((s : ℤ) - 12) * (16 - (s : ℤ)))) + (58 * (s : ℤ) - 944) := by ring
  linarith

/-- **Factor 3a `q = 5` Global Jensen Kill (`s = 2..66`)**:
Combining `B₃(p)` ball growth (`25 * |B₃'| ≥ 61*s + 9`) with `q5_in_head_cap` (`K₅ = 44`)
pushes `q = 5` from `56 ≤ s` to **`67 ≤ s`** (nearly 4× beyond `JointBankBinaryReturn`'s `17 ≤ s`). -/
theorem shared_parent_q5_gt_66 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 5) (reg : OutEq s D V)
    (order : V.card = 5 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 5 t) :
    67 ≤ s := by
  have hs56 : 56 ≤ s := shared_parent_q5_ge_fifty_six hs free reg order lower
  have hM : ∀ p ∈ V, 25 * (V.card - (ball D V p 3).card) ≤ 64 * s - 109 := by
    intro p pv
    have hb1 := ball_one_erase_card (by omega) free reg pv
    have hb2 : 4 * ((ball D V p 1).erase p).card + 5 * s + 1 ≤ 5 * ((ball D V p 2).erase p).card :=
      ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb3 : 4 * ((ball D V p 2).erase p).card + 5 * s + 1 ≤ 5 * ((ball D V p 3).erase p).card :=
      ball_growth_linear_step (r := 2) (by omega) hs free reg order lower pv (by omega) (by omega)
    rw [hb1] at hb2
    have hcard : (ball D V p 3).card = ((ball D V p 3).erase p).card + 1 :=
      (card_erase_add_one (self_mem_ball pv)).symm
    have hble : (ball D V p 3).card ≤ V.card := card_le_card (fun _ h => (mem_ball.mp h).1)
    omega
  have hj := global_jensen_scaled (q := 5) (K := 44) (Q := 25) (Mnum := 64 * s - 109)
    (by omega) hs free reg order (by omega) (by omega) hM
    (fun p pv w wv => q5_in_head_cap hs free reg order lower pv wv)
  have hMz : ((64 * s - 109 : ℕ) : ℤ) = 64 * (s : ℤ) - 109 := by
    rw [Nat.cast_sub (by omega : 109 ≤ 64 * s)]; push_cast; ring
  rw [hMz] at hj
  norm_num at hj
  by_contra! hs66
  have hs66z : (s : ℤ) ≤ 66 := by omega
  have hprod : 0 ≤ ((s : ℤ) - 56) * (66 - (s : ℤ)) := mul_nonneg (by omega) (by omega)
  have hid :
      (2 * (64 * (s : ℤ) - 109) + (25 : ℤ) * (2 * (44 : ℤ) - 1 - 3 * (s : ℤ))) * (s : ℤ) -
        2 * (44 : ℤ) * (64 * (s : ℤ) - 109) =
      -(53 * (((s : ℤ) - 56) * (66 - (s : ℤ)))) + (2791 * (s : ℤ) - 186296) := by ring
  linarith

/-- **Factor 3a `q = 6` Global Jensen Kill (`s = 2..4490`)**:
Combining `B₄(p)` ball growth (`216 * |B₄'| ≥ 671*s + 91`) with `q6_in_head_cap` (`K₆ = 3304`)
pushes `q = 6` from `3966 ≤ s` to **`4491 ≤ s`** (21× beyond `PairPowerDomination`'s `214 ≤ s`). -/
theorem shared_parent_q6_gt_4490 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 6) (reg : OutEq s D V)
    (order : V.card = 6 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 6 t) :
    4491 ≤ s := by
  have hs3966 : 3966 ≤ s := shared_parent_q6_ge_3966 hs free reg order lower
  have hM : ∀ p ∈ V, 216 * (V.card - (ball D V p 4).card) ≤ 625 * s - 1171 := by
    intro p pv
    have hb1 := ball_one_erase_card (by omega) free reg pv
    have hb2 : 5 * ((ball D V p 1).erase p).card + 6 * s + 1 ≤ 6 * ((ball D V p 2).erase p).card :=
      ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb3 : 5 * ((ball D V p 2).erase p).card + 6 * s + 1 ≤ 6 * ((ball D V p 3).erase p).card :=
      ball_growth_linear_step (r := 2) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb4 : 5 * ((ball D V p 3).erase p).card + 6 * s + 1 ≤ 6 * ((ball D V p 4).erase p).card :=
      ball_growth_linear_step (r := 3) (by omega) hs free reg order lower pv (by omega) (by omega)
    rw [hb1] at hb2
    have hcard : (ball D V p 4).card = ((ball D V p 4).erase p).card + 1 :=
      (card_erase_add_one (self_mem_ball pv)).symm
    have hble : (ball D V p 4).card ≤ V.card := card_le_card (fun _ h => (mem_ball.mp h).1)
    omega
  have hj := global_jensen_scaled (q := 6) (K := 3304) (Q := 216) (Mnum := 625 * s - 1171)
    (by omega) hs free reg order (by omega) (by omega) hM
    (fun p pv w wv => q6_in_head_cap hs free reg order lower pv wv)
  have hMz : ((625 * s - 1171 : ℕ) : ℤ) = 625 * (s : ℤ) - 1171 := by
    rw [Nat.cast_sub (by omega : 1171 ≤ 625 * s)]; push_cast; ring
  rw [hMz] at hj
  norm_num at hj
  by_contra! hs4490
  have hs4490z : (s : ℤ) ≤ 4490 := by omega
  have hprod : 0 ≤ ((s : ℤ) - 3966) * (4490 - (s : ℤ)) := mul_nonneg (by omega) (by omega)
  have hid :
      (2 * (625 * (s : ℤ) - 1171) + (216 : ℤ) * (2 * (3304 : ℤ) - 1 - 3 * (s : ℤ))) * (s : ℤ) -
        2 * (3304 : ℤ) * (625 * (s : ℤ) - 1171) =
      -(602 * (((s : ℤ) - 3966) * (4490 - (s : ℤ)))) + (2385282 * (s : ℤ) - 10712280712) := by
    ring
  linarith

/-! ### Section 5: Capstone-ready wrappers on `ShenMinimumOrder.Source` -/

/-- Capstone wrapper: `1 < (minParents q)^[q - 1] s` on any `SelectedParentOrder` shared-parent
leaf with full lower-degree `NoHost` (from `MinimalPowerDescent.lower_host`). -/
theorem selected_shared_degree_k_fold {q s : ℕ} {X : ShenMinimumOrder.Source q s} {m : Cell}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent)
    (reg : OutEq s X.D X.V) (hq : 2 ≤ q) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost q t) :
    1 < (minParents q)^[q - 1] s :=
  degree_k_fold_lower hq hs X.free reg (certificate.shared.mp common) lower

/-- Capstone wrapper at `q = 3`: forces `11 ≤ s` on any `SelectedParentOrder` shared-parent leaf. -/
theorem selected_shared_q3_gt_ten {s : ℕ} {X : ShenMinimumOrder.Source 3 s} {m : Cell}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent)
    (reg : OutEq s X.D X.V) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 3 t) :
    11 ≤ s :=
  shared_parent_q3_gt_ten hs X.free reg (certificate.shared.mp common) lower

/-- Capstone wrapper at `q = 4`: forces `17 ≤ s` on any `SelectedParentOrder` shared-parent leaf. -/
theorem selected_shared_q4_gt_sixteen {s : ℕ} {X : ShenMinimumOrder.Source 4 s} {m : Cell}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent)
    (reg : OutEq s X.D X.V) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 4 t) :
    17 ≤ s :=
  shared_parent_q4_gt_sixteen hs X.free reg (certificate.shared.mp common) lower

/-- Capstone wrapper at `q = 5`: forces `67 ≤ s` on any `SelectedParentOrder` shared-parent leaf. -/
theorem selected_shared_q5_gt_66 {s : ℕ} {X : ShenMinimumOrder.Source 5 s} {m : Cell}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent)
    (reg : OutEq s X.D X.V) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 5 t) :
    67 ≤ s :=
  shared_parent_q5_gt_66 hs X.free reg (certificate.shared.mp common) lower

/-- Capstone wrapper at `q = 6`: forces `4491 ≤ s` on any `SelectedParentOrder` shared-parent leaf. -/
theorem selected_shared_q6_gt_4490 {s : ℕ} {X : ShenMinimumOrder.Source 6 s} {m : Cell}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent)
    (reg : OutEq s X.D X.V) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 6 t) :
    4491 ≤ s :=
  shared_parent_q6_gt_4490 hs X.free reg (certificate.shared.mp common) lower

#print axioms k_fold_cover
#print axioms greedy_parent_cover
#print axioms multi_step_ancestor
#print axioms indegree_k_fold_lower
#print axioms degree_k_fold_lower
#print axioms shared_parent_q3_ge_six
#print axioms shared_parent_q4_ge_twelve
#print axioms shared_parent_q5_ge_fifty_six
#print axioms shared_parent_q6_ge_3966
#print axioms power_domination_k_fold
#print axioms common_in_head_cap
#print axioms q3_in_head_cap
#print axioms q4_in_head_cap
#print axioms q5_in_head_cap
#print axioms q6_in_head_cap
#print axioms shortest_cycle_nonadj_savings
#print axioms ball_growth_linear_step
#print axioms global_jensen_scaled
#print axioms shared_parent_q3_gt_ten
#print axioms shared_parent_q4_gt_sixteen
#print axioms shared_parent_q5_gt_66
#print axioms shared_parent_q6_gt_4490
#print axioms selected_shared_degree_k_fold
#print axioms selected_shared_q3_gt_ten
#print axioms selected_shared_q4_gt_sixteen
#print axioms selected_shared_q5_gt_66
#print axioms selected_shared_q6_gt_4490

end LeanCH.BR.Factor3aPowerAndJensen
