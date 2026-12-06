import checkpoints.shen_extension.CommonCoreCompression
import checkpoints.shen_extension.MinimalPowerDescent
import checkpoints.shen_extension.PairPowerDomination
import LeanCH.BR.BRNearBoundaryRows

/-!
# Factor 3a (`SharedParent`): `k`-Fold Core Packing (`pack D T P`) and Local `q = 3` Caps

Lean 4.35.0.

Generalizes `CommonCoreCompression` (`pack D T P`) from `NoHost q (s - 1)` (`k = 1`,
`|P| ≥ s - 1`) to ALL lower quotas `NoHost q (s - k)` (`1 ≤ k < s`, `|P| ≥ s - k`),
available on every minimal counterexample via `MinimalPowerDescent.lower_host`:

1. **`k_fold_near_parents` (all `q ≥ 2`, `1 ≤ k < s`)**:
   Any complete directed biclique `T → P` with `|P| ≥ s - k` and `|T| ≥ q * (k - 1) + 3`
   has at least `k + 1` outside vertices (`nearParents D V T ((q - 1) * (k - 1))`) each
   missing at most `(q - 1) * (k - 1)` vertices of `T` — proved by an exact `|H|`-cancellation
   in `pack D T P` on `U = V \ (H ∪ T₀)` under `NoHost q (s - k)`.
2. **`nearParents_disjoint_unionBall` & `unionBall_growth_linear_step` (all `q ≥ 3`)**:
   The `(q - 2)`-step union ball `A_{q-2}(P) := P.biUnion (fun p => ball D V p (q - 2))`
   is disjoint from both `T` and `nearParents`, and grows at every step `j < q - 2` by
   `(q - 1) * |A_j| + q * s + 1 ≤ q * |A_{j+1}|` via `NoHost q t`.
3. **`k_fold_q3_biclique_cap` (`q = 3`, all `1 ≤ k < s`)**:
   Combines `k_fold_near_parents`, `nearParents_disjoint_unionBall`, and `unionBall_growth_linear_step`
   to force `3 * T.card + 2 * P.card + 3 * k + 7 ≤ 6 * s` (and hence `3 * T.card + k + 7 ≤ 4 * s`).
4. **Sharp `q = 3` local head caps from `PairCover` alone**:
   - `q3_in_O_head_cap`: for every `p ∈ V` and `x ∈ outN D V p`,
     `(inN D (outN D V p) x).card + 4 ≤ (inN D V x).card`.
   - `q3_him_cap`: for every `p ∈ V` and `w ∈ V \ insert p (outN D V p ∪ inN D V p)`,
     `2 * (outN D (inN D V p) w).card + (inN D (inN D V p) w).card + 4 ≤ 2 * (inN D V p).card`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Factor3aCorePack
open Finset BRq2 BRq3 BR45 BypassRepair BypassBankReplay JointShortcutReplay
open CommonCoreCompression
open scoped Classical

/-! ### Section 1: Generalized `k`-fold `pack D T P` cancellation -/

/-- Outside vertices missing at most `r` vertices of `T`. -/
noncomputable def nearParents (D : CH.Digraph) (V T : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (V \ T).filter (fun x => (T \ outN D T x).card ≤ r)

/-- Multi-source `r`-ball grown from a seed set `P`. -/
noncomputable def unionBall (D : CH.Digraph) (V P : Finset ℕ) (r : ℕ) : Finset ℕ :=
  P.biUnion (fun p => ball D V p r)

private theorem pair_cover_of_noHost {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    {u v : ℕ} (uv : u ∈ V) (vv : v ∈ V) :
    ∃ w ∈ V, D w u = true ∧ D w v = true := by
  have hV4 : 4 ≤ V.card := by
    have hmul : 2 * 1 ≤ q * (s - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hdistinct : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ∃ w ∈ V, D w a = true ∧ D w b = true := by
    intro a ha b hb hab
    by_contra! hfail
    set B : Finset ℕ := {a, b}
    have hBV : B ⊆ V := insert_subset ha (singleton_subset_iff.mpr hb)
    set U := V \ B
    have hUcard : U.card = q * (s - 1) := by
      rw [card_sdiff_of_subset hBV, card_pair hab, order]
      omega
    have hUne : U.Nonempty := card_pos.mp (by rw [hUcard]; exact Nat.mul_pos (by omega) (by omega))
    apply none D U hUne hUcard.le (free.mono_set sdiff_subset)
    intro w hwU
    have hwV : w ∈ V := (mem_sdiff.mp hwU).1
    have hsplit : (outN D V w).card = (outN D U w).card + (outN D B w).card := by
      rw [← card_outN_union disjoint_sdiff_self_left, sdiff_union_of_subset hBV]
    have hB1 : (outN D B w).card ≤ 1 := by
      by_contra! h2
      have heq : outN D B w = B := eq_of_subset_of_card_le outN_subset (by rw [card_pair hab]; omega)
      have ha' : a ∈ outN D B w := by rw [heq]; exact mem_insert_self a {b}
      have hb' : b ∈ outN D B w := by rw [heq]; exact mem_insert_of_mem (mem_singleton_self b)
      exact hfail w hwV (mem_outN.mp ha').2 (mem_outN.mp hb').2
    rw [reg w hwV] at hsplit
    omega
  by_cases huv : u = v
  · subst huv
    have hne : (V.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem uv]; omega)
    obtain ⟨x, hx⟩ := hne
    obtain ⟨w, hwV, hwu, _⟩ := hdistinct u uv x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
    exact ⟨w, hwV, hwu, hwu⟩
  · exact hdistinct u uv v vv huv

private theorem nearParents_hits_T {D : CH.Digraph} {V T : Finset ℕ} {r x : ℕ}
    (hr : r < T.card) (hx : x ∈ nearParents D V T r) :
    ∃ a ∈ T, D x a = true := by
  have hmiss : (T \ outN D T x).card ≤ r := (mem_filter.mp hx).2
  have hsum : (T \ outN D T x).card + (outN D T x).card = T.card :=
    card_sdiff_add_card_eq_card outN_subset
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (outN D T x).card)
  exact ⟨a, (mem_outN.mp ha).1, (mem_outN.mp ha).2⟩

/-- **Exact `k`-fold `pack D T P` cancellation**:
For any complete directed biclique `T → P` with `|P| ≥ s - k` and `|T| ≥ q * (k - 1) + 3`,
there are at least `k + 1` vertices outside `T` each missing at most `(q - 1) * (k - 1)`
vertices of `T`. -/
theorem k_fold_near_parents {D : CH.Digraph} {V T P : Finset ℕ} {q s k : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k < s)
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (tv : T ⊆ V) (pv : P ⊆ V) (hP : s - k ≤ P.card) (hT : q * (k - 1) + 3 ≤ T.card)
    (core : ∀ a ∈ T, ∀ b ∈ P, D a b = true) :
    k + 1 ≤ (nearParents D V T ((q - 1) * (k - 1))).card := by
  by_contra! hle
  set rmiss := (q - 1) * (k - 1)
  set H := nearParents D V T rmiss
  have hqk : q * (k - 1) = rmiss + (k - 1) := by
    have hmul := Nat.add_mul (q - 1) 1 (k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.one_mul] at hmul
  have hdisjTP : Disjoint T P := disjoint_left.mpr (fun a haT haP =>
    loopfree free (by omega) (tv haT) (core a haT a haP))
  have hdisjHT : Disjoint H T := disjoint_left.mpr (fun x hxH hxT =>
    (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxT)
  have hHV : H ⊆ V := fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hdisjHP : Disjoint H P := by
    rw [disjoint_left]
    intro x hxH hxP
    obtain ⟨a, haT, hxa⟩ := nearParents_hits_T (by omega : rmiss < T.card) hxH
    exact digonfree free hq (tv haT) (pv hxP) (core a haT x hxP) hxa
  have hH_le_del : H.card ≤ q * (k - 1) + 2 := by
    have h2 : 2 * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right (k - 1) hq
    omega
  set r := q * (k - 1) + 2 - H.card
  obtain ⟨T0, hT0T, hT0card⟩ := exists_subset_card_eq (by omega : r ≤ T.card)
  have hT0V : T0 ⊆ V := hT0T.trans tv
  have hdisjHT0 : Disjoint H T0 := hdisjHT.mono_right hT0T
  set Dset := H ∪ T0
  set U := V \ Dset
  have hDsetV : Dset ⊆ V := union_subset hHV hT0V
  have hDset_card : Dset.card = q * (k - 1) + 2 := by
    rw [card_union_of_disjoint hdisjHT0, hT0card]
    omega
  have hUcard : U.card = q * (s - k) := by
    rw [card_sdiff_of_subset hDsetV, hDset_card, order]
    have hmul : q * (s - 1) = q * (s - k) + q * (k - 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  have hUne : U.Nonempty := card_pos.mp (by rw [hUcard]; exact Nat.mul_pos (by omega) (by omega))
  apply lower (s - k) (by omega) (by omega) (pack D T P) U hUne hUcard.le
    ((pack_free free tv hdisjTP core).mono_set sdiff_subset)
  intro x hxU
  have hxV : x ∈ V := (mem_sdiff.mp hxU).1
  have hxNotD : x ∉ Dset := (mem_sdiff.mp hxU).2
  have hxNotH : x ∉ H := fun h => hxNotD (mem_union_left T0 h)
  by_cases hxT : x ∈ T
  · -- Case 1: `x ∈ T \ T0` keeps all of `P ⊆ U` as out-neighbors in `pack D T P`.
    have hPsub : P ⊆ outN (pack D T P) U x := by
      intro y hyP
      have hyNotH : y ∉ H := fun h => disjoint_left.mp hdisjHP h hyP
      have hyNotT0 : y ∉ T0 := fun h => disjoint_left.mp hdisjTP (hT0T h) hyP
      have hyU : y ∈ U := mem_sdiff.mpr ⟨pv hyP, fun h => (mem_union.mp h).elim hyNotH hyNotT0⟩
      exact mem_outN.mpr ⟨hyU, by simp [pack, hxT, hyP]⟩
    exact hP.trans (card_le_card hPsub)
  · by_cases hhit : (outN D T x).Nonempty
    · -- Case 2: `x ∈ U \ T` hits `T`, misses ≥ `rmiss + 1` of `T`, and `|H|` cancels identically!
      have hxMiss : rmiss + 1 ≤ (T \ outN D T x).card := by
        by_contra! hsm
        exact hxNotH (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxV, hxT⟩, by omega⟩)
      have hsub : (outN D V x \ (H ∪ T)) ∪ (T \ T0) ⊆ outN (pack D T P) U x := by
        intro y hy
        rcases mem_union.mp hy with hyL | hyR
        · obtain ⟨hyOx, hyNotHT⟩ := mem_sdiff.mp hyL
          obtain ⟨hyV, hxy⟩ := mem_outN.mp hyOx
          have hyNotH : y ∉ H := fun h => hyNotHT (mem_union_left T h)
          have hyNotT : y ∉ T := fun h => hyNotHT (mem_union_right H h)
          have hyU : y ∈ U := mem_sdiff.mpr ⟨hyV, fun h => (mem_union.mp h).elim hyNotH (fun h0 => hyNotT (hT0T h0))⟩
          exact mem_outN.mpr ⟨hyU, by simpa [pack, hxT, hyNotT] using hxy⟩
        · obtain ⟨hyT, hyNotT0⟩ := mem_sdiff.mp hyR
          have hyNotH : y ∉ H := fun h => disjoint_left.mp hdisjHT h hyT
          have hyU : y ∈ U := mem_sdiff.mpr ⟨tv hyT, fun h => (mem_union.mp h).elim hyNotH hyNotT0⟩
          exact mem_outN.mpr ⟨hyU, by simp [pack, hxT, hyT, hhit]⟩
      have hdisjLR : Disjoint (outN D V x \ (H ∪ T)) (T \ T0) :=
        disjoint_left.mpr (fun y hyL hyR => (mem_sdiff.mp hyL).2 (mem_union_right H (mem_sdiff.mp hyR).1))
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint hdisjLR, card_sdiff_of_subset hT0T, hT0card] at hcard
      have hinter_sub : outN D V x ∩ (H ∪ T) ⊆ H ∪ outN D T x := by
        intro y hy
        obtain ⟨hyOx, hyHT⟩ := mem_inter.mp hy
        rcases mem_union.mp hyHT with hyH | hyT
        · exact mem_union_left _ hyH
        · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hyOx).2⟩)
      have hinter_le : (outN D V x ∩ (H ∪ T)).card ≤ H.card + (outN D T x).card :=
        (card_le_card hinter_sub).trans (card_union_le H (outN D T x))
      have hsplit_x := card_sdiff_add_card_inter (outN D V x) (H ∪ T)
      rw [reg x hxV] at hsplit_x
      have hTsplit : (T \ outN D T x).card + (outN D T x).card = T.card :=
        card_sdiff_add_card_eq_card outN_subset
      omega
    · -- Case 3: `x ∈ U \ T` misses all of `T`, losing at most `|H| ≤ k` arcs.
      have hsub : outN D V x \ H ⊆ outN (pack D T P) U x := by
        intro y hy
        obtain ⟨hyOx, hyNotH⟩ := mem_sdiff.mp hy
        obtain ⟨hyV, hxy⟩ := mem_outN.mp hyOx
        have hyNotT : y ∉ T := fun hyT => hhit ⟨y, mem_outN.mpr ⟨hyT, hxy⟩⟩
        have hyU : y ∈ U := mem_sdiff.mpr ⟨hyV, fun h => (mem_union.mp h).elim hyNotH (fun h0 => hyNotT (hT0T h0))⟩
        exact mem_outN.mpr ⟨hyU, by simpa [pack, hxT, hyNotT] using hxy⟩
      have hcard := card_le_card hsub
      have hsplit_x := card_sdiff_add_card_inter (outN D V x) H
      rw [reg x hxV] at hsplit_x
      have hinter_le : (outN D V x ∩ H).card ≤ H.card := card_le_card inter_subset_right
      omega

/-! ### Section 2: Union-ball disjointness, ball growth, and biclique budget -/

/-- For any biclique `T → P` (`q ≥ 3`, `r < |T|`), the `(q - 2)`-step union ball from `P`
is completely disjoint from `T ∪ nearParents D V T r`. -/
theorem nearParents_disjoint_unionBall {D : CH.Digraph} {V T P : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (tv : T ⊆ V) (pv : P ⊆ V)
    (hr : r < T.card) (core : ∀ a ∈ T, ∀ b ∈ P, D a b = true) :
    Disjoint (unionBall D V P (q - 2)) (T ∪ nearParents D V T r) := by
  rw [disjoint_left]
  intro x hxB hxTH
  obtain ⟨p, hpP, hxb⟩ := mem_biUnion.mp hxB
  obtain ⟨_, j, hj, w⟩ := mem_ball.mp hxb
  rcases mem_union.mp hxTH with hxT | hxH
  · exact free p (j + 1) (by omega) (by omega) (w.snoc (pv hpP) (core x hxT p hpP))
  · obtain ⟨a, haT, hxa⟩ := nearParents_hits_T hr hxH
    exact free p (j + 2) (by omega) (by omega)
      ((w.snoc (tv haT) hxa).snoc (pv hpP) (core a haT p hpP))

/-- Exact radius-0 union ball equals `P`. -/
theorem unionBall_zero {D : CH.Digraph} {V P : Finset ℕ} (pv : P ⊆ V) :
    unionBall D V P 0 = P := by
  ext x
  simp only [unionBall, mem_biUnion, mem_ball]
  constructor
  · rintro ⟨p, hpP, _, j, hj, w⟩
    obtain rfl : j = 0 := by omega
    cases w
    exact hpP
  · intro hxP
    exact ⟨x, hxP, pv hxP, 0, le_rfl, Walk.refl x⟩

/-- Linear union-ball growth step from `NoHost q t`:
for `0 ≤ j < q - 2`, `(q - 1) * |A_j| + q * s + 1 ≤ q * |A_{j+1}|`. -/
theorem unionBall_growth_linear_step {D : CH.Digraph} {V T P : Finset ℕ} {q s j : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (tv : T ⊆ V) (pv : P ⊆ V) (hPne : P.Nonempty) (hT2 : 2 ≤ T.card)
    (core : ∀ a ∈ T, ∀ b ∈ P, D a b = true) (hj : j < q - 2) :
    (q - 1) * (unionBall D V P j).card + q * s + 1 ≤ q * (unionBall D V P (j + 1)).card := by
  set Aj := unionBall D V P j
  set Aj1 := unionBall D V P (j + 1)
  have hAjV : Aj ⊆ V := biUnion_subset.mpr (fun _ _ => ball_subset)
  have hPsub : P ⊆ Aj := fun p hpP => mem_biUnion.mpr ⟨p, hpP, self_mem_ball (pv hpP)⟩
  have hAj_ne : Aj.Nonempty := hPne.mono hPsub
  have hdisjT : Disjoint Aj T := by
    rw [disjoint_left]
    intro x hxA hxT
    obtain ⟨p, hpP, hxb⟩ := mem_biUnion.mp hxA
    obtain ⟨_, m, hm, w⟩ := mem_ball.mp hxb
    exact free p (m + 1) (by omega) (by omega) (w.snoc (pv hpP) (core x hxT p hpP))
  have hAj_le_qs1 : Aj.card ≤ q * (s - 1) := by
    have hcard := card_le_card (union_subset hAjV tv)
    rw [card_union_of_disjoint hdisjT, order] at hcard
    omega
  have hAj_pos : 1 ≤ Aj.card := card_pos.mpr hAj_ne
  set d := (Aj.card - 1) / q
  set t := d + 1
  have hdiv : q * d + (Aj.card - 1) % q = Aj.card - 1 := Nat.div_add_mod (Aj.card - 1) q
  have hmod : (Aj.card - 1) % q < q := Nat.mod_lt (Aj.card - 1) (by omega)
  have ht_lt : t < s := by
    by_contra! hge
    have hmul : q * (s - 1) ≤ q * d := Nat.mul_le_mul_left q (by omega)
    omega
  have hAj_le_qt : Aj.card ≤ q * t := by
    rw [show q * t = q * d + q by rw [Nat.mul_add, Nat.mul_one]]
    omega
  have hno := lower t (Nat.succ_pos d) ht_lt D Aj hAj_ne hAj_le_qt (free.mono_set hAjV)
  push Not at hno
  obtain ⟨z, hzA, hzdeg⟩ := hno
  have hzV : z ∈ V := hAjV hzA
  obtain ⟨pz, hpzP, hzb⟩ := mem_biUnion.mp hzA
  obtain ⟨_, mz, hmz, wz⟩ := mem_ball.mp hzb
  have hsub_u : Aj ∪ outN D V z ⊆ Aj1 := by
    intro y hy
    rcases mem_union.mp hy with hyA | hyz
    · obtain ⟨p, hpP, hyb⟩ := mem_biUnion.mp hyA
      obtain ⟨hyV, m, hm, wy⟩ := mem_ball.mp hyb
      exact mem_biUnion.mpr ⟨p, hpP, mem_ball.mpr ⟨hyV, m, by omega, wy⟩⟩
    · obtain ⟨hyV, hzy⟩ := mem_outN.mp hyz
      exact mem_biUnion.mpr ⟨pz, hpzP, mem_ball.mpr ⟨hyV, mz + 1, by omega, wz.snoc hyV hzy⟩⟩
  have hinter : Aj ∩ outN D V z = outN D Aj z := by
    ext y
    simp only [mem_inter, mem_outN]
    exact ⟨fun ⟨hyA, _, hzy⟩ => ⟨hyA, hzy⟩, fun ⟨hyA, hzy⟩ => ⟨hyA, hAjV hyA, hzy⟩⟩
  have hcard_u := card_le_card hsub_u
  have hinc := card_union_add_card_inter Aj (outN D V z)
  rw [hinter, reg z hzV] at hinc
  have hstep_nat : Aj.card + s ≤ Aj1.card + d := by omega
  have hmul_step : q * (Aj.card + s) ≤ q * (Aj1.card + d) := Nat.mul_le_mul_left q hstep_nat
  have hq_split : q * Aj.card = (q - 1) * Aj.card + Aj.card := by
    have hmul := Nat.add_mul (q - 1) 1 Aj.card
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.one_mul] at hmul
  rw [Nat.mul_add, Nat.mul_add] at hmul_step
  have hAj_pos : 1 ≤ Aj.card := card_pos.mpr hAj_ne
  omega

/-- All-`q` biclique packing budget: `|A_{q - 2}(P)| + |T| + (k + 1) ≤ q * (s - 1) + 2`. -/
theorem k_fold_biclique_budget {D : CH.Digraph} {V T P : Finset ℕ} {q s k : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k < s)
    (free : QFree D V q) (reg : OutEq s D V) (order : V.card = q * (s - 1) + 2)
    (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (tv : T ⊆ V) (pv : P ⊆ V) (hP : s - k ≤ P.card) (hT : q * (k - 1) + 3 ≤ T.card)
    (core : ∀ a ∈ T, ∀ b ∈ P, D a b = true) :
    (unionBall D V P (q - 2)).card + T.card + (k + 1) ≤ q * (s - 1) + 2 := by
  set rmiss := (q - 1) * (k - 1)
  set H := nearParents D V T rmiss
  have hqk : q * (k - 1) = rmiss + (k - 1) := by
    have hmul := Nat.add_mul (q - 1) 1 (k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.one_mul] at hmul
  have hHge : k + 1 ≤ H.card :=
    k_fold_near_parents (by omega) hs hk1 hks free reg order lower tv pv hP hT core
  have hdisjB := nearParents_disjoint_unionBall hq free tv pv (by omega : rmiss < T.card) core
  have hdisjHT : Disjoint T H := disjoint_right.mpr (fun x hxH hxT =>
    (mem_sdiff.mp (mem_filter.mp hxH).1).2 hxT)
  have hBV : unionBall D V P (q - 2) ⊆ V := biUnion_subset.mpr (fun _ _ => ball_subset)
  have hHV : H ⊆ V := fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hcard := card_le_card (union_subset hBV (union_subset tv hHV))
  rw [card_union_of_disjoint hdisjB, card_union_of_disjoint hdisjHT, order] at hcard
  omega

/-- `q = 3` generalized biclique cap for ALL `1 ≤ k < s` (`|P| ≥ s - k`, `|T| ≥ 3 * k`):
`3 * |T| + 2 * |P| + 3 * k + 7 ≤ 6 * s` (hence `3 * |T| + k + 7 ≤ 4 * s`). -/
theorem k_fold_q3_biclique_cap {D : CH.Digraph} {V T P : Finset ℕ} {s k : ℕ}
    (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k < s)
    (free : QFree D V 3) (reg : OutEq s D V) (order : V.card = 3 * (s - 1) + 2)
    (lower : ∀ t, 0 < t → t < s → NoHost 3 t)
    (tv : T ⊆ V) (pv : P ⊆ V) (hP : s - k ≤ P.card) (hT : 3 * (k - 1) + 3 ≤ T.card)
    (core : ∀ a ∈ T, ∀ b ∈ P, D a b = true) :
    3 * T.card + 2 * P.card + 3 * k + 7 ≤ 6 * s := by
  have hbud := k_fold_biclique_budget (by omega : 3 ≤ 3) hs hk1 hks free reg order lower tv pv hP hT core
  have hPne : P.Nonempty := card_pos.mp (by omega)
  have hstep := unionBall_growth_linear_step (j := 0) (by omega : 3 ≤ 3) hs free reg order lower
    tv pv hPne (by omega) core (by omega)
  rw [unionBall_zero pv] at hstep
  change 2 * P.card + 3 * s + 1 ≤ 3 * (unionBall D V P 1).card at hstep
  change (unionBall D V P 1).card + T.card + (k + 1) ≤ 3 * (s - 1) + 2 at hbud
  omega

/-! ### Section 3: Sharp `q = 3` local head caps from `PairCover` alone -/

private theorem common_parent_le_two {D : CH.Digraph} {V S : Finset ℕ} {q s : ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (none : NoHost q (s - 1))
    (hSV : S ⊆ V) (hS2 : S.card ≤ 2) :
    ∃ r ∈ V, ∀ w ∈ S, D r w = true := by
  have hVne : V.Nonempty := card_pos.mp (by omega)
  by_cases h0 : S.card = 0
  · obtain ⟨r, hrV⟩ := hVne
    have hSe : S = ∅ := card_eq_zero.mp h0
    subst hSe
    exact ⟨r, hrV, fun _ hw => False.elim (notMem_empty _ hw)⟩
  · by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
      obtain ⟨r, hrV, hra, _⟩ :=
        pair_cover_of_noHost hq hs free reg order none (hSV (mem_singleton_self a)) (hSV (mem_singleton_self a))
      exact ⟨r, hrV, fun w hw => by rw [mem_singleton.mp hw]; exact hra⟩
    · obtain ⟨a, b, _, rfl⟩ := card_eq_two.mp (by omega : S.card = 2)
      obtain ⟨r, hrV, hra, hrb⟩ :=
        pair_cover_of_noHost hq hs free reg order none
          (hSV (mem_insert_self a {b})) (hSV (mem_insert_of_mem (mem_singleton_self b)))
      refine ⟨r, hrV, fun w hw => ?_⟩
      rcases mem_insert.mp hw with rfl | hwb
      · exact hra
      · rw [mem_singleton.mp hwb]; exact hrb

/-- **`q = 3` sharp `O_p`-side head cap**: for every arc `p → x` (`x ∈ outN D V p`),
`inN D V x` has at least `4` vertices outside `inN D (outN D V p) x` (`p` itself plus at least
`3` vertices in `A_p ∪ R_p` needed to cover `A_p` under `PairCover`). -/
theorem q3_in_O_head_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (none : NoHost 3 (s - 1))
    {p x : ℕ} (pv : p ∈ V) (hxO : x ∈ outN D V p) :
    (inN D (outN D V p) x).card + 4 ≤ (inN D V x).card := by
  have hxV : x ∈ V := (mem_outN.mp hxO).1
  have hpx : D p x = true := (mem_outN.mp hxO).2
  set S := inN D V x \ insert p (outN D V p)
  have hSV : S ⊆ V := fun w hw => (mem_inN.mp (mem_sdiff.mp hw).1).1
  have hp_in_x : p ∈ inN D V x := mem_inN.mpr ⟨pv, hpx⟩
  have hp_not_O : p ∉ inN D (outN D V p) x := fun h =>
    loopfree free (by omega) pv (mem_outN.mp (mem_inN.mp h).1).2
  have hsub_in : insert p (inN D (outN D V p) x) ⊆ inN D V x := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw'
    · exact hp_in_x
    · exact mem_inN.mpr ⟨(mem_outN.mp (mem_inN.mp hw').1).1, (mem_inN.mp hw').2⟩
  have hSeq : S = inN D V x \ insert p (inN D (outN D V p) x) := by
    ext w
    simp only [S, mem_sdiff, mem_insert, mem_inN, mem_outN]
    tauto
  have hScard : S.card = (inN D V x).card - (1 + (inN D (outN D V p) x).card) := by
    rw [hSeq, card_sdiff_of_subset hsub_in, card_insert_of_notMem hp_not_O]
    omega
  have hsub_card := card_le_card hsub_in
  rw [card_insert_of_notMem hp_not_O] at hsub_card
  by_contra! hlt
  have hS2 : S.card ≤ 2 := by omega
  obtain ⟨r, hrV, hrS⟩ := common_parent_le_two (by omega : 2 ≤ 3) hs free reg order none hSV hS2
  obtain ⟨u, huV, hup, hur⟩ := pair_cover_of_noHost (by omega : 2 ≤ 3) hs free reg order none pv hrV
  obtain ⟨w, hwV, hwx, hwu⟩ := pair_cover_of_noHost (by omega : 2 ≤ 3) hs free reg order none hxV huV
  have hwS : w ∈ S := by
    refine mem_sdiff.mpr ⟨mem_inN.mpr ⟨hwV, hwx⟩, ?_⟩
    intro hmem
    rcases mem_insert.mp hmem with rfl | hwO
    · exact digonfree free (by omega) pv huV hwu hup
    · exact free p 3 (by omega) le_rfl
        (.step hwV (mem_outN.mp hwO).2 (.step huV hwu (.step pv hup (.refl p))))
  exact free r 3 (by omega) le_rfl (.step hwV (hrS w hwS) (.step huV hwu (.step hrV hur (.refl r))))

/-- **`q = 3` sharp `H, I, M` joint cap**: for every `p ∈ V` and `w ∈ R_p`,
`2 * |outN(inN p, w)| + |inN(inN p, w)| + 4 ≤ 2 * |inN p|` (since `|outN| = |inN| - 3`
forces at least `1` non-adjacent vertex in `inN p`, preventing a 3-vertex `min_indeg ≥ 1` cycle). -/
theorem q3_him_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (none : NoHost 3 (s - 1))
    {p w : ℕ} (pv : p ∈ V) (wv : w ∈ V) :
    2 * (outN D (inN D V p) w).card + (inN D (inN D V p) w).card + 4 ≤ 2 * (inN D V p).card := by
  set A := inN D V p
  set H := outN D A w
  set I := inN D A w
  have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
  have hHV : H ⊆ A := outN_subset
  have hIV : I ⊆ A := fun _ h => (mem_inN.mp h).1
  have hdisjHI : Disjoint H I := by
    rw [disjoint_left]
    intro u huH huI
    exact digonfree free (by omega) wv (hAV (hHV huH)) (mem_outN.mp huH).2 (mem_inN.mp huI).2
  have hHI_le : H.card + I.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisjHI]
    exact card_le_card (union_subset hHV hIV)
  -- First prove `H.card + 3 ≤ A.card` directly from `PairCover`.
  have hH3 : H.card + 3 ≤ A.card := by
    by_contra! hlt
    set S := A \ H
    have hSV : S ⊆ V := sdiff_subset.trans hAV
    have hS2 : S.card ≤ 2 := by rw [card_sdiff_of_subset hHV]; omega
    obtain ⟨y, hyV, hyS⟩ := common_parent_le_two (by omega : 2 ≤ 3) hs free reg order none hSV hS2
    obtain ⟨r, hrV, hrw, hry⟩ := pair_cover_of_noHost (by omega : 2 ≤ 3) hs free reg order none wv hyV
    obtain ⟨u, huV, hup, hur⟩ := pair_cover_of_noHost (by omega : 2 ≤ 3) hs free reg order none pv hrV
    have huA : u ∈ A := mem_inN.mpr ⟨huV, hup⟩
    by_cases huH : u ∈ H
    · exact free r 3 (by omega) le_rfl
        (.step wv hrw (.step huV (mem_outN.mp huH).2 (.step hrV hur (.refl r))))
    · exact free r 3 (by omega) le_rfl
        (.step hyV hry (.step huV (hyS u (mem_sdiff.mpr ⟨huA, huH⟩)) (.step hrV hur (.refl r))))
  by_cases hH4 : H.card + 4 ≤ A.card
  · omega
  · -- Remaining tight case: `H.card + 3 = A.card`; show `M := A \ (H ∪ I)` must be nonempty.
    set M := A \ (H ∪ I)
    have hMcard : M.card = A.card - (H.card + I.card) := by
      rw [card_sdiff_of_subset (union_subset hHV hIV), card_union_of_disjoint hdisjHI]
    have hM_pos : 1 ≤ M.card := by
      by_contra! hM0
      have hMe : M = ∅ := card_eq_zero.mp (by omega)
      have hI3 : I.card = 3 := by omega
      have hIne : I.Nonempty := card_pos.mp (by omega)
      have hminI : ∀ u ∈ I, 1 ≤ (inN D I u).card := by
        intro u huI
        have huA : u ∈ A := hIV huI
        have huw : D u w = true := (mem_inN.mp huI).2
        obtain ⟨z, hzV, hzu, hzp⟩ :=
          pair_cover_of_noHost (by omega : 2 ≤ 3) hs free reg order none (hAV huA) pv
        have hzA : z ∈ A := mem_inN.mpr ⟨hzV, hzp⟩
        have hzNotH : z ∉ H := fun hzH =>
          free u 3 (by omega) le_rfl
            (.step wv huw (.step hzV (mem_outN.mp hzH).2 (.step (hAV huA) hzu (.refl u))))
        have hzI : z ∈ I := by
          by_contra hzNotI
          have hzM : z ∈ M := mem_sdiff.mpr ⟨hzA, fun h => (mem_union.mp h).elim hzNotH hzNotI⟩
          rw [hMe] at hzM
          exact notMem_empty z hzM
        exact card_pos.mpr ⟨z, mem_inN.mpr ⟨hzI, hzu⟩⟩
      let E : CH.Digraph := fun a b => D b a
      have hfreeE : QFree E I 3 := (free.mono_set (hIV.trans hAV)).reverse
      obtain ⟨t, htI, htsink⟩ := exists_sink hfreeE hIne hI3.le
      obtain ⟨z, hz⟩ := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hminI t htI))
      exact htsink z (mem_inN.mp hz).1 (mem_inN.mp hz).2
    have hcard_HI : H.card + I.card ≤ A.card := by
      rw [← card_union_of_disjoint hdisjHI]
      exact card_le_card (union_subset hHV hIV)
    omega

/-! ### Section 4: Capstone-ready wrappers on `ShenMinimumOrder.Source` -/

/-- Capstone wrapper: generalized `k`-fold near-parent lower bound on any `SelectedParentOrder`
shared-parent leaf with full lower-degree `NoHost`. -/
theorem selected_shared_k_fold_near_parents {q s k : ℕ} {X : ShenMinimumOrder.Source q s}
    {m : Cell} {T P : Finset ℕ}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent)
    (reg : OutEq s X.D X.V) (hq : 2 ≤ q) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k < s)
    (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (tv : T ⊆ X.V) (pv : P ⊆ X.V) (hP : s - k ≤ P.card) (hT : q * (k - 1) + 3 ≤ T.card)
    (core : ∀ a ∈ T, ∀ b ∈ P, X.D a b = true) :
    k + 1 ≤ (nearParents X.D X.V T ((q - 1) * (k - 1))).card :=
  k_fold_near_parents hq hs hk1 hks X.free reg (certificate.shared.mp common) lower tv pv hP hT core

/-- Capstone wrapper: `q = 3` generalized biclique cap for all `1 ≤ k < s`. -/
theorem selected_shared_q3_biclique_cap {s k : ℕ} {X : ShenMinimumOrder.Source 3 s}
    {m : Cell} {T P : Finset ℕ}
    (certificate : SelectedParentOrder X m)
    (common : SharedParent X.D (X.V \ m.bank) (s - 1) m.parent)
    (reg : OutEq s X.D X.V) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hks : k < s)
    (lower : ∀ t, 0 < t → t < s → NoHost 3 t)
    (tv : T ⊆ X.V) (pv : P ⊆ X.V) (hP : s - k ≤ P.card) (hT : 3 * (k - 1) + 3 ≤ T.card)
    (core : ∀ a ∈ T, ∀ b ∈ P, X.D a b = true) :
    3 * T.card + 2 * P.card + 3 * k + 7 ≤ 6 * s :=
  k_fold_q3_biclique_cap hs hk1 hks X.free reg (certificate.shared.mp common) lower tv pv hP hT core

#print axioms k_fold_near_parents
#print axioms nearParents_disjoint_unionBall
#print axioms unionBall_growth_linear_step
#print axioms k_fold_biclique_budget
#print axioms k_fold_q3_biclique_cap
#print axioms q3_in_O_head_cap
#print axioms q3_him_cap
#print axioms selected_shared_k_fold_near_parents
#print axioms selected_shared_q3_biclique_cap

end LeanCH.BR.Factor3aCorePack
