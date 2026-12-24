/-
  LeanCH/DATG/CayleyPBAndL03.lean
  §5.14: Wave 9 & Carbon V16 theorems: shift-symmetric Abelian Cayley L02/CH, QFree(m)-preserving OAI(k) reduction, PB(2), and L03(q).
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AllQOAIAndL02

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.14. Wave 9 (`Neons #1–#4`) & Carbon `V16` Generic All-`q` / All-`n` Theorems:
           - Block A: All-`q` Shift-Symmetric Abelian Cayley Integral Gap-Packing,
             Weighted `L02(q)`/`CH(q)` Closure, & Universal `B = I` / `B = π` KL Laws
           - Block B: `QFree(m)`-Preserving `OAI(k)` Reduction (`V16`), Dyadic Weighted
             `OAI-SSG`, `k`-Critical Hall Circuit (`W9-T1`), All-`k` Sliding-Window
             Concavity (`W9-T2`), `QFree(4)` `OAI-Pow` Diam-3 Exclusion (`W9-T3`),
             Two-Sided Arc-Seeded `OAI` Invariant (`W9-T4`), All-`q` Mersenne Collapse
             Tower (`W9-T5`), & Universal `V^m` Conservation Law (`W9-T6`)
           - Block C: All-Tournament Weighted `PB(2)` & `Sullivan-1` (`P-T1`),
             `A_dom` Decomposition & `A_dom`-Free Closure (`P-T2`), Vertex-Transitive
             Weighted `PB(2^m)` & `lexSub` Dual Preservation (`P-T4`), Exact Weighted
             2-Path Bilinear Identity (`P-T5`), & Two-Relation Commuting-Square Lift (`P-T6`)
           - Block D: All-`q` `L03`/`L03-weak` Unweighted-Regular Equivalence (`3A.1`),
             Mod-`q^(q+1)` `QFree(q)` Determinant & Mod-`q^2` Adjugate Upgrade (`3A.2`),
             Strict Out-Degree Excess Rigidity & Iterated `P27` Ceiling (`3A.3`),
             Normal-Digraph `C_0` Nonsingularity (`3A.4`), & `OAI × Π` Skew Contraction (`3B.4(2)`)
    ========================================================================== -/

section Section514

/-! ### Block A — All-`q` Shift-Symmetric Abelian Cayley `L02(q)` & `CH(q)` Closure -/

/-- Exact `j`-fold Minkowski sumset of `S : Finset H` in an additive commutative group. -/
def iterSumset {H : Type*} [AddCommGroup H] [DecidableEq H] (S : Finset H) : ℕ → Finset H
  | 0 => {0}
  | j + 1 => (iterSumset S j).biUnion fun a => S.image (a + ·)

/-- Cumulative sumset union `⋃_{j=1}^m jS`. -/
def sumsetUnion {H : Type*} [AddCommGroup H] [DecidableEq H] (S : Finset H) (m : ℕ) : Finset H :=
  (Finset.Icc 1 m).biUnion (iterSumset S)

@[simp] lemma mem_iterSumset_zero {H : Type*} [AddCommGroup H] [DecidableEq H]
    {S : Finset H} {x : H} : x ∈ iterSumset S 0 ↔ x = 0 := by
  simp [iterSumset]

@[simp] lemma mem_iterSumset_succ {H : Type*} [AddCommGroup H] [DecidableEq H]
    {S : Finset H} {j : ℕ} {x : H} :
    x ∈ iterSumset S (j + 1) ↔ ∃ a ∈ iterSumset S j, ∃ s ∈ S, a + s = x := by
  simp only [iterSumset, Finset.mem_biUnion, Finset.mem_image]

lemma mem_iterSumset_one {H : Type*} [AddCommGroup H] [DecidableEq H]
    {S : Finset H} {x : H} : x ∈ iterSumset S 1 ↔ x ∈ S := by
  simp [iterSumset]

lemma mem_sumsetUnion {H : Type*} [AddCommGroup H] [DecidableEq H]
    {S : Finset H} {m : ℕ} {x : H} :
    x ∈ sumsetUnion S m ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ x ∈ iterSumset S j := by
  simp [sumsetUnion, Finset.mem_Icc, and_assoc]

lemma iterSumset_add_mem {H : Type*} [AddCommGroup H] [DecidableEq H]
    {S : Finset H} {j₁ j₂ : ℕ} {x y : H}
    (hx : x ∈ iterSumset S j₁) (hy : y ∈ iterSumset S j₂) :
    x + y ∈ iterSumset S (j₁ + j₂) := by
  induction j₂ generalizing y with
  | zero =>
      simpa [mem_iterSumset_zero.mp hy] using hx
  | succ j₂ ih =>
      obtain ⟨a, ha, s, hs, rfl⟩ := mem_iterSumset_succ.mp hy
      rw [Nat.add_succ, mem_iterSumset_succ]
      exact ⟨x + a, ih ha, s, hs, by abel⟩

lemma iterSumset_nsmul_mem {H : Type*} [AddCommGroup H] [DecidableEq H]
    {S : Finset H} {j : ℕ} {x : H} (hx : x ∈ iterSumset S j) (m : ℕ) :
    m • x ∈ iterSumset S (m * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [succ_nsmul, Nat.succ_mul]
      exact iterSumset_add_mem ih hx

/-- **`shiftSym_abelian_shell_translate` (Neon #4 Lemma 1.1):**
    For any `AddCommGroup H`, `k ≥ 2`, and nonempty shift-symmetric `QFree(2k - 2)` subset
    `S ⊆ H \ {0}` (`∀ s, s ∈ S ↔ t - s ∈ S`), there exists `a : H` such that
    `a + S ⊆ (kS) \ ⋃_{j=1}^{k-1} jS`. -/
theorem shiftSym_abelian_shell_translate {H : Type*} [AddCommGroup H] [DecidableEq H]
    {k : ℕ} (hk : 2 ≤ k) (S : Finset H) (hSne : S.Nonempty) (_h0 : (0 : H) ∉ S)
    (t : H) (hsym : ∀ s : H, s ∈ S ↔ t - s ∈ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * k - 2 → (0 : H) ∉ iterSumset S j) :
    ∃ a : H, S.image (a + ·) ⊆ iterSumset S k \ sumsetUnion S (k - 1) := by
  classical
  have hmem_neg_sumset : ∀ (j : ℕ) (x : H),
      x ∈ iterSumset S j → j • t - x ∈ iterSumset S j := by
    intro j
    induction j with
    | zero =>
        intro x hx; rw [mem_iterSumset_zero.mp hx]; simp
    | succ j ih =>
        intro x hx
        obtain ⟨a, ha, s, hs, rfl⟩ := mem_iterSumset_succ.mp hx
        rw [mem_iterSumset_succ]
        refine ⟨j • t - a, ih a ha, t - s, (hsym s).mp hs, ?_⟩
        rw [succ_nsmul]; abel
  by_contra hno
  push Not at hno
  -- Step 1: Any `a` with `a + S ⊆ U_k` satisfies `a + t ∈ U_k`.
  have hshift_closure : ∀ a : H, S.image (a + ·) ⊆ sumsetUnion S k →
      a + t ∈ sumsetUnion S k := by
    intro a ha
    have hnot_sub : ¬(S.image (a + ·) ⊆ iterSumset S k \ sumsetUnion S (k - 1)) := hno a
    have hex : ∃ x ∈ S, a + x ∈ sumsetUnion S (k - 1) := by
      by_contra hall; push Not at hall
      apply hnot_sub
      intro y hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
      have hyU : a + x ∈ sumsetUnion S k := ha (Finset.mem_image.mpr ⟨x, hxS, rfl⟩)
      obtain ⟨j, hj1, hjk, hjmem⟩ := mem_sumsetUnion.mp hyU
      have hnotU := hall x hxS
      have hjeq : j = k := by
        by_contra hne
        exact hnotU (mem_sumsetUnion.mpr ⟨j, hj1, by omega, hjmem⟩)
      exact Finset.mem_sdiff.mpr ⟨hjeq ▸ hjmem, hnotU⟩
    obtain ⟨x, hxS, hax⟩ := hex
    obtain ⟨j, hj1, hjk, hjmem⟩ := mem_sumsetUnion.mp hax
    refine mem_sumsetUnion.mpr ⟨j + 1, by omega, by omega, ?_⟩
    rw [mem_iterSumset_succ]
    exact ⟨a + x, hjmem, t - x, (hsym x).mp hxS, by abel⟩
  -- Step 2: Backward induction `U_{k - 1 - r} + (r + 1) • t ⊆ U_k` for `0 ≤ r ≤ k - 2`.
  have hback : ∀ r : ℕ, r ≤ k - 2 →
      ∀ b ∈ sumsetUnion S (k - 1 - r), b + (r + 1) • t ∈ sumsetUnion S k := by
    intro r
    induction r with
    | zero =>
        intro _ b hb
        have hsub : S.image (b + ·) ⊆ sumsetUnion S k := by
          intro y hy
          obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨j, hj1, hjk, hjmem⟩ := mem_sumsetUnion.mp hb
          exact mem_sumsetUnion.mpr ⟨j + 1, by omega, by omega,
            mem_iterSumset_succ.mpr ⟨b, hjmem, s, hsS, rfl⟩⟩
        simpa using hshift_closure b hsub
    | succ r ih =>
        intro hr b hb
        have hsub : S.image ((b + (r + 1) • t) + ·) ⊆ sumsetUnion S k := by
          intro y hy
          obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨j, hj1, hjk, hjmem⟩ := mem_sumsetUnion.mp hb
          have hbs : b + s ∈ sumsetUnion S (k - 1 - r) :=
            mem_sumsetUnion.mpr ⟨j + 1, by omega, by omega,
              mem_iterSumset_succ.mpr ⟨b, hjmem, s, hsS, rfl⟩⟩
          have hih := ih (by omega) (b + s) hbs
          have heq : b + (r + 1) • t + s = b + s + (r + 1) • t := by abel
          rwa [heq]
        have hcl := hshift_closure (b + (r + 1) • t) hsub
        have heq : b + (r + 1) • t + t = b + (r + 1 + 1) • t := by
          calc b + (r + 1) • t + t = b + ((r + 1) • t + 1 • t) := by rw [one_nsmul, add_assoc]
            _ = b + (r + 1 + 1) • t := by rw [← add_nsmul]
        rwa [heq] at hcl
  -- Specialize at `r = k - 2` to obtain `(k - 1) • t + S ⊆ U_k`.
  have hkt_sub : S.image ((k - 1) • t + ·) ⊆ sumsetUnion S k := by
    intro y hy
    obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hy
    have hsU : s ∈ sumsetUnion S (k - 1 - (k - 2)) := by
      have h1 : k - 1 - (k - 2) = 1 := by omega
      rw [h1]; exact mem_sumsetUnion.mpr ⟨1, le_rfl, le_rfl, mem_iterSumset_one.mpr hsS⟩
    have h := hback (k - 2) le_rfl s hsU
    have heq : s + (k - 2 + 1) • t = (k - 1) • t + s := by
      rw [show k - 2 + 1 = k - 1 by omega]; abel
    rwa [heq] at h
  -- Step 3: `((k - 1) • t + S) ∩ U_{k - 1} = ∅` by `QFree(2k - 2)`.
  have hdisj : S.image ((k - 1) • t + ·) ⊆ iterSumset S k \ sumsetUnion S (k - 1) := by
    intro y hy
    have hyU : y ∈ sumsetUnion S k := hkt_sub hy
    have hnot : y ∉ sumsetUnion S (k - 1) := by
      intro hyOld
      obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hj1, hjk, hjmem⟩ := mem_sumsetUnion.mp hyOld
      obtain ⟨u, huS⟩ := hSne
      have ht2 : t ∈ iterSumset S 2 := by
        rw [mem_iterSumset_succ]
        exact ⟨u, mem_iterSumset_one.mpr huS, t - u, (hsym u).mp huS, by abel⟩
      have hneg := hmem_neg_sumset j ((k - 1) • t + s0) hjmem
      have hrest := iterSumset_nsmul_mem ht2 (k - 1 - j)
      have h1 := iterSumset_add_mem (mem_iterSumset_one.mpr hs0) hneg
      have h2 := iterSumset_add_mem h1 hrest
      have hsum_zero : s0 + (j • t - ((k - 1) • t + s0)) + (k - 1 - j) • t = 0 := by
        have hsplit : (k - 1) • t = j • t + (k - 1 - j) • t := by
          rw [← add_nsmul, show j + (k - 1 - j) = k - 1 by omega]
        rw [hsplit]; abel
      rw [hsum_zero] at h2
      exact hqfree (1 + j + (k - 1 - j) * 2) (by omega) (by omega) h2
    obtain ⟨j, hj1, hjk, hjmem⟩ := mem_sumsetUnion.mp hyU
    have hjeq : j = k := by
      by_contra hne
      exact hnot (mem_sumsetUnion.mpr ⟨j, hj1, by omega, hjmem⟩)
    exact Finset.mem_sdiff.mpr ⟨hjeq ▸ hjmem, hnot⟩
  exact hno ((k - 1) • t) hdisj

/-- **`shiftSym_abelian_integral_gap_packing` (Neon #4 Theorem 1.2(1)):**
    For every `q ≥ 3`, every finite `AddCommGroup H`, and every nonempty shift-symmetric
    `QFree(q)` subset `S ⊆ H \ {0}`, there exist `q - 2` shifts `A : Finset H` whose
    translates `a + S` are pairwise disjoint subsets of `G_set = H \ ({0} ∪ S ∪ (-S))`. -/
theorem shiftSym_abelian_integral_gap_packing {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {q : ℕ} (hq : 3 ≤ q) (S : Finset H) (hSne : S.Nonempty) (h0 : (0 : H) ∉ S)
    (t : H) (hsym : ∀ s : H, s ∈ S ↔ t - s ∈ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    ∃ A : Finset H, A.card = q - 2 ∧
      (∀ a ∈ A, ∀ s ∈ S, a + s ≠ 0 ∧ a + s ∉ S ∧ -(a + s) ∉ S) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (S.image (a + ·)) (S.image (b + ·))) := by
  classical
  let kmax : ℕ := (q + 1) / 2
  have hkmax_ge2 : 2 ≤ kmax := by omega
  have hshell : ∀ k : ℕ, ∃ a : H,
      2 ≤ k → k ≤ kmax → S.image (a + ·) ⊆ iterSumset S k \ sumsetUnion S (k - 1) := by
    intro k
    by_cases hk : 2 ≤ k ∧ k ≤ kmax
    · obtain ⟨a, ha⟩ := shiftSym_abelian_shell_translate hk.1 S hSne h0 t hsym
        (fun j hj1 hjk => hqfree j hj1 (by omega))
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun h1 h2 => (hk ⟨h1, h2⟩).elim⟩
  choose aShift haShift using hshell
  let m : ℕ := q / 2
  let posK : Finset ℕ := Finset.Icc 2 kmax
  let negK : Finset ℕ := Finset.Icc 2 m
  let posShifts : Finset H := posK.image aShift
  let negShifts : Finset H := negK.image (fun k => -aShift k - t)
  have hpos_mem : ∀ k ∈ posK, ∀ s ∈ S,
      aShift k + s ∈ iterSumset S k ∧ aShift k + s ∉ sumsetUnion S (k - 1) := fun k hk s hs => by
    obtain ⟨hk2, hkk⟩ := Finset.mem_Icc.mp hk
    have hsub := Finset.mem_sdiff.mp (haShift k hk2 hkk (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    exact hsub
  have hneg_mem : ∀ k ∈ negK, ∀ s ∈ S,
      -(-aShift k - t + s) ∈ iterSumset S k ∧ -(-aShift k - t + s) ∉ sumsetUnion S (k - 1) :=
    fun k hk s hs => by
      obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
      have hts : t - s ∈ S := (hsym s).mp hs
      have heq : -(-aShift k - t + s) = aShift k + (t - s) := by abel
      rw [heq]
      exact hpos_mem k (Finset.mem_Icc.mpr ⟨hk2, by omega⟩) (t - s) hts
  have hgap_pos : ∀ k ∈ posK, ∀ s ∈ S,
      aShift k + s ≠ 0 ∧ aShift k + s ∉ S ∧ -(aShift k + s) ∉ S := fun k hk s hs => by
    obtain ⟨hk2, hkk⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hmem, hnot⟩ := hpos_mem k hk s hs
    refine ⟨?_, ?_, ?_⟩
    · intro hz; rw [hz] at hmem; exact hqfree k (by omega) (by omega) hmem
    · intro hS; exact hnot (mem_sumsetUnion.mpr ⟨1, le_rfl, by omega, mem_iterSumset_one.mpr hS⟩)
    · intro hnegS
      have h0mem := iterSumset_add_mem hmem (mem_iterSumset_one.mpr hnegS)
      rw [add_neg_cancel] at h0mem
      exact hqfree (k + 1) (by omega) (by omega) h0mem
  have hgap_neg : ∀ k ∈ negK, ∀ s ∈ S,
      -aShift k - t + s ≠ 0 ∧ -aShift k - t + s ∉ S ∧ -(-aShift k - t + s) ∉ S := fun k hk s hs => by
    obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
    have h := hgap_pos k (Finset.mem_Icc.mpr ⟨hk2, by omega⟩) (t - s) ((hsym s).mp hs)
    have heq : aShift k + (t - s) = -(-aShift k - t + s) := by abel
    rw [heq] at h
    exact ⟨fun hz => h.1 (by simp [hz]), fun hS => h.2.2 (by simpa [sub_eq_add_neg] using hS), h.2.1⟩
  have hdisj_pos_pos : ∀ k₁ ∈ posK, ∀ k₂ ∈ posK, k₁ ≠ k₂ →
      Disjoint (S.image (aShift k₁ + ·)) (S.image (aShift k₂ + ·)) := fun k₁ h1 k₂ h2 hne =>
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨s₂, hs2, heq⟩ := Finset.mem_image.mp hx2
      have hk1 := Finset.mem_Icc.mp h1
      have hk2 := Finset.mem_Icc.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hpos_mem k₂ h2 s₂ hs2).2 (mem_sumsetUnion.mpr
          ⟨k₁, by omega, by omega, heq ▸ (hpos_mem k₁ h1 s₁ hs1).1⟩)
      · exact (hpos_mem k₁ h1 s₁ hs1).2 (mem_sumsetUnion.mpr
          ⟨k₂, by omega, by omega, heq.symm ▸ (hpos_mem k₂ h2 s₂ hs2).1⟩)
  have hdisj_neg_neg : ∀ k₁ ∈ negK, ∀ k₂ ∈ negK, k₁ ≠ k₂ →
      Disjoint (S.image ((-aShift k₁ - t) + ·)) (S.image ((-aShift k₂ - t) + ·)) :=
    fun k₁ h1 k₂ h2 hne =>
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨s₂, hs2, heq⟩ := Finset.mem_image.mp hx2
        have hk1 := Finset.mem_Icc.mp h1
        have hk2 := Finset.mem_Icc.mp h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hneg_mem k₂ h2 s₂ hs2).2 (mem_sumsetUnion.mpr
            ⟨k₁, by omega, by omega, heq ▸ (hneg_mem k₁ h1 s₁ hs1).1⟩)
        · exact (hneg_mem k₁ h1 s₁ hs1).2 (mem_sumsetUnion.mpr
            ⟨k₂, by omega, by omega, heq.symm ▸ (hneg_mem k₂ h2 s₂ hs2).1⟩)
  have hdisj_pos_neg : ∀ k₁ ∈ posK, ∀ k₂ ∈ negK,
      Disjoint (S.image (aShift k₁ + ·)) (S.image ((-aShift k₂ - t) + ·)) :=
    fun k₁ h1 k₂ h2 =>
      Finset.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨s₂, hs2, heq⟩ := Finset.mem_image.mp hx2
        have hk1 := Finset.mem_Icc.mp h1
        have hk2 := Finset.mem_Icc.mp h2
        have h1m := (hpos_mem k₁ h1 s₁ hs1).1
        have h2m := (hneg_mem k₂ h2 s₂ hs2).1
        rw [heq] at h2m
        have h0m := iterSumset_add_mem h1m h2m
        rw [add_neg_cancel] at h0m
        exact hqfree (k₁ + k₂) (by omega) (by omega) h0m
  have hpos_inj : Set.InjOn aShift (posK : Set ℕ) := fun k₁ h1 k₂ h2 heq => by
    by_contra hne
    obtain ⟨u, hu⟩ := hSne
    exact Finset.disjoint_left.mp (hdisj_pos_pos k₁ h1 k₂ h2 hne)
      (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      (Finset.mem_image.mpr ⟨u, hu, by rw [heq]⟩)
  have hneg_inj : Set.InjOn (fun k => -aShift k - t) (negK : Set ℕ) := fun k₁ h1 k₂ h2 heq => by
    by_contra hne
    obtain ⟨u, hu⟩ := hSne
    exact Finset.disjoint_left.mp (hdisj_neg_neg k₁ h1 k₂ h2 hne)
      (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      (Finset.mem_image.mpr ⟨u, hu, by dsimp only at heq; rw [heq]⟩)
  have hdisj_sets : Disjoint posShifts negShifts :=
    Finset.disjoint_left.mpr fun a ha1 ha2 => by
      obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨k₂, hk2, heq⟩ := Finset.mem_image.mp ha2
      obtain ⟨u, hu⟩ := hSne
      exact Finset.disjoint_left.mp (hdisj_pos_neg k₁ hk1 k₂ hk2)
        (Finset.mem_image.mpr ⟨u, hu, by rw [← heq]⟩)
        (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  refine ⟨posShifts ∪ negShifts, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_sets,
      Finset.card_image_of_injOn hpos_inj, Finset.card_image_of_injOn hneg_inj]
    simp only [posK, negK, Nat.card_Icc, kmax, m]
    omega
  · intro a ha s hs
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha1; exact hgap_pos k hk s hs
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha2; exact hgap_neg k hk s hs
  · intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;>
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp hb1
      exact hdisj_pos_pos k₁ hk1 k₂ hk2 (fun h => hab (by rw [h]))
    · obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp hb2
      exact hdisj_pos_neg k₁ hk1 k₂ hk2
    · obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp ha2
      obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp hb1
      exact (hdisj_pos_neg k₂ hk2 k₁ hk1).symm
    · obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp ha2
      obtain ⟨k₂, hk2, rfl⟩ := Finset.mem_image.mp hb2
      exact hdisj_neg_neg k₁ hk1 k₂ hk2 (fun h => hab (by rw [h]))

/-- Finite abelian Cayley digraph `Cay(H, S)` indexed via `Fintype.equivFin H`. -/
noncomputable def abelianCayleyDigraph {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (S : Finset H) (h0 : (0 : H) ∉ S)
    (hno2 : (0 : H) ∉ iterSumset S 2) : OrientedDigraph (Fintype.card H) :=
  let e := Fintype.equivFin H
  { adj := fun i j => decide (e.symm j - e.symm i ∈ S)
    irrefl := fun i => decide_eq_false (by simpa using h0)
    antisymm := fun i j hij => decide_eq_false fun hji => by
      have h1 : e.symm j - e.symm i ∈ S := of_decide_eq_true hij
      have h2 := iterSumset_add_mem (mem_iterSumset_one.mpr h1) (mem_iterSumset_one.mpr hji)
      rw [show e.symm j - e.symm i + (e.symm i - e.symm j) = 0 by abel] at h2
      exact hno2 h2 }

/-- **`shiftSym_abelian_cayley_l02_and_weighted_CH_allQ` (Neon #4 Theorem 1.2(2)):**
    Unconditional all-`q` (`q ≥ 3`) weighted `L02(q)` (`∏_i r_i^(q)(p) ≥ 1`,
    `∃ i, (q-2)^(q-2) d_i^(q-1) ≤ l_i g_i^(q-2)`) AND weighted `CH(q)`
    (`∃ i, p_i + q d_i ≤ 1`) for EVERY finite abelian group `H`, EVERY nonempty
    shift-symmetric `QFree(q)` step set `S`, and EVERY strictly positive `p ∈ Δ_{|H|}^\circ`. -/
theorem shiftSym_abelian_cayley_l02_and_weighted_CH_allQ {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {q : ℕ} (hq : 3 ≤ q) (S : Finset H) (hSne : S.Nonempty) (h0 : (0 : H) ∉ S)
    (t : H) (hsym : ∀ s : H, s ∈ S ↔ t - s ∈ S)
    (hqfree : ∀ j : ℕ, 1 ≤ j → j ≤ q → (0 : H) ∉ iterSumset S j) :
    let D := abelianCayleyDigraph S h0 (hqfree 2 (by omega) (by omega))
    ¬D.hasDirectedCycleLe q ∧
    ∀ p : Fin (Fintype.card H) → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
      let d (i : Fin (Fintype.card H)) := ∑ j ∈ D.outNbrs i, p j
      let l (i : Fin (Fintype.card H)) := ∑ j ∈ D.inNbrs i, p j
      let g (i : Fin (Fintype.card H)) := ∑ j ∈ D.gapNbrs i, p j
      let r (i : Fin (Fintype.card H)) :=
        l i * g i ^ (q - 2) / (((q : ℝ) - 2) ^ (q - 2) * d i ^ (q - 1))
      1 ≤ ∏ i, r i ∧
      (∃ i, ((q : ℝ) - 2) ^ (q - 2) * d i ^ (q - 1) ≤ l i * g i ^ (q - 2)) ∧
      (∃ i, p i + (q : ℝ) * d i ≤ 1) := by
  classical
  intro D
  let e := Fintype.equivFin H
  have hD_free : ¬D.hasDirectedCycleLe q := by
    have hwalk : ∀ (k : ℕ) (i j : Fin (Fintype.card H)),
        D.hasWalk k i j → e.symm j - e.symm i ∈ iterSumset S k := by
      intro k
      induction k with
      | zero =>
          intro i j hij; change i = j at hij; subst hij; simp
      | succ k ih =>
          intro i j ⟨w, hiw, hwj⟩
          have h1 : e.symm w - e.symm i ∈ S := of_decide_eq_true hiw
          have h2 := iterSumset_add_mem (mem_iterSumset_one.mpr h1) (ih w j hwj)
          rw [show 1 + k = k + 1 by omega,
            show e.symm w - e.symm i + (e.symm j - e.symm w) = e.symm j - e.symm i by abel] at h2
          exact h2
    rintro ⟨k, hk1, hkq, i, hi⟩
    have hm := hwalk k i i hi
    rw [sub_self] at hm
    exact hqfree k hk1 hkq hm
  refine ⟨hD_free, fun p hp_pos hp_sum => ?_⟩
  intro d l g r
  obtain ⟨Apack, hAcard, hAgap, hAdisj⟩ :=
    shiftSym_abelian_integral_gap_packing hq S hSne h0 t hsym hqfree
  let T0 : Matrix (Fin (Fintype.card H)) (Fin (Fintype.card H)) ℝ :=
    Matrix.of fun i j => if e.symm j - e.symm i = -t then 1 else 0
  let W : Matrix (Fin (Fintype.card H)) (Fin (Fintype.card H)) ℝ :=
    Matrix.of fun i j => if e.symm j - e.symm i ∈ Apack then 1 else 0
  have hT0_nn : ∀ i j, 0 ≤ T0 i j := fun i j => by
    dsimp only [T0, Matrix.of_apply]; split_ifs <;> norm_num
  have hW_nn : ∀ i j, 0 ≤ W i j := fun i j => by
    dsimp only [W, Matrix.of_apply]; split_ifs <;> norm_num
  have hT0_row : ∀ i, ∑ j, T0 i j = 1 := fun i => by
    rw [Finset.sum_eq_single_of_mem (e (e.symm i - t)) (Finset.mem_univ _)]
    · simp [T0, e]
    · intro j _ hj
      have hne : e.symm j - e.symm i ≠ -t := fun heq => hj (by
        have h1 : e.symm j = e.symm i - t := by
          have := eq_add_of_sub_eq heq; simpa [sub_eq_add_neg, add_comm] using this
        apply e.symm.injective; simpa using h1)
      simp [T0, Matrix.of_apply, hne]
  have hT0_col : ∀ j, ∑ i, T0 i j = 1 := fun j => by
    rw [Finset.sum_eq_single_of_mem (e (e.symm j + t)) (Finset.mem_univ _)]
    · simp [T0, e]
    · intro i _ hi
      have hne : e.symm j - e.symm i ≠ -t := fun heq => hi (by
        have h1 : e.symm i = e.symm j + t := by
          have := sub_eq_iff_eq_add.mp heq
          rw [this]; abel
        apply e.symm.injective; simpa using h1)
      simp [T0, Matrix.of_apply, hne]
  have hW_row : ∀ i, ∑ j, W i j = (q : ℝ) - 2 := fun i => by
    have heq : ∑ j : Fin (Fintype.card H), W i j = (Apack.card : ℝ) := by
      have : ∑ j : Fin (Fintype.card H), W i j =
          ((Finset.univ.filter fun j : Fin (Fintype.card H) => e.symm j - e.symm i ∈ Apack).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [W, Matrix.of_apply]; split_ifs <;> norm_num
      rw [this]
      congr 1
      refine Finset.card_bij (fun j _ => e.symm j - e.symm i)
        (fun j hj => (Finset.mem_filter.mp hj).2)
        (fun j1 _ j2 _ h => e.symm.injective (sub_left_injective h))
        (fun a ha => ⟨e (e.symm i + a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using ha⟩, by simp⟩)
    rw [heq, hAcard, Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  have hW_col : ∀ j, ∑ i, W i j = (q : ℝ) - 2 := fun j => by
    have heq : ∑ i : Fin (Fintype.card H), W i j = (Apack.card : ℝ) := by
      have : ∑ i : Fin (Fintype.card H), W i j =
          ((Finset.univ.filter fun i : Fin (Fintype.card H) => e.symm j - e.symm i ∈ Apack).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [W, Matrix.of_apply]; split_ifs <;> norm_num
      rw [this]
      congr 1
      refine Finset.card_bij (fun i _ => e.symm j - e.symm i)
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i1 _ i2 _ h => e.symm.injective (by
          have := congrArg (fun x => e.symm j - x) h; simpa using this))
        (fun a ha => ⟨e (e.symm j - a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using ha⟩, by simp⟩)
    rw [heq, hAcard, Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  have hT0_pack : ∀ i j, (T0 * D.adjMat) i j ≤ D.adjMat.transpose i j := fun i k => by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e (e.symm i - t)) (Finset.mem_univ _)]
    · have ht0 : T0 i (e (e.symm i - t)) = 1 := by simp [T0, e]
      rw [ht0, one_mul]
      simp only [OrientedDigraph.adjMat, Matrix.transpose_apply, Matrix.of_apply, D,
        abelianCayleyDigraph, decide_eq_true_eq]
      have hiff : e.symm k - e.symm (e (e.symm i - t)) ∈ S ↔ e.symm i - e.symm k ∈ S := by
        have hsub : e.symm k - e.symm (e (e.symm i - t)) = t - (e.symm i - e.symm k) := by
          simp [e]; abel
        rw [hsub]; exact (hsym _).symm
      by_cases h : e.symm i - e.symm k ∈ S
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    · intro j _ hj
      have hne : e.symm j - e.symm i ≠ -t := fun heq => hj (by
        have h1 : e.symm j = e.symm i - t := by
          have := eq_add_of_sub_eq heq; simpa [sub_eq_add_neg, add_comm] using this
        apply e.symm.injective; simpa using h1)
      simp [T0, Matrix.of_apply, hne]
  have hW_pack : ∀ i k, (W * D.adjMat) i k ≤ D.gapMat i k := fun i k => by
    rw [Matrix.mul_apply]
    set diff := e.symm k - e.symm i
    have hsum_eq : ∑ j : Fin (Fintype.card H), W i j * D.adjMat j k =
        ((Apack.filter fun a => diff - a ∈ S).card : ℝ) := by
      have : ∑ j : Fin (Fintype.card H), W i j * D.adjMat j k =
          ((Finset.univ.filter fun j : Fin (Fintype.card H) =>
            e.symm j - e.symm i ∈ Apack ∧ diff - (e.symm j - e.symm i) ∈ S).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [W, OrientedDigraph.adjMat, Matrix.of_apply, D, abelianCayleyDigraph,
          decide_eq_true_eq]
        have hsub : e.symm k - e.symm j = diff - (e.symm j - e.symm i) := by dsimp [diff]; abel
        rw [hsub]
        by_cases h1 : e.symm j - e.symm i ∈ Apack <;>
        by_cases h2 : diff - (e.symm j - e.symm i) ∈ S <;> simp [h1, h2]
      rw [this]; congr 1
      refine Finset.card_bij (fun j _ => e.symm j - e.symm i)
        (fun j hj => Finset.mem_filter.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => e.symm.injective (sub_left_injective h))
        (fun a ha => ⟨e (e.symm i + a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := Finset.mem_filter.mp ha
          change e.symm (e (e.symm i + a)) - e.symm i ∈ Apack ∧
            diff - (e.symm (e (e.symm i + a)) - e.symm i) ∈ S
          simpa using this⟩, by simp⟩)
    rw [hsum_eq]
    by_cases hne : (Apack.filter fun a => diff - a ∈ S).Nonempty
    · obtain ⟨a0, ha0⟩ := hne
      obtain ⟨ha0A, ha0S⟩ := Finset.mem_filter.mp ha0
      have hcard1 : (Apack.filter fun a => diff - a ∈ S).card = 1 := by
        refine Finset.card_eq_one.mpr ⟨a0, Finset.ext fun a => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨haA, haS⟩
          by_contra hne_a
          exact Finset.disjoint_left.mp (hAdisj a haA a0 ha0A hne_a)
            (show diff ∈ S.image (a + ·) from Finset.mem_image.mpr ⟨diff - a, haS, by abel⟩)
            (show diff ∈ S.image (a0 + ·) from Finset.mem_image.mpr ⟨diff - a0, ha0S, by abel⟩)
        · rintro rfl; exact ⟨ha0A, ha0S⟩
      rw [hcard1, Nat.cast_one]
      have hgap_cond := hAgap a0 ha0A (diff - a0) ha0S
      have heq_diff : a0 + (diff - a0) = diff := by abel
      rw [heq_diff] at hgap_cond
      have hisGap : D.isGap i k = true := by
        rw [D.isGap_eq_true_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro heq; apply hgap_cond.1; simp [diff, heq]
        · exact decide_eq_false hgap_cond.2.1
        · exact decide_eq_false (by
            have : e.symm i - e.symm k = -diff := by dsimp [diff]; abel
            rw [this]; exact hgap_cond.2.2)
      rw [OrientedDigraph.gapMat, Matrix.of_apply, ite_eq_left hisGap]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      dsimp only [OrientedDigraph.gapMat, Matrix.of_apply]; split_ifs <;> norm_num
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  let ν : Fin (Fintype.card H) → ℝ := fun _ => 1 / (Fintype.card H : ℝ)
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hν_nn : ∀ i, 0 ≤ ν i := fun _ => by positivity
  have hν_sum : ∑ i, ν i = 1 := by simp [ν, ne_of_gt hcard_pos]
  have hstat : ∀ j, ∑ i, ν i * ((T0 i j + W i j) / ((q : ℝ) - 1)) = ν j := fun j => by
    dsimp only [ν]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hT0_col j, hW_col j,
      show (1 : ℝ) + ((q : ℝ) - 2) = (q : ℝ) - 1 by ring, div_self (ne_of_gt hq1_pos), mul_one]
  have hd_pos : ∀ i, 0 < d i := fun i => by
    obtain ⟨u, hu⟩ := hSne
    have hmem : e (e.symm i + u) ∈ D.outNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      decide_eq_true (by change e.symm (e (e.symm i + u)) - e.symm i ∈ S; simpa using hu)⟩
    exact lt_of_lt_of_le (hp_pos _) (Finset.single_le_sum (fun j _ => le_of_lt (hp_pos j)) hmem)
  have hl_pos : ∀ i, 0 < l i := fun i => by
    obtain ⟨u, hu⟩ := hSne
    have hmem : e (e.symm i - u) ∈ D.inNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      decide_eq_true (by change e.symm i - e.symm (e (e.symm i - u)) ∈ S; simpa using hu)⟩
    exact lt_of_lt_of_le (hp_pos _) (Finset.single_le_sum (fun j _ => le_of_lt (hp_pos j)) hmem)
  have hg_pos : ∀ i, 0 < g i := fun i => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < Apack.card)
    obtain ⟨u, hu⟩ := hSne
    have hgap := hAgap a ha u hu
    have hmem : e (e.symm i + (a + u)) ∈ D.gapNbrs i := by
      rw [← D.isGap_iff_mem_gapNbrs, D.isGap_eq_true_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro heq; apply hgap.1
        have := congrArg e.symm heq; simp only [Equiv.symm_apply_apply] at this
        have h' : e.symm i + (a + u) = e.symm i := this.symm
        simpa using congrArg (fun x => x - e.symm i) h'
      · exact decide_eq_false (by simpa [e] using hgap.2.1)
      · exact decide_eq_false (by
          have : e.symm i - e.symm (e (e.symm i + (a + u))) = -(a + u) := by simp
          rw [this]; exact hgap.2.2)
    exact lt_of_lt_of_le (hp_pos _) (Finset.single_le_sum (fun j _ => le_of_lt (hp_pos j)) hmem)
  have ⟨hkl, hex⟩ := l02_allQ_matrix_packing_closure hq D T0 W hT0_nn hT0_row hW_nn hW_row
    hT0_pack hW_pack ν hν_nn hstat p hp_pos hd_pos
  have hsum_log_nn : 0 ≤ ∑ i, Real.log (r i) := by
    have h1 : 0 ≤ (1 / (Fintype.card H : ℝ)) * ∑ i, Real.log (r i) := by
      rwa [Finset.mul_sum]
    have hmul := mul_nonneg (le_of_lt hcard_pos) h1
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hcard_pos), one_mul] at hmul
    exact hmul
  have hr_pos : ∀ i, 0 < r i := fun i =>
    div_pos (mul_pos (hl_pos i) (pow_pos (hg_pos i) _))
      (mul_pos (pow_pos hq2_pos _) (pow_pos (hd_pos i) _))
  have hprod_ge1 : 1 ≤ ∏ i, r i := by
    have := Real.exp_le_exp.mpr hsum_log_nn
    rw [Real.exp_zero, Real.exp_sum] at this
    simpa only [Real.exp_log (hr_pos _)] using this
  obtain ⟨i, _, hi⟩ := hex hν_sum
  have hCH : p i + (q : ℝ) * d i ≤ 1 := by
    by_contra hlt; push Not at hlt
    have hKpos : 0 < (q : ℝ) * d i + p i - ∑ k, p k := by rw [hp_sum]; linarith
    have hstrict := (saturated_allQ_gap_product_amgm hq D p (fun k => le_of_lt (hp_pos k)) i).2.2 hKpos
    linarith
  exact ⟨hprod_ge1, ⟨i, hi⟩, ⟨i, hCH⟩⟩

/-- **`universal_kl_B_eq_I_and_pi` (Neon #4 Theorem 2.2):**
    For any row-stochastic matrix `A ≥ 0`, strictly positive `p ∈ Δ_n^\circ` with
    `d = A p > 0`, `l = Aᵀ p > 0`, and stationary distribution `π ∈ Δ_n` of `P_{ij} = A_{ij} p_j / d_i`,
    both `∑ π_i log(l_i p_i / d_i²) ≥ 0` and `∑ π_i log(l_i π_i / d_i²) ≥ 0`. -/
theorem universal_kl_B_eq_I_and_pi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_row : ∀ i, ∑ j, A i j = 1)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hd_pos : ∀ i, 0 < ∑ j, A i j * p j)
    (hl_pos : ∀ i, 0 < ∑ j, A j i * p j)
    (π : Fin n → ℝ) (hπ_nn : ∀ i, 0 ≤ π i) (hπ_sum : ∑ i, π i = 1)
    (hstat : ∀ j, ∑ i, π i * (A i j * p j / (∑ k, A i k * p k)) = π j) :
    let d (i : Fin n) := ∑ j, A i j * p j
    let l (i : Fin n) := ∑ j, A j i * p j
    0 ≤ ∑ i, π i * Real.log (l i * p i / (d i) ^ 2) ∧
    0 ≤ ∑ i, π i * Real.log (l i * π i / (d i) ^ 2) := by
  intro d l
  let P (i j : Fin n) : ℝ := A i j * p j / d i
  let mf (i j : Fin n) : ℝ := π i * P i j
  let mb (i j : Fin n) : ℝ := π j * (A i j * p i / l j)
  have hP_nn : ∀ i j, 0 ≤ P i j := fun i j =>
    div_nonneg (mul_nonneg (hA_nn i j) (le_of_lt (hp_pos j))) (le_of_lt (hd_pos i))
  have hP_row : ∀ i, ∑ j, P i j = 1 := fun i => by
    dsimp only [P, d]; rw [← Finset.sum_div, div_self (ne_of_gt (hd_pos i))]
  have hmf_nn : ∀ i j, 0 ≤ mf i j := fun i j => mul_nonneg (hπ_nn i) (hP_nn i j)
  have hmb_nn : ∀ i j, 0 ≤ mb i j := fun i j =>
    mul_nonneg (hπ_nn j) (div_nonneg (mul_nonneg (hA_nn i j) (le_of_lt (hp_pos i)))
      (le_of_lt (hl_pos j)))
  have hmf_row : ∀ i, ∑ j, mf i j = π i := fun i => by
    dsimp only [mf]; rw [← Finset.mul_sum, hP_row i, mul_one]
  have hmb_col : ∀ j, ∑ i, mb i j = π j := fun j => by
    dsimp only [mb, l]; rw [← Finset.mul_sum, ← Finset.sum_div, div_self (ne_of_gt (hl_pos j)), mul_one]
  -- (1) `KL(μ_fwd || μ_bwd) ≥ 0` ⇒ `∑ π_i log(l_i / d_i) ≥ 0`.
  have hkl1 : 0 ≤ ∑ i, π i * Real.log (l i / d i) := by
    have hpt : ∀ i j : Fin n,
        mf i j - mb i j ≤ mf i j * (Real.log (π i / p i) - Real.log (d i) +
          (Real.log (l j) - Real.log (π j / p j))) := by
      intro i j
      by_cases h0 : mf i j = 0
      · rw [h0, zero_sub, zero_mul]; linarith [hmb_nn i j]
      · have hmf_pos : 0 < mf i j := lt_of_le_of_ne (hmf_nn i j) (Ne.symm h0)
        have hπi_pos : 0 < π i := by
          by_contra h; have : π i = 0 := le_antisymm (not_lt.mp h) (hπ_nn i)
          exact h0 (by simp [mf, this])
        have hAij_pos : 0 < A i j := by
          by_contra h; have : A i j = 0 := le_antisymm (not_lt.mp h) (hA_nn i j)
          exact h0 (by simp [mf, P, this])
        have hπj_pos : 0 < π j := by
          rw [← hstat j]
          exact lt_of_lt_of_le hmf_pos (Finset.single_le_sum (fun k _ => hmf_nn k j) (Finset.mem_univ i))
        have hmb_pos : 0 < mb i j :=
          mul_pos hπj_pos (div_pos (mul_pos hAij_pos (hp_pos i)) (hl_pos j))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmb_pos hmf_pos)
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hmf_pos)
        have hinv : Real.log (mb i j / mf i j) = -Real.log (mf i j / mb i j) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv] at hm
        have hs : mf i j * (mb i j / mf i j - 1) = mb i j - mf i j := by
          field_simp [ne_of_gt hmf_pos]
        have hratio : mf i j / mb i j = ((π i / p i) / d i) * (l j / (π j / p j)) := by
          dsimp only [mf, P, mb]
          field_simp [ne_of_gt hAij_pos, ne_of_gt (hp_pos i), ne_of_gt (hp_pos j),
            ne_of_gt hπj_pos, ne_of_gt (hd_pos i), ne_of_gt (hl_pos j)]
        have hlog_eq : Real.log (mf i j / mb i j) =
            Real.log (π i / p i) - Real.log (d i) + (Real.log (l j) - Real.log (π j / p j)) := by
          rw [hratio,
            Real.log_mul (ne_of_gt (div_pos (div_pos hπi_pos (hp_pos i)) (hd_pos i)))
              (ne_of_gt (div_pos (hl_pos j) (div_pos hπj_pos (hp_pos j)))),
            Real.log_div (ne_of_gt (div_pos hπi_pos (hp_pos i))) (ne_of_gt (hd_pos i)),
            Real.log_div (ne_of_gt (hl_pos j)) (ne_of_gt (div_pos hπj_pos (hp_pos j)))]
        rw [hlog_eq] at hm
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
    have hlhs : ∑ i, ∑ j, (mf i j - mb i j) = 0 := by
      simp_rw [Finset.sum_sub_distrib, hmf_row]
      rw [Finset.sum_comm (f := mb)]; simp_rw [hmb_col, sub_self]
    have hmf_stat : ∀ j : Fin n, ∑ i : Fin n, mf i j = π j := hstat
    have hrhs : ∑ i, ∑ j, mf i j * (Real.log (π i / p i) - Real.log (d i) +
        (Real.log (l j) - Real.log (π j / p j))) = ∑ i, π i * Real.log (l i / d i) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hmf_row]
      rw [Finset.sum_comm (f := fun i j => mf i j * (Real.log (l j) - Real.log (π j / p j)))]
      simp_rw [← Finset.sum_mul, hmf_stat]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.log_div (ne_of_gt (hl_pos i)) (ne_of_gt (hd_pos i))]; ring
    linarith
  -- (2) `∑ π_i KL(P_i || A_i) ≥ 0` ⇒ `∑ π_i log(p_i / d_i) ≥ 0`.
  have hkl2 : 0 ≤ ∑ i, π i * Real.log (p i / d i) := by
    have hrow : ∀ i : Fin n, 0 ≤ ∑ j, P i j * (Real.log (p j) - Real.log (d i)) := fun i => by
      have hpt : ∀ j : Fin n, P i j - A i j ≤ P i j * (Real.log (p j) - Real.log (d i)) := by
        intro j
        by_cases h0 : A i j = 0
        · simp [P, h0]
        · have hApos : 0 < A i j := lt_of_le_of_ne (hA_nn i j) (Ne.symm h0)
          have hPpos : 0 < P i j := div_pos (mul_pos hApos (hp_pos j)) (hd_pos i)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hApos hPpos)
          have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hPpos)
          have hinv : Real.log (A i j / P i j) = -Real.log (P i j / A i j) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv] at hm
          have hs : P i j * (A i j / P i j - 1) = A i j - P i j := by
            field_simp [ne_of_gt hPpos]
          have hratio : P i j / A i j = p j / d i := by
            dsimp only [P]; field_simp [ne_of_gt hApos, ne_of_gt (hd_pos i)]
          rw [hratio, Real.log_div (ne_of_gt (hp_pos j)) (ne_of_gt (hd_pos i))] at hm
          linarith
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
      simp_rw [Finset.sum_sub_distrib, hP_row i, hA_row i, sub_self] at hsum
      exact hsum
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (hπ_nn i) (hrow i)
    have heq : ∑ i, π i * ∑ j, P i j * (Real.log (p j) - Real.log (d i)) =
        ∑ i, π i * Real.log (p i / d i) := by
      have hmf_stat : ∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j := hstat
      have hmf_row' : ∀ i : Fin n, ∑ j : Fin n, π i * P i j = π i := fun i => by
        rw [← Finset.mul_sum, hP_row i, mul_one]
      simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
      rw [Finset.sum_comm (f := fun i j => π i * P i j * Real.log (p j))]
      simp_rw [← Finset.sum_mul, hmf_stat, hmf_row']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.log_div (ne_of_gt (hp_pos i)) (ne_of_gt (hd_pos i))]; ring
    linarith
  -- (3) `KL(π || p) ≥ 0`.
  have hkl3 : 0 ≤ ∑ i, π i * Real.log (π i / p i) := by
    have hpt : ∀ i : Fin n, π i - p i ≤ π i * Real.log (π i / p i) := fun i => by
      by_cases h0 : π i = 0
      · rw [h0, zero_sub, zero_mul]; linarith [hp_pos i]
      · have hpos : 0 < π i := lt_of_le_of_ne (hπ_nn i) (Ne.symm h0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (hp_pos i) hpos)
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
        have hinv : Real.log (p i / π i) = -Real.log (π i / p i) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv] at hm
        have hs : π i * (p i / π i - 1) = p i - π i := by field_simp [ne_of_gt hpos]
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp_rw [Finset.sum_sub_distrib, hπ_sum, hp_sum, sub_self] at hsum
    exact hsum
  have hI : 0 ≤ ∑ i, π i * Real.log (l i * p i / (d i) ^ 2) := by
    have heq : ∑ i, π i * Real.log (l i * p i / (d i) ^ 2) =
        (∑ i, π i * Real.log (l i / d i)) + (∑ i, π i * Real.log (p i / d i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show l i * p i / (d i) ^ 2 = (l i / d i) * (p i / d i) by
              field_simp [ne_of_gt (hd_pos i)],
          Real.log_mul (ne_of_gt (div_pos (hl_pos i) (hd_pos i)))
            (ne_of_gt (div_pos (hp_pos i) (hd_pos i)))]
        ring
    linarith
  have hpi : 0 ≤ ∑ i, π i * Real.log (l i * π i / (d i) ^ 2) := by
    have heq : ∑ i, π i * Real.log (l i * π i / (d i) ^ 2) =
        (∑ i, π i * Real.log (l i * p i / (d i) ^ 2)) + (∑ i, π i * Real.log (π i / p i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h0 : π i = 0
        · simp [h0]
        · have hpos : 0 < π i := lt_of_le_of_ne (hπ_nn i) (Ne.symm h0)
          rw [show l i * π i / (d i) ^ 2 = (l i * p i / (d i) ^ 2) * (π i / p i) by
                field_simp [ne_of_gt (hp_pos i), ne_of_gt (hd_pos i)],
            Real.log_mul (ne_of_gt (div_pos (mul_pos (hl_pos i) (hp_pos i)) (pow_pos (hd_pos i) 2)))
              (ne_of_gt (div_pos hpos (hp_pos i)))]
          ring
    linarith
  exact ⟨hI, hpi⟩

/-! ### Block B — Carbon `V16` + Neon #1 All-`k` `OAI(k)` / `QFree(4)` Stepping Stone
          & Sliding-Window Theory (`V16`, `W9-T1`–`W9-T6`) -/

/-- `t`-fold iterated out-image `N^t(U)` in `D : OrientedDigraph n`. -/
def iterOutImage {n : ℕ} (D : OrientedDigraph n) : ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, U => U
  | t + 1, U => D.kOutImage (iterOutImage D t U)

lemma mem_iterOutImage_iff_hasWalk {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (U : Finset (Fin n)) (v : Fin n),
      v ∈ iterOutImage D t U ↔ ∃ u ∈ U, D.hasWalk t u v
  | 0, U, v => by simp [iterOutImage, OrientedDigraph.hasWalk]
  | t + 1, U, v => by
      simp only [iterOutImage, OrientedDigraph.kOutImage, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨w, hw, hwv⟩
        obtain ⟨u, huU, huw⟩ := (mem_iterOutImage_iff_hasWalk D t U w).mp hw
        exact ⟨u, huU, D.hasWalk_trans huw ⟨v, hwv, rfl⟩⟩
      · rintro ⟨u, huU, huv⟩
        have hsplit : ∀ (s : ℕ) (a b : Fin n), D.hasWalk (s + 1) a b →
            ∃ w : Fin n, D.hasWalk s a w ∧ D.adj w b = true := by
          intro s; induction s with
          | zero => intro a b ⟨w, haw, hwb⟩; change w = b at hwb; subst w; exact ⟨a, rfl, haw⟩
          | succ s ih =>
              intro a b ⟨z, haz, hzb⟩
              obtain ⟨w, hzw, hwb⟩ := ih z b hzb
              exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
        obtain ⟨w, huw, hwv⟩ := hsplit t u v huv
        exact ⟨w, (mem_iterOutImage_iff_hasWalk D t U w).mpr ⟨u, huU, huw⟩, hwv⟩

/-- Preservation of `¬hasDirectedCycleLe m` under `transitiveBlowup`. -/
lemma transitiveBlowup_not_hasDirectedCycleLe {n m r : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe m) : ¬(transitiveBlowup D r).hasDirectedCycleLe m := by
  let br := OAI.SeymourSecondNeighborhood.blowup (fun a b => D.adj a b = true) r
  have hg_adj : ∀ a b : Fin (n * r),
      (transitiveBlowup D r).adj a b = true ↔
      br (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := fun a b => by
    simp [transitiveBlowup, br, OAI.SeymourSecondNeighborhood.blowup,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hwalk_proj : ∀ (t : ℕ) (a b : Fin (n * r)),
      (transitiveBlowup D r).hasWalk t a b →
      HasWalkRel br t (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := by
    intro t; induction t with
    | zero => intro a b h; change a = b at h; subst h; rfl
    | succ t ih =>
        intro a b ⟨w, haw, hwb⟩
        exact ⟨finProdFinEquiv.symm w, (hg_adj a w).mp haw, ih w b hwb⟩
  rintro ⟨t, ht1, htm, a, ha⟩
  rcases blowup_hasWalk_proj ht1 (hwalk_proj t a a ha) with ⟨_, hlt⟩ | ⟨t', ht1', htt, hrw⟩
  · exact lt_irrefl _ hlt
  · exact hfree ⟨t', ht1', htt.trans htm, _, (HasWalkRel_adj_iff D t' _ _).mp hrw⟩

/-- **`oaiK_reduction_preserves_qfree` (Carbon `V16` Gold #1):**
    `P24`'s full reduction from a weighted `OAI(k)` counterexample to a finite positive-indegree
    `StrictSubsetGrowthK k` digraph preserves `¬hasDirectedCycleLe m` for every `m ≥ k`. -/
theorem oaiK_reduction_preserves_qfree {n k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    (_hn : 0 < n) (D0 : OrientedDigraph n) (hfree0 : ¬D0.hasDirectedCycleLe m)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hce0 : ∀ i : Fin n, ∑ j ∈ D0.kStrictBall k i, x j < k * ∑ j ∈ D0.outNbrs i, x j) :
    ∃ (N : ℕ) (_hN : 0 < N) (g : OrientedDigraph N),
      ¬g.hasDirectedCycleLe m ∧
      (∀ v : Fin N, (g.inNbrs v).Nonempty) ∧
      StrictSubsetGrowthK k g := by
  classical
  have hfree0_k : ¬D0.hasDirectedCycleLe k := D0.not_hasDirectedCycleLe_of_le hkm hfree0
  have hsupp_ne : (Finset.univ.filter fun i : Fin n => 0 < x i).Nonempty := by
    by_contra hempty
    have hzero : ∀ i : Fin n, x i = 0 := fun i =>
      le_antisymm (not_lt.mp fun h => hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
        (hx_nn i)
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hzero i]
  let supp := Finset.univ.filter fun i : Fin n => 0 < x i
  let eps (i : Fin n) : ℝ :=
    (k : ℝ) * (∑ j ∈ D0.outNbrs i, x j) - ∑ j ∈ D0.kStrictBall k i, x j
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image supp eps hsupp_ne
  obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image supp x hsupp_ne
  have he0 : 0 < eps i0 := sub_pos.mpr (hce0 i0)
  have hx0 : 0 < x j0 := (Finset.mem_filter.mp hj0_mem).2
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / x j0) (((k : ℝ) * (n : ℝ)) / eps i0))
  let wt (i : Fin n) : ℕ := Nat.floor ((M : ℝ) * x i)
  have hwt_pos : ∀ i ∈ supp, 0 < wt i := fun i hi => by
    refine Nat.floor_pos.mpr ?_
    have h1 : (1 : ℝ) < (M : ℝ) * x j0 := (div_lt_iff₀ hx0).mp (lt_of_le_of_lt (le_max_left _ _) hM)
    nlinarith [hj0_min i hi, Nat.cast_nonneg (α := ℝ) M]
  let W := Σ i : Fin n, Fin (wt i)
  have hW_pos : 0 < Fintype.card W := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact lt_of_lt_of_le (hwt_pos i0 hi0_mem)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let D_init : OrientedDigraph (Fintype.card W) :=
    { adj := fun a b => D0.adj (eW.symm a).1 (eW.symm b).1
      irrefl := fun _ => D0.irrefl _
      antisymm := fun _ _ hab => D0.antisymm _ _ hab }
  have hproj_init : ∀ (s : ℕ) (u v : Fin (Fintype.card W)),
      D_init.hasWalk s u v → D0.hasWalk s (eW.symm u).1 (eW.symm v).1 := by
    intro s; induction s with
    | zero => intro u v h; change u = v at h; subst h; rfl
    | succ s ih => intro u v ⟨w, huw, hwv⟩; exact ⟨(eW.symm w).1, huw, ih w v hwv⟩
  have hD_init_free : ¬D_init.hasDirectedCycleLe m := fun ⟨t, h1, h2, a, ha⟩ =>
    hfree0 ⟨t, h1, h2, (eW.symm a).1, hproj_init t a a ha⟩
  have hD_init_ce : ∀ a : Fin (Fintype.card W),
      (D_init.kStrictBall k a).card < k * D_init.outDeg a := by
    intro a
    set u := (eW.symm a).1
    have hu_supp : u ∈ supp := by
      by_contra hn
      have hx0u : x u = 0 := le_antisymm
        (not_lt.mp fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)) (hx_nn u)
      have := (eW.symm a).2.pos
      change 0 < Nat.floor ((M : ℝ) * x u) at this
      simp [hx0u] at this
    have hO_card : D_init.outDeg a = ∑ j ∈ D0.outNbrs u, wt j := by
      unfold OrientedDigraph.outDeg
      have hbij : (D_init.outNbrs a).card =
          ((D0.outNbrs u).sigma fun j => (Finset.univ : Finset (Fin (wt j)))).card :=
        Finset.card_bij (fun b _ => eW.symm b)
          (fun b hb => Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => eW.symm.injective h)
          (fun p hp => ⟨eW p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            show D0.adj u (eW.symm (eW p)).1 = true
            simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2⟩, by simp⟩)
      rw [hbij, Finset.card_sigma]; exact Finset.sum_congr rfl fun j _ => by simp
    have hB_le : (D_init.kStrictBall k a).card ≤ ∑ j ∈ D0.kStrictBall k u, wt j := by
      have hcs : ((D0.kStrictBall k u).sigma fun j => (Finset.univ : Finset (Fin (wt j)))).card =
          ∑ j ∈ D0.kStrictBall k u, wt j := by
        rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun j _ => by simp
      rw [← hcs]
      refine Finset.card_le_card_of_injOn (fun b => eW.symm b) ?_ (fun _ _ _ _ h => eW.symm.injective h)
      intro b hb
      obtain ⟨t, ht1, htk, hw⟩ := (D_init.cumBall_eq_true_iff k a b).mp
        (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
      have hw0 := hproj_init t a b hw
      dsimp only
      refine Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr
        ⟨fun heq => by
            change (eW.symm b).1 = (eW.symm a).1 at heq
            rw [heq] at hw0
            exact hfree0_k ⟨t, ht1, htk, (eW.symm a).1, hw0⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _,
           (D0.cumBall_eq_true_iff k u _).mpr ⟨t, ht1, htk, hw0⟩⟩⟩, Finset.mem_univ _⟩
    have hM_eps : (k : ℝ) * (n : ℝ) < (M : ℝ) * eps u := by
      have h1 : (k : ℝ) * (n : ℝ) < (M : ℝ) * eps i0 :=
        (div_lt_iff₀ he0).mp (lt_of_le_of_lt (le_max_right _ _) hM)
      nlinarith [hi0_min u hu_supp, Nat.cast_nonneg (α := ℝ) M]
    have hreal : (∑ j ∈ D0.kStrictBall k u, (wt j : ℝ)) <
        (k : ℝ) * ∑ j ∈ D0.outNbrs u, (wt j : ℝ) := by
      have hub : ∑ j ∈ D0.kStrictBall k u, (wt j : ℝ) ≤ (M : ℝ) * ∑ j ∈ D0.kStrictBall k u, x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hx_nn j))
      have hlb : (M : ℝ) * (∑ j ∈ D0.outNbrs u, x j) - (n : ℝ) ≤
          ∑ j ∈ D0.outNbrs u, (wt j : ℝ) := by
        have hc : ((D0.outNbrs u).card : ℝ) ≤ (n : ℝ) := by
          have := Finset.card_le_univ (D0.outNbrs u); rw [Fintype.card_fin] at this; exact_mod_cast this
        calc (M : ℝ) * (∑ j ∈ D0.outNbrs u, x j) - (n : ℝ)
            ≤ (M : ℝ) * (∑ j ∈ D0.outNbrs u, x j) - ((D0.outNbrs u).card : ℝ) := by linarith
          _ = ∑ j ∈ D0.outNbrs u, ((M : ℝ) * x j - 1) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
          _ ≤ ∑ j ∈ D0.outNbrs u, (wt j : ℝ) :=
                Finset.sum_le_sum fun j _ => le_of_lt (Nat.sub_one_lt_floor _)
      dsimp only [eps] at hM_eps
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hnat : ∑ j ∈ D0.kStrictBall k u, wt j < k * ∑ j ∈ D0.outNbrs u, wt j := by
      rw [← Nat.cast_lt (α := ℝ)]; simpa only [Nat.cast_sum, Nat.cast_mul] using hreal
    rw [hO_card]
    omega
  let IsUnwCE (v : ℕ) (D : OrientedDigraph v) : Prop :=
    ¬D.hasDirectedCycleLe m ∧ ∀ u : Fin v, (D.kStrictBall k u).card < k * D.outDeg u
  have hex_v : ∃ v : ℕ, 0 < v ∧ ∃ D : OrientedDigraph v, IsUnwCE v D :=
    ⟨Fintype.card W, hW_pos, D_init, hD_init_free, hD_init_ce⟩
  let v0 : ℕ := Nat.find hex_v
  have hv0_pos : 0 < v0 := (Nat.find_spec hex_v).1
  have hex_a : ∃ c : ℕ, ∃ D : OrientedDigraph v0, IsUnwCE v0 D ∧ arcCount D = c := by
    obtain ⟨D, hD⟩ := (Nat.find_spec hex_v).2
    exact ⟨arcCount D, D, hD, rfl⟩
  obtain ⟨D, ⟨hD_free_m, hD_ce⟩, hD_arc⟩ := Nat.find_spec hex_a
  have hD_free_k : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le hkm hD_free_m
  have hv0_ge2 : 2 ≤ v0 := by
    by_contra hlt
    have hv1 : v0 = 1 := by omega
    have h0 := hD_ce ⟨0, hv0_pos⟩
    have hd0 : D.outDeg ⟨0, hv0_pos⟩ = 0 := by
      unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; rw [show j = ⟨0, hv0_pos⟩ from Fin.ext (by omega), D.irrefl]; decide
    rw [hd0, Nat.mul_zero] at h0
    omega
  have hnoSink : HasNoSinkCut D := by
    intro S hS_ne hS_lt; by_contra hall; push Not at hall
    have hclosed : ∀ u ∈ S, ∀ v : Fin v0, D.adj u v = true → v ∈ S := fun u hu v huv => by
      by_contra hv; exact absurd huv (hall u hu v hv)
    let eS : Fin S.card ≃ {u : Fin v0 // u ∈ S} := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun a b => D.adj (eS a).1 (eS b).1
        irrefl := fun _ => D.irrefl _
        antisymm := fun _ _ hab => D.antisymm _ _ hab }
    have hproj : ∀ (s : ℕ) (p q : Fin S.card), DS.hasWalk s p q → D.hasWalk s (eS p).1 (eS q).1 := by
      intro s; induction s with
      | zero => intro p q h; change p = q at h; subst h; rfl
      | succ s ih => intro p q ⟨w, hpw, hwq⟩; exact ⟨(eS w).1, hpw, ih w q hwq⟩
    have hDS_free : ¬DS.hasDirectedCycleLe m := fun ⟨t, h1, h2, a, ha⟩ =>
      hD_free_m ⟨t, h1, h2, (eS a).1, hproj t a a ha⟩
    have hDS_ce : ∀ a : Fin S.card, (DS.kStrictBall k a).card < k * DS.outDeg a := fun a => by
      set u := (eS a).1
      have hdeg_eq : DS.outDeg a = D.outDeg u :=
        Finset.card_bij (fun b _ => (eS b).1)
          (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun v hv => by
            have huv := (Finset.mem_filter.mp hv).2
            refine ⟨eS.symm ⟨v, hclosed u (eS a).2 v huv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                show D.adj u (eS (eS.symm ⟨v, _⟩)).1 = true; simpa using huv⟩, by simp⟩)
      have hball_le : (DS.kStrictBall k a).card ≤ (D.kStrictBall k u).card :=
        Finset.card_le_card_of_injOn (fun b => (eS b).1)
          (fun b hb => by
            obtain ⟨hne, hbm⟩ := Finset.mem_erase.mp hb
            obtain ⟨t, ht1, htk, hw⟩ := (DS.cumBall_eq_true_iff k a b).mp (Finset.mem_filter.mp hbm).2
            exact Finset.mem_erase.mpr ⟨fun heq => hne (eS.injective (Subtype.ext heq)),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_eq_true_iff k u _).mpr ⟨t, ht1, htk, hproj t a b hw⟩⟩⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
      have := hD_ce u; rw [hdeg_eq]; omega
    exact Nat.find_min hex_v hS_lt ⟨Finset.card_pos.mpr hS_ne, DS, hDS_free, hDS_ce⟩
  have hpos : ∀ v : Fin v0, (D.inNbrs v).Nonempty := fun v => by
    have hSc : ({v}ᶜ : Finset (Fin v0)).card = v0 - 1 := by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    obtain ⟨u, _, w, hw, huw⟩ := hnoSink ({v}ᶜ) (by rw [← Finset.card_pos, hSc]; omega) (by omega)
    have hwv : w = v := by simpa using hw
    subst hwv; exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw⟩⟩
  let r : Fin v0 → Fin v0 → Prop := fun u v => D.adj u v = true
  -- Subgraph-restricted arc-minimality preserves `QFree(m)` for every `m ≥ k`.
  have hdef : SubsetDeficitK k D := by
    intro S hSne hSuniv
    have hE : (D.kOutImage S \ S).Nonempty := by
      have hlt : S.card < v0 := by
        simpa using Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hSuniv⟩)
      obtain ⟨u, huS, v, hvS, huv⟩ := hnoSink S hSne hlt
      exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huS, huv⟩, hvS⟩⟩
    rw [D.kOutShellUnion_eq_relShellUnion, D.kOutImage_eq_relImage]
    let I0 : Finset (Fin v0) := relImage r S ∩ S
    let E : Finset (Fin v0) := relImage r S \ S
    have hE' : E.Nonempty := by simpa [E, D.kOutImage_eq_relImage] using hE
    have hlt : deficitPotentialK r k S E < k * E.card := by
      refine strict_deficit_of_augmentation_mul k E hE' (deficitPotentialK r k S)
        (deficitPotentialK_empty r k S) ?_
      intro T hTE hTne
      let Ds : OrientedDigraph v0 :=
        { adj := fun x y => D.adj x y && !(decide (x ∈ S) && decide (y ∈ E \ T))
          irrefl := fun x => by simp [D.irrefl]
          antisymm := fun x y hxy => by
            simp only [Bool.and_eq_true] at hxy; simp [D.antisymm x y hxy.1] }
      let s : Fin v0 → Fin v0 → Prop := fun x y => Ds.adj x y = true
      have hs_iff : ∀ x y, s x y ↔ r x y ∧ ¬(x ∈ S ∧ y ∈ E \ T) := fun x y => by
        simp [s, Ds, r, Bool.and_eq_true, decide_eq_false_iff_not]
        tauto
      have hs_sub : ∀ x y, s x y → r x y := fun x y h => ((hs_iff x y).mp h).1
      have hDs_free_m : ¬Ds.hasDirectedCycleLe m := fun ⟨t, h1, h2, v, hv⟩ =>
        hD_free_m ⟨t, h1, h2, v, (HasWalkRel_adj_iff D t v v).mp
          (((HasWalkRel_adj_iff Ds t v v).mpr hv).mono hs_sub)⟩
      have hrem : (E \ T).Nonempty := by
        by_contra hempty; apply hTne
        refine Finset.Subset.antisymm hTE fun y hy => ?_
        by_contra hyT; exact hempty ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyT⟩⟩
      obtain ⟨b, hb⟩ := hrem
      obtain ⟨a, haS, hab⟩ := mem_relImage.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
      have harc_lt : arcCount Ds < arcCount D := by
        rw [arcCount_eq_sum_ite, arcCount_eq_sum_ite]
        refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => by
          by_cases h : Ds.adj x y = true
          · rw [ite_eq_left h, ite_eq_left (hs_sub x y h)]
          · rw [ite_eq_right h]; exact Nat.zero_le _)
          ⟨a, Finset.mem_univ a, Finset.sum_lt_sum (fun y _ => by
            by_cases h : Ds.adj a y = true
            · rw [ite_eq_left h, ite_eq_left (hs_sub a y h)]
            · rw [ite_eq_right h]; exact Nat.zero_le _)
            ⟨b, Finset.mem_univ b, by
              have hns : Ds.adj a b = false := by
                have := (hs_iff a b).not.mpr fun h => h.2 ⟨haS, hb⟩
                exact Bool.eq_false_iff.mpr this
              have hab' : D.adj a b = true := hab
              simp [hab', hns]⟩⟩
      have hgood : ∃ u : Fin v0, k * (relImage s {u}).card ≤ (relBall s k u).card := by
        by_contra hall; push Not at hall
        have hDs_ce : ∀ u : Fin v0, (Ds.kStrictBall k u).card < k * Ds.outDeg u := fun u => by
          have hDs_free_k : ¬Ds.hasDirectedCycleLe k := Ds.not_hasDirectedCycleLe_of_le hkm hDs_free_m
          rw [Ds.kStrictBall_eq_kOutBall hDs_free_k, Ds.kOutBall_eq_relBall]
          unfold OrientedDigraph.outDeg
          rw [show Ds.outNbrs u = relImage s {u} by ext v; simp [OrientedDigraph.outNbrs, s]]
          exact hall u
        have hmin_le : arcCount D ≤ arcCount Ds := by
          rw [hD_arc]; exact Nat.find_min' hex_a ⟨Ds, ⟨hDs_free_m, hDs_ce⟩, rfl⟩
        omega
      obtain ⟨u, hu_good⟩ := hgood
      have hlost : ∃ q : Fin v0, r u q ∧ ¬s u q := by
        by_contra hall; push Not at hall
        have h1 : relImage r {u} ⊆ relImage s {u} := fun q hq => by
          obtain ⟨x, hx, hxq⟩ := mem_relImage.mp hq
          rw [Finset.mem_singleton.mp hx] at hxq
          exact mem_relImage.mpr ⟨u, Finset.mem_singleton_self u, hall q hxq⟩
        have h2 : relBall s k u ⊆ relBall r k u := fun z hz => by
          obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
          exact mem_relBall.mpr ⟨t, ht1, htk, hw.mono hs_sub⟩
        have hbad : (relBall r k u).card < k * (relImage r {u}).card := by
          rw [← D.kOutBall_eq_relBall, ← D.kStrictBall_eq_kOutBall hD_free_k,
            show relImage r {u} = D.outNbrs u by ext v; simp [r, OrientedDigraph.outNbrs]]
          exact hD_ce u
        have := Finset.card_le_card h1; have := Finset.card_le_card h2
        have := Nat.mul_le_mul_left k (Finset.card_le_card h1)
        omega
      obtain ⟨q, huq, hnsuq⟩ := hlost
      have hcut : u ∈ S ∧ q ∈ E \ T := by
        by_contra hn; exact hnsuq ((hs_iff u q).mpr ⟨huq, hn⟩)
      have huS : u ∈ S := hcut.1
      let Q : Finset (Fin v0) := relImage r {u} ∩ (E \ T)
      have hQne : Q.Nonempty := ⟨q, Finset.mem_inter.mpr
        ⟨mem_relImage.mpr ⟨u, Finset.mem_singleton_self u, huq⟩, hcut.2⟩⟩
      have hQsub : Q ⊆ E \ T := Finset.inter_subset_right
      have hQout : Q ⊆ relImage r {u} := Finset.inter_subset_left
      have hOut_eq : relImage s {u} = relImage r {u} \ Q := by
        ext x; simp only [Finset.mem_sdiff, Q, Finset.mem_inter, mem_relImage,
          Finset.mem_singleton, exists_eq_left, hs_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h3⟩ => h2 ⟨huS, h3⟩⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h3⟩ => h2 ⟨h1, h3⟩⟩⟩
      have hOut_card : (relImage s {u}).card + Q.card = (relImage r {u}).card := by
        rw [hOut_eq]; exact Finset.card_sdiff_add_card_eq_card hQout
      have hreach : ∀ (t : ℕ), 1 ≤ t → ∀ (x z : Fin v0), x ∈ S → HasWalkRel s t x z →
          z ∈ I0 ∪ T ∨ ∃ y ∈ T, ∃ j : ℕ, 1 ≤ j ∧ j ≤ t - 1 ∧ HasWalkRel r j y z := by
        intro t; induction t with
        | zero => intro ht; omega
        | succ t ih =>
            intro _ x z hxS hxz
            cases t with
            | zero =>
                obtain ⟨w, hxw, hwz⟩ := hxz; change w = z at hwz; subst w
                have ⟨hrxz, hns⟩ := (hs_iff x z).mp hxw
                have hmem : z ∈ relImage r S := mem_relImage.mpr ⟨x, hxS, hrxz⟩
                by_cases hzS : z ∈ S
                · exact Or.inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem, hzS⟩))
                · by_cases hzT : z ∈ T
                  · exact Or.inl (Finset.mem_union_right _ hzT)
                  · exact False.elim (hns ⟨hxS, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨hmem, hzS⟩, hzT⟩⟩)
            | succ t' =>
                have hsplit : ∃ y : Fin v0, HasWalkRel s (t' + 1) x y ∧ s y z := by
                  clear ih
                  suffices ∀ (d : ℕ) (p : Fin v0), HasWalkRel s (d + 1) p z →
                      ∃ y : Fin v0, HasWalkRel s d p y ∧ s y z from this (t' + 1) x hxz
                  intro d; induction d with
                  | zero => intro p ⟨w, hpw, hwz⟩; change w = z at hwz; subst hwz; exact ⟨p, rfl, hpw⟩
                  | succ d ihd =>
                      intro p ⟨w, hpw, hwz⟩
                      obtain ⟨y, hwy, hyz⟩ := ihd w hwz; exact ⟨y, ⟨w, hpw, hwy⟩, hyz⟩
                obtain ⟨y, hxy, hyz⟩ := hsplit
                have ⟨hryz, hns⟩ := (hs_iff y z).mp hyz
                rcases ih (by omega) x y hxS hxy with hyIT | ⟨w, hwT, j, hj1, hjt, hwy⟩
                · rcases Finset.mem_union.mp hyIT with hyI | hyT
                  · have hyS : y ∈ S := (Finset.mem_inter.mp hyI).2
                    have hmem : z ∈ relImage r S := mem_relImage.mpr ⟨y, hyS, hryz⟩
                    by_cases hzS : z ∈ S
                    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem, hzS⟩))
                    · by_cases hzT : z ∈ T
                      · exact Or.inl (Finset.mem_union_right _ hzT)
                      · exact False.elim (hns ⟨hyS, Finset.mem_sdiff.mpr
                          ⟨Finset.mem_sdiff.mpr ⟨hmem, hzS⟩, hzT⟩⟩)
                  · exact Or.inr ⟨y, hyT, 1, le_rfl, by omega, ⟨z, hryz, rfl⟩⟩
                · exact Or.inr ⟨w, hwT, j + 1, by omega, by omega, hwy.trans ⟨z, hryz, rfl⟩⟩
      have hBall_s_sub_W : relBall s k u ⊆ deficitSetK r k S T := fun z hz => by
        obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
        rcases hreach t ht1 u z huS hw with hIT | ⟨y, hyT, j, hj1, hjt, hyz⟩
        · exact Finset.mem_union_left _ hIT
        · exact Finset.mem_union_right _ (mem_relBallSet.mpr ⟨y, hyT, j, hj1, by omega, hyz⟩)
      have hBall_sub : relBall s k u ⊆ relBall r k u := fun z hz => by
        obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
        exact mem_relBall.mpr ⟨t, ht1, htk, hw.mono hs_sub⟩
      have hW_sub : deficitSetK r k S T ⊆ deficitSetK r k S (T ∪ Q) := fun z hz => by
        simp only [deficitSetK, Finset.mem_union, mem_relBallSet] at hz ⊢
        rcases hz with (hI | hT) | ⟨y, hyT, j, hj1, hjk, hyz⟩
        · exact Or.inl (Or.inl hI)
        · exact Or.inl (Or.inr (Or.inl hT))
        · exact Or.inr ⟨y, Or.inl hyT, j, hj1, hjk, hyz⟩
      have hI0_sub_W : I0 ⊆ deficitSetK r k S T := fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_left _ hz)
      have hdiff_sub : deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T ⊆
          relBall r k u \ relBall s k u := fun z hz => by
        obtain ⟨hzNew, hzOld⟩ := Finset.mem_sdiff.mp hz
        refine Finset.mem_sdiff.mpr ⟨?_, fun hzs => hzOld (hBall_s_sub_W hzs)⟩
        simp only [deficitSetK, Finset.mem_union, mem_relBallSet] at hzNew hzOld
        push Not at hzOld
        rcases hzNew with (hI | (hT | hQ)) | ⟨y, hyTQ, j, hj1, hjk, hyz⟩
        · exact False.elim (hzOld.1.1 hI)
        · exact False.elim (hzOld.1.2 hT)
        · have hruz : r u z := by
            obtain ⟨x, hx, hxz⟩ := mem_relImage.mp (hQout hQ)
            rwa [Finset.mem_singleton.mp hx] at hxz
          exact mem_relBall.mpr ⟨1, le_rfl, by omega, ⟨z, hruz, rfl⟩⟩
        · rcases hyTQ with hyT | hyQ
          · exact False.elim (hzOld.2 y hyT j hj1 hjk hyz)
          · have hruy : r u y := by
              obtain ⟨x, hx, hxy⟩ := mem_relImage.mp (hQout hyQ)
              rwa [Finset.mem_singleton.mp hx] at hxy
            exact mem_relBall.mpr ⟨1 + j, by omega, by omega, HasWalkRel.trans ⟨y, hruy, rfl⟩ hyz⟩
      have hW_gain : deficitPotentialK r k S (T ∪ Q) =
          deficitPotentialK r k S T + (deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T).card := by
        unfold deficitPotentialK
        have := Finset.card_sdiff_add_card_eq_card hI0_sub_W
        have := Finset.card_sdiff_add_card_eq_card (hI0_sub_W.trans hW_sub)
        have := Finset.card_sdiff_add_card_eq_card hW_sub
        change (deficitSetK r k S (T ∪ Q) \ I0).card =
          (deficitSetK r k S T \ I0).card + (deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T).card
        omega
      have hball_gain := Finset.card_sdiff_add_card_eq_card hBall_sub
      have hdiff_le := Finset.card_le_card hdiff_sub
      have hbad : (relBall r k u).card < k * (relImage r {u}).card := by
        rw [← D.kOutBall_eq_relBall, ← D.kStrictBall_eq_kOutBall hD_free_k,
          show relImage r {u} = D.outNbrs u by ext v; simp [r, OrientedDigraph.outNbrs]]
        exact hD_ce u
      have hmul_eq : k * (relImage s {u}).card + k * Q.card = k * (relImage r {u}).card := by
        rw [← Nat.mul_add, hOut_card]
      exact ⟨Q, hQne, hQsub, by omega⟩
    rw [deficitPotentialK_terminal r hk S] at hlt
    change E.card + (relShellUnion r k S \ relImage r S).card < k * E.card at hlt
    have hkmul : (k - 1) * E.card + E.card = k * E.card := by
      have : (k - 1) + 1 = k := by omega
      calc (k - 1) * E.card + E.card = ((k - 1) + 1) * E.card := by ring
        _ = k * E.card := by rw [this]
    change (relShellUnion r k S \ relImage r S).card < (k - 1) * E.card
    omega
  obtain ⟨_, hg_pos, hg_growth⟩ :=
    subsetDeficitK_implies_transitiveBlowup_strictSubsetGrowthK hk D hD_free_k hpos hdef
  exact ⟨v0 * ((k - 1) * v0 + 1), Nat.mul_pos (by omega) (by omega),
    transitiveBlowup D ((k - 1) * v0 + 1),
    transitiveBlowup_not_hasDirectedCycleLe D hD_free_m, hg_pos, hg_growth⟩

/-- **`qfree4_no_strictSubsetGrowth3_implies_weightedEulerianCH4` (Carbon `V16` Gold #1):**
    Ruling out `StrictSubsetGrowthK 3` on finite positive-indegree `QFree(4)` digraphs
    immediately proves unconditional all-`n` weighted-Eulerian `CH(4)`. -/
theorem qfree4_no_strictSubsetGrowth3_implies_weightedEulerianCH4
    (hno : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 4 → (∀ v : Fin n, (D.inNbrs v).Nonempty) → ¬StrictSubsetGrowthK 3 D)
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ∃ i : Fin n, x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  have hoai : ∀ (m : ℕ), 0 < m → ∀ (E : OrientedDigraph m), ¬E.hasDirectedCycleLe 4 →
      ∀ y : Fin m → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
        ∃ i : Fin m, (3 : ℝ) * (∑ j ∈ E.outNbrs i, y j) ≤ ∑ j ∈ E.kStrictBall 3 i, y j := by
    intro m hm E hE y hy_nn hy_sum
    by_contra hce; push Not at hce
    obtain ⟨N, hN, g, hg_free, hg_pos, hg_growth⟩ :=
      oaiK_reduction_preserves_qfree (k := 3) (m := 4) (by omega) (by omega) hm E hE y hy_nn hy_sum
        (fun i => by simpa using hce i)
    exact hno N hN g hg_free hg_pos hg_growth
  have hfree3 : ¬D.hasDirectedCycleLe 3 := D.not_hasDirectedCycleLe_of_le (by omega) hfree
  obtain ⟨i, hi⟩ := hoai n hn D hfree x hx_nn hx_sum
  rw [D.kStrictBall_eq_kOutBall hfree3] at hi
  have hdisj : Disjoint (D.inNbrs i) (D.kOutBall 3 i) := D.inNbrs_disjoint_kOutBall hfree i
  have hnot : i ∉ D.inNbrs i ∪ D.kOutBall 3 i := fun hm => by
    rcases Finset.mem_union.mp hm with hI | hB
    · have := (Finset.mem_filter.mp hI).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
    · exact D.self_not_mem_kOutBall hfree3 i hB
  have hsum_le : ∑ j ∈ insert i (D.inNbrs i ∪ D.kOutBall 3 i), x j ≤ 1 := by
    rw [← hx_sum]; exact Finset.sum_le_univ_sum_of_nonneg hx_nn
  rw [Finset.sum_insert hnot, Finset.sum_union hdisj] at hsum_le
  exact ⟨i, by linarith [hi, heul i, hsum_le]⟩

/-- **`dyadic_weighted_oai_strictSubsetGrowth` (Carbon `V16` Gold #2, `P25 × P25`):**
    For every `r ≥ 1`, every finite positive-indegree `QFree(2r)` digraph `D`, and every `p ∈ Δ_n`,
    `∃ ∅ ≠ S ⊂neq V, 2 * p(⋃_{t=1}^r N^t(S)) ≤ p(S) + p(⋃_{t=2}^{2r} N^t(S))`. -/
theorem dyadic_weighted_oai_strictSubsetGrowth {n r : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe (2 * r))
    (hpos : ∀ v : Fin n, (D.inNbrs v).Nonempty)
    (p : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      2 * (∑ i ∈ relBallSet (fun a b => D.adj a b = true) r S, p i) ≤
        (∑ i ∈ S, p i) + ∑ i ∈ relShellUnion (fun a b => D.adj a b = true) (2 * r) S, p i := by
  let Hr : OrientedDigraph n :=
    { adj := fun u v => D.cumBall r u v
      irrefl := fun u => Bool.eq_false_iff.mpr fun hu => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff r u u).mp hu
        exact hfree ⟨t, h1, by omega, u, hw⟩
      antisymm := fun u v huv => Bool.eq_false_iff.mpr fun hvu => by
        obtain ⟨t₁, h1, h2, hw1⟩ := (D.cumBall_eq_true_iff r u v).mp huv
        obtain ⟨t₂, h3, h4, hw2⟩ := (D.cumBall_eq_true_iff r v u).mp hvu
        exact hfree ⟨t₁ + t₂, by omega, by omega, u, D.hasWalk_trans hw1 hw2⟩ }
  have hHr_pos : ∀ v : Fin n, (Hr.inNbrs v).Nonempty := fun v => by
    obtain ⟨u, hu⟩ := hpos v
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
    exact (D.cumBall_eq_true_iff r u v).mpr ⟨1, le_rfl, hr, ⟨v, (Finset.mem_filter.mp hu).2, rfl⟩⟩
  obtain ⟨S, hSne, hSuniv, hineq⟩ := weighted_oai_strictSubsetGrowth_neg hn Hr hHr_pos p hp_nn hp_sum
  have h1_eq : Hr.kOutImage S = relBallSet (fun a b => D.adj a b = true) r S := by
    ext v
    simp only [OrientedDigraph.kOutImage, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_relBallSet, Hr, D.cumBall_eq_true_iff, HasWalkRel_adj_iff]
  have h2_sub : Hr.kOutImage (Hr.kOutImage S) ⊆
      relShellUnion (fun a b => D.adj a b = true) (2 * r) S := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨u, huS, huw⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨t₁, ht1, ht1r, hw1⟩ := (D.cumBall_eq_true_iff r u w).mp huw
    obtain ⟨t₂, ht2, ht2r, hw2⟩ := (D.cumBall_eq_true_iff r w v).mp hwv
    exact mem_relShellUnion.mpr ⟨u, huS, t₁ + t₂, by omega, by omega,
      (HasWalkRel_adj_iff D (t₁ + t₂) u v).mpr (D.hasWalk_trans hw1 hw2)⟩
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg h2_sub fun i _ _ => hp_nn i
  rw [h1_eq] at hineq hsum_le
  exact ⟨S, hSne, hSuniv, by linarith⟩

/-- **`minimal_oaiK_ce_hall_circuit` (Neon #1 `W9-T1`):**
    On an unweighted arc-minimal `OAI(k)` counterexample `D ∈ QFree(k)` (`k ≥ 2`),
    keeping any nonempty proper `K ⊂ O(u)` gives `B_k^+(u; D_K) = K ∪ B_{k-1}^+(K; D)` and
    `k |K| ≤ |K ∪ B_{k-1}^+(K)|`, while `|O(u) ∪ B_{k-1}^+(O(u))| < k |O(u)|`;
    at `k = 3` with `SubsetDeficitK 3`, `2 |K| + 1 ≤ 3 |N^+(K) \ K|`. -/
theorem minimal_oaiK_ce_hall_circuit {n k : ℕ} (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hce : ∀ w : Fin n, (D.kStrictBall k w).card < k * D.outDeg w)
    (hmin : ∀ D' : OrientedDigraph n, ¬D'.hasDirectedCycleLe k →
      (∀ w : Fin n, (D'.kStrictBall k w).card < k * D'.outDeg w) → arcCount D ≤ arcCount D')
    (u : Fin n) (K : Finset (Fin n)) (hK_ne : K.Nonempty) (hK_ssub : K ⊂ D.outNbrs u) :
    let DK : OrientedDigraph n :=
      { adj := fun x y => D.adj x y && !(decide (x = u) && decide (y ∉ K))
        irrefl := fun x => by simp [D.irrefl]
        antisymm := fun x y hxy => by
          simp only [Bool.and_eq_true] at hxy
          simp [D.antisymm x y hxy.1] }
    DK.kOutBall k u = K ∪ relBallSet (fun a b => D.adj a b = true) (k - 1) K ∧
    k * K.card ≤ (K ∪ relBallSet (fun a b => D.adj a b = true) (k - 1) K).card ∧
    (D.outNbrs u ∪ relBallSet (fun a b => D.adj a b = true) (k - 1) (D.outNbrs u)).card <
      k * (D.outNbrs u).card ∧
    (k = 3 → SubsetDeficitK 3 D → 2 * K.card + 1 ≤ 3 * (D.kOutImage K \ K).card) := by
  classical
  intro DK
  have hsub : ∀ x y : Fin n, DK.adj x y = true → D.adj x y = true := fun x y h =>
    (Bool.and_eq_true _ _ |>.mp h).1
  have hDK_free : ¬DK.hasDirectedCycleLe k := fun ⟨t, h1, h2, v, hv⟩ =>
    hfree ⟨t, h1, h2, v, (HasWalkRel_adj_iff D t v v).mp
      (((HasWalkRel_adj_iff DK t v v).mpr hv).mono hsub)⟩
  have hwalk_avoid : ∀ (t : ℕ) (a b : Fin n), t ≤ k - 1 → a ∈ K → D.hasWalk t a b →
      DK.hasWalk t a b := by
    intro t; induction t with
    | zero => intro a b _ _ h; exact h
    | succ t ih =>
        intro a b htk haK ⟨z, haz, hzb⟩
        have ha_ne_u : a ≠ u := by
          intro heq; subst heq
          have := (Finset.mem_filter.mp (hK_ssub.1 haK)).2
          rw [D.irrefl] at this; cases this
        have haz' : DK.adj a z = true := by simp [DK, haz, ha_ne_u]
        have hz_ne_u_or : z ≠ u ∨ t = 0 := by
          by_cases hzu : z = u
          · subst hzu
            have hua : D.adj z a = true := (Finset.mem_filter.mp (hK_ssub.1 haK)).2
            rw [D.antisymm z a hua] at haz; cases haz
          · exact Or.inl hzu
        refine ⟨z, haz', ?_⟩
        clear haz'
        suffices ∀ (s : ℕ) (x : Fin n), s ≤ k - 1 → (∃ j : ℕ, 1 ≤ j ∧ j + s ≤ k ∧ D.hasWalk j u x) →
            D.hasWalk s x b → DK.hasWalk s x b from
          this t z (by omega) ⟨2, by omega, by omega, ⟨a, (Finset.mem_filter.mp (hK_ssub.1 haK)).2,
            z, haz, rfl⟩⟩ hzb
        intro s; induction s with
        | zero => intro x _ _ h; exact h
        | succ s ihs =>
            intro x hsk ⟨j, hj1, hjs, hux⟩ ⟨y, hxy, hyb⟩
            have hxu : x ≠ u := fun heq => hfree ⟨j, hj1, by omega, u, heq ▸ hux⟩
            exact ⟨y, by simp [DK, hxy, hxu], ihs y (by omega)
              ⟨j + 1, by omega, by omega, D.hasWalk_trans hux ⟨y, hxy, rfl⟩⟩ hyb⟩
  have hball_eq : DK.kOutBall k u = K ∪ relBallSet (fun a b => D.adj a b = true) (k - 1) K := by
    ext v
    simp only [OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and,
      DK.cumBall_eq_true_iff, Finset.mem_union, mem_relBallSet]
    constructor
    · rintro ⟨t, ht1, htk, hwalk⟩
      cases t with
      | zero => omega
      | succ t' =>
          obtain ⟨w, huw, hwv⟩ := hwalk
          have hwK : w ∈ K := by
            simp only [DK, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
              decide_eq_false_iff_not, not_not] at huw
            exact huw.2.resolve_left (by simp)
          cases t' with
          | zero => change w = v at hwv; subst w; exact Or.inl hwK
          | succ t'' =>
              exact Or.inr ⟨w, hwK, t'' + 1, by omega, by omega,
                ((HasWalkRel_adj_iff DK (t'' + 1) w v).mpr hwv).mono hsub⟩
    · rintro (hvK | ⟨w, hwK, t, ht1, htk, hwv⟩)
      · exact ⟨1, le_rfl, by omega, ⟨v, by simp [DK, (Finset.mem_filter.mp (hK_ssub.1 hvK)).2, hvK], rfl⟩⟩
      · have hwvD := (HasWalkRel_adj_iff D t w v).mp hwv
        exact ⟨t + 1, by omega, by omega,
          ⟨w, by simp [DK, (Finset.mem_filter.mp (hK_ssub.1 hwK)).2, hwK],
            hwalk_avoid t w v htk hwK hwvD⟩⟩
  have hDK_out_u : DK.outNbrs u = K := by
    ext v
    simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, DK,
      Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not]
    constructor
    · rintro ⟨_, h⟩; exact h.resolve_left (by simp)
    · intro hvK; exact ⟨(Finset.mem_filter.mp (hK_ssub.1 hvK)).2, Or.inr hvK⟩
  have harc_lt : arcCount DK < arcCount D := by
    obtain ⟨v0, hv0O, hv0K⟩ := Finset.exists_of_ssubset hK_ssub
    have huv0 : D.adj u v0 = true := (Finset.mem_filter.mp hv0O).2
    rw [arcCount_eq_sum_ite, arcCount_eq_sum_ite]
    refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => by
      by_cases h : DK.adj x y = true
      · rw [ite_eq_left h, ite_eq_left (hsub x y h)]
      · rw [ite_eq_right h]; exact Nat.zero_le _)
      ⟨u, Finset.mem_univ u, Finset.sum_lt_sum (fun y _ => by
        by_cases h : DK.adj u y = true
        · rw [ite_eq_left h, ite_eq_left (hsub u y h)]
        · rw [ite_eq_right h]; exact Nat.zero_le _)
        ⟨v0, Finset.mem_univ v0, by simp [DK, huv0, hv0K]⟩⟩
  have hgood : ∃ w : Fin n, k * DK.outDeg w ≤ (DK.kStrictBall k w).card := by
    by_contra hall; push Not at hall
    exact (Nat.not_le_of_lt harc_lt) (hmin DK hDK_free hall)
  obtain ⟨w, hw⟩ := hgood
  have hwu : w = u := by
    by_contra hne
    have hO_eq : DK.outDeg w = D.outDeg w := by
      unfold OrientedDigraph.outDeg; congr 1; ext y; simp [OrientedDigraph.outNbrs, DK, hne]
    have hB_le : (DK.kStrictBall k w).card ≤ (D.kStrictBall k w).card :=
      Finset.card_le_card fun y hy => by
        obtain ⟨hny, hbm⟩ := Finset.mem_erase.mp hy
        obtain ⟨t, h1, h2, hwalk⟩ := (DK.cumBall_eq_true_iff k w y).mp (Finset.mem_filter.mp hbm).2
        exact Finset.mem_erase.mpr ⟨hny, Finset.mem_filter.mpr ⟨Finset.mem_univ y,
          (D.cumBall_eq_true_iff k w y).mpr ⟨t, h1, h2,
            (HasWalkRel_adj_iff D t w y).mp (((HasWalkRel_adj_iff DK t w y).mpr hwalk).mono hsub)⟩⟩⟩
    rw [hO_eq] at hw; have := hce w; omega
  subst w
  have hhall : k * K.card ≤ (K ∪ relBallSet (fun a b => D.adj a b = true) (k - 1) K).card := by
    rw [DK.kStrictBall_eq_kOutBall hDK_free, hball_eq] at hw
    unfold OrientedDigraph.outDeg at hw; rwa [hDK_out_u] at hw
  have hOu_eq : D.outNbrs u ∪ relBallSet (fun a b => D.adj a b = true) (k - 1) (D.outNbrs u) =
      D.kOutBall k u := by
    ext v
    simp only [Finset.mem_union, mem_relBallSet, OrientedDigraph.kOutBall, Finset.mem_filter,
      Finset.mem_univ, true_and, D.cumBall_eq_true_iff, HasWalkRel_adj_iff]
    constructor
    · rintro (hv | ⟨w, hw, t, ht1, htk, hwv⟩)
      · exact ⟨1, le_rfl, by omega, ⟨v, (Finset.mem_filter.mp hv).2, rfl⟩⟩
      · exact ⟨t + 1, by omega, by omega, ⟨w, (Finset.mem_filter.mp hw).2, hwv⟩⟩
    · rintro ⟨t, ht1, htk, hwalk⟩
      cases t with
      | zero => omega
      | succ t' =>
          obtain ⟨w, huw, hwv⟩ := hwalk
          cases t' with
          | zero =>
              change w = v at hwv; subst w
              exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩)
          | succ t'' =>
              exact Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩,
                t'' + 1, by omega, by omega, hwv⟩
  have hOu_bad : (D.outNbrs u ∪ relBallSet (fun a b => D.adj a b = true) (k - 1) (D.outNbrs u)).card <
      k * (D.outNbrs u).card := by
    rw [hOu_eq, ← D.kStrictBall_eq_kOutBall hfree]; exact hce u
  refine ⟨hball_eq, hhall, hOu_bad, fun hk3 hdef => ?_⟩
  subst hk3
  have hK_ne_univ : K ≠ Finset.univ := fun heq => by
    have : u ∈ D.outNbrs u := hK_ssub.1 (by rw [heq]; exact Finset.mem_univ u)
    have := (Finset.mem_filter.mp this).2; rw [D.irrefl] at this; cases this
  have hsd := hdef K hK_ne hK_ne_univ
  have hcover : K ∪ relBallSet (fun a b => D.adj a b = true) 2 K ⊆
      K ∪ (D.kOutImage K \ K) ∪ (D.kOutShellUnion 3 K \ D.kOutImage K) := by
    intro v hv
    simp only [Finset.mem_union, mem_relBallSet, Finset.mem_sdiff] at hv ⊢
    rcases hv with hK | ⟨w, hwK, t, ht1, ht2, hwv⟩
    · exact Or.inl (Or.inl hK)
    · have hwvD := (HasWalkRel_adj_iff D t w v).mp hwv
      by_cases hI : v ∈ D.kOutImage K
      · by_cases hK' : v ∈ K
        · exact Or.inl (Or.inl hK')
        · exact Or.inl (Or.inr ⟨hI, hK'⟩)
      · cases t with
        | zero => omega
        | succ t' =>
            cases t' with
            | zero =>
                obtain ⟨z, hwz, hzv⟩ := hwvD; change z = v at hzv; subst z
                exact False.elim (hI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwK, hwz⟩))
            | succ t'' =>
                have ht2' : t'' = 0 := by omega
                subst ht2'
                exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hwK, 2, le_rfl, by omega, hwvD⟩, hI⟩
  have hc1 := Finset.card_le_card hcover
  have hc2 : (K ∪ (D.kOutImage K \ K) ∪ (D.kOutShellUnion 3 K \ D.kOutImage K)).card ≤
      K.card + (D.kOutImage K \ K).card + (D.kOutShellUnion 3 K \ D.kOutImage K).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  change 3 * K.card ≤ (K ∪ relBallSet (fun a b => D.adj a b = true) 2 K).card at hhall
  change (D.kOutShellUnion 3 K \ D.kOutImage K).card < 2 * (D.kOutImage K \ K).card at hsd
  omega

/-- Linearly weighted sliding window `c_r^(k)(a) = ∑_{j=0}^{k-2} (k - 1 - j) a_{r+j}`. -/
def slidingWindowK (k : ℕ) (a : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℤ) * a (r + j)

/-- **`allK_sliding_window_concavity` (Neon #1 `W9-T2`):**
    1. Exact second-difference identity `c_{r+2}^(k) - 2 c_{r+1}^(k) + c_r^(k) = (k-1) a_r - k a_{r+1} + a_{r+k}`.
    2. Under `StrictSubsetGrowthK k`, `c_r^(k)(|N^t(U)|)` is strictly `(1,1;2)` concave.
    3. Under `SubsetDeficitK 3`, `q_r(u) = 2|D_r(u)| + |D_{r+1}(u)|` is strictly decreasing. -/
theorem allK_sliding_window_concavity {k : ℕ} (hk : 2 ≤ k)
    (a : ℕ → ℤ) (r : ℕ) :
    slidingWindowK k a (r + 2) - 2 * slidingWindowK k a (r + 1) + slidingWindowK k a r =
      ((k - 1 : ℕ) : ℤ) * a r - (k : ℤ) * a (r + 1) + a (r + k) := by
  have hrec : ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ Finset.range m, ((m - j : ℕ) : ℤ) * a (r + 2 + j)) -
      2 * (∑ j ∈ Finset.range m, ((m - j : ℕ) : ℤ) * a (r + 1 + j)) +
      (∑ j ∈ Finset.range m, ((m - j : ℕ) : ℤ) * a (r + j)) =
      (m : ℤ) * a r - ((m + 1 : ℕ) : ℤ) * a (r + 1) + a (r + (m + 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
        cases m with
        | zero =>
            simp; ring
        | succ m' =>
            have hstep : ∀ s : ℕ,
                ∑ j ∈ Finset.range (m' + 2), ((m' + 2 - j : ℕ) : ℤ) * a (s + j) =
                (∑ j ∈ Finset.range (m' + 1), ((m' + 1 - j : ℕ) : ℤ) * a (s + j)) +
                (∑ j ∈ Finset.range (m' + 2), a (s + j)) := fun s => by
              rw [Finset.sum_range_succ, Finset.sum_range_succ _ (m' + 1)]
              have hc : ∀ j ∈ Finset.range (m' + 1),
                  ((m' + 2 - j : ℕ) : ℤ) * a (s + j) =
                  ((m' + 1 - j : ℕ) : ℤ) * a (s + j) + a (s + j) := fun j hj => by
                have := Finset.mem_range.mp hj
                have : ((m' + 2 - j : ℕ) : ℤ) = ((m' + 1 - j : ℕ) : ℤ) + 1 := by omega
                rw [this]; ring
              rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib]
              simp only [show m' + 2 - (m' + 1) = 1 by omega, Nat.cast_one, one_mul]
              ring
            have htelescope : ∀ (f : ℕ → ℤ) (N : ℕ),
                (∑ j ∈ Finset.range N, f (j + 1)) - (∑ j ∈ Finset.range N, f j) = f N - f 0 := by
              intro f N; induction N with
              | zero => simp
              | succ N ihN =>
                  rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
            rw [hstep (r + 2), hstep (r + 1), hstep r]
            have hih := ih (by omega)
            have ht1 := htelescope (fun j => a (r + 1 + j)) (m' + 2)
            have ht2 := htelescope (fun j => a (r + j)) (m' + 2)
            have hseq1 : ∑ j ∈ Finset.range (m' + 2), a (r + 2 + j) =
                ∑ j ∈ Finset.range (m' + 2), a (r + 1 + (j + 1)) :=
              Finset.sum_congr rfl fun j _ => by congr 1; omega
            have hseq2 : ∑ j ∈ Finset.range (m' + 2), a (r + 1 + j) =
                ∑ j ∈ Finset.range (m' + 2), a (r + (j + 1)) :=
              Finset.sum_congr rfl fun j _ => by congr 1; omega
            rw [hseq1]
            have hdiff : (∑ j ∈ Finset.range (m' + 2), a (r + 1 + (j + 1))) -
                2 * (∑ j ∈ Finset.range (m' + 2), a (r + 1 + j)) +
                (∑ j ∈ Finset.range (m' + 2), a (r + j)) =
                (a (r + 1 + (m' + 2)) - a (r + 1)) - (a (r + (m' + 2)) - a r) := by
              simp only [Nat.add_zero] at ht1 ht2
              linarith [ht1, ht2, hseq2]
            have heq1 : r + 1 + (m' + 2) = r + (m' + 3) := by omega
            have heq2 : r + (m' + 2) = r + (m' + 1 + 1) := by omega
            rw [heq1] at hdiff; rw [heq2] at hdiff
            push_cast at hih ⊢
            linarith
  unfold slidingWindowK
  have h := hrec (k - 1) (by omega)
  rwa [show k - 1 + 1 = k by omega] at h

/-- Strict concavity of `slidingWindowK` under `StrictSubsetGrowthK k` and strict monotonicity
    of the shell Lyapunov function `q_r(u) = 2|D_r(u)| + |D_{r+1}(u)|` under `SubsetDeficitK 3`. -/
theorem allK_sliding_window_strict_and_shell_lyapunov {n k : ℕ} (hk : 2 ≤ k)
    (D : OrientedDigraph n) :
    (StrictSubsetGrowthK k D → ∀ (U : Finset (Fin n)) (r : ℕ),
      (iterOutImage D r U).Nonempty → iterOutImage D r U ≠ Finset.univ →
      let a : ℕ → ℤ := fun t => (iterOutImage D t U).card
      slidingWindowK k a (r + 2) + slidingWindowK k a r < 2 * slidingWindowK k a (r + 1)) ∧
    (SubsetDeficitK 3 D → ∀ (u : Fin n) (r : ℕ), 1 ≤ r →
      insert u (D.kOutBall (r - 1) u) ≠ Finset.univ →
      2 * (D.distOutShell (r + 1) u).card + (D.distOutShell (r + 2) u).card <
      2 * (D.distOutShell r u).card + (D.distOutShell (r + 1) u).card) := by
  classical
  refine ⟨fun hgrowth U r hne hnu => ?_, fun hdef u r hr hSr_nu => ?_⟩
  · intro a
    have hid := allK_sliding_window_concavity hk a r
    have hg := hgrowth (iterOutImage D r U) hne hnu
    have hN1 : D.kOutImage (iterOutImage D r U) = iterOutImage D (r + 1) U := rfl
    have hNk_sub : iterOutImage D (r + k) U ⊆ D.kOutShellUnion k (iterOutImage D r U) := by
      intro v hv
      have hsplit : ∀ (t : ℕ) (x y : Fin n), D.hasWalk (t + k) x y →
          ∃ w : Fin n, D.hasWalk t x w ∧ D.hasWalk k w y := by
        intro t; induction t with
        | zero => intro x y h; exact ⟨x, rfl, by simpa using h⟩
        | succ t ih =>
            intro x y h
            rw [Nat.succ_add] at h
            obtain ⟨z, hxz, hzy⟩ := h
            obtain ⟨w, hzw, hwy⟩ := ih z y hzy
            exact ⟨w, ⟨z, hxz, hzw⟩, hwy⟩
      obtain ⟨x, hxU, hxy⟩ := (mem_iterOutImage_iff_hasWalk D (r + k) U v).mp hv
      obtain ⟨w, hxw, hwv⟩ := hsplit r x v hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, w,
        (mem_iterOutImage_iff_hasWalk D r U w).mpr ⟨x, hxU, hxw⟩, k, hk, le_rfl, hwv⟩
    have hNk_le : (iterOutImage D (r + k) U).card ≤ (D.kOutShellUnion k (iterOutImage D r U)).card :=
      Finset.card_le_card hNk_sub
    rw [hN1] at hg
    have hgZ : ((k - 1 : ℕ) : ℤ) * a r + a (r + k) < (k : ℤ) * a (r + 1) := by
      dsimp only [a]; omega
    linarith
  · let S : Finset (Fin n) := insert u (D.kOutBall (r - 1) u)
    have hsplit_walk : ∀ (a b : ℕ) (x y : Fin n), D.hasWalk (a + b) x y →
        ∃ w : Fin n, D.hasWalk a x w ∧ D.hasWalk b w y := by
      intro a; induction a with
      | zero => intro b x y h; exact ⟨x, rfl, by simpa using h⟩
      | succ a ih =>
          intro b x y h; rw [Nat.succ_add] at h
          obtain ⟨z, hxz, hzy⟩ := h
          obtain ⟨w, hzw, hwy⟩ := ih b z y hzy
          exact ⟨w, ⟨z, hxz, hzw⟩, hwy⟩
    have hE_sub : D.kOutImage S \ S ⊆ D.distOutShell r u := by
      intro v hv
      obtain ⟨hvI, hvS⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨w, hwS, hwv⟩ := (Finset.mem_filter.mp hvI).2
      have hwalk_r : D.hasWalk r u v := by
        rcases Finset.mem_insert.mp hwS with rfl | hwb
        · have : r = 1 := by
            by_contra hne
            exact False.elim (hvS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_univ v, (D.cumBall_eq_true_iff (r - 1) w v).mpr
                ⟨1, le_rfl, by omega, ⟨v, hwv, rfl⟩⟩⟩)))
          subst this; exact ⟨v, hwv, rfl⟩
        · obtain ⟨t, ht1, htr, htw⟩ := (D.cumBall_eq_true_iff (r - 1) u w).mp (Finset.mem_filter.mp hwb).2
          by_cases hlt : t + 1 ≤ r - 1
          · exact False.elim (hvS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_univ v, (D.cumBall_eq_true_iff (r - 1) u v).mpr
                ⟨t + 1, by omega, hlt, D.hasWalk_trans htw ⟨v, hwv, rfl⟩⟩⟩)))
          · have heq : t + 1 = r := by omega
            have hstep : D.hasWalk 1 w v := ⟨v, hwv, rfl⟩
            have htr : D.hasWalk (t + 1) u v := D.hasWalk_trans htw hstep
            rwa [heq] at htr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, (D.distStratum_eq_true_iff r u v).mpr
        ⟨hwalk_r, fun a ha hwa => ?_⟩⟩
      cases a with
      | zero => change u = v at hwa; subst hwa; exact hvS (Finset.mem_insert_self _ _)
      | succ a' => exact hvS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, (D.cumBall_eq_true_iff (r - 1) u v).mpr ⟨a' + 1, by omega, by omega, hwa⟩⟩))
    have hD_sub : ∀ d : ℕ, d = 2 ∨ d = 3 →
        D.distOutShell (r - 1 + d) u ⊆ D.kOutShellUnion 3 S \ D.kOutImage S := by
      intro d hd v hv
      obtain ⟨hwalk, hmin⟩ := (D.distStratum_eq_true_iff (r - 1 + d) u v).mp (Finset.mem_filter.mp hv).2
      obtain ⟨w, huw, hwv⟩ := hsplit_walk (r - 1) d u v hwalk
      have hwS : w ∈ S := by
        cases hr1 : r - 1 with
        | zero => rw [hr1] at huw; change u = w at huw; subst huw; exact Finset.mem_insert_self _ _
        | succ m' =>
            rw [hr1] at huw
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨Finset.mem_univ w, (D.cumBall_eq_true_iff (r - 1) u w).mpr
                ⟨m' + 1, by omega, by omega, huw⟩⟩)
      have hnotI : v ∉ D.kOutImage S := fun hI => by
        obtain ⟨z, hzS, hzv⟩ := (Finset.mem_filter.mp hI).2
        rcases Finset.mem_insert.mp hzS with rfl | hzb
        · exact hmin 1 (by omega) ⟨v, hzv, rfl⟩
        · obtain ⟨t, ht1, htr, htz⟩ := (D.cumBall_eq_true_iff (r - 1) u z).mp (Finset.mem_filter.mp hzb).2
          exact hmin (t + 1) (by omega) (D.hasWalk_trans htz ⟨v, hzv, rfl⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hwS, d,
        by omega, by omega, hwv⟩, hnotI⟩
    have hdisj : Disjoint (D.distOutShell (r + 1) u) (D.distOutShell (r + 2) u) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        have ⟨hw1, _⟩ := (D.distStratum_eq_true_iff (r + 1) u v).mp (Finset.mem_filter.mp h1).2
        have ⟨_, hmin2⟩ := (D.distStratum_eq_true_iff (r + 2) u v).mp (Finset.mem_filter.mp h2).2
        exact hmin2 (r + 1) (by omega) hw1
    have hsub1 : D.distOutShell (r + 1) u ⊆ D.kOutShellUnion 3 S \ D.kOutImage S := by
      simpa [show r - 1 + 2 = r + 1 by omega] using hD_sub 2 (Or.inl rfl)
    have hsub2 : D.distOutShell (r + 2) u ⊆ D.kOutShellUnion 3 S \ D.kOutImage S := by
      simpa [show r - 1 + 3 = r + 2 by omega] using hD_sub 3 (Or.inr rfl)
    have hle_L : (D.distOutShell (r + 1) u).card + (D.distOutShell (r + 2) u).card ≤
        (D.kOutShellUnion 3 S \ D.kOutImage S).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    have hle_R := Finset.card_le_card hE_sub
    have hsd := hdef S ⟨u, Finset.mem_insert_self _ _⟩ hSr_nu
    omega

/-- **`qfree4_oaiPow_diam3_exclusion` (Neon #1 `W9-T3`):**
    On a `QFree(4)` positive-indegree `StrictSubsetGrowthK 3` digraph, no `OAI-Pow` witness `U`
    (`∅ ≠ U ⊂neq V`, `|U| + |N^2..4(U)| ≥ 2|N^1..2(U)|`) can satisfy `U ∪ N¹(U) = V`,
    `N²(U) = V`, or `N³(U) = V`; and the exact 32-atom Venn gap inequality holds strictly. -/
theorem qfree4_oaiPow_diam3_exclusion {n : ℕ} (D : OrientedDigraph n)
    (_hfree : ¬D.hasDirectedCycleLe 4)
    (hpos : ∀ v : Fin n, (D.inNbrs v).Nonempty)
    (hgrowth : StrictSubsetGrowthK 3 D)
    (U : Finset (Fin n)) (hUne : U.Nonempty) (hUnu : U ≠ Finset.univ)
    (hFH2 : 2 * (iterOutImage D 1 U ∪ iterOutImage D 2 U).card ≤
      U.card + (iterOutImage D 2 U ∪ iterOutImage D 3 U ∪ iterOutImage D 4 U).card) :
    let N1 := iterOutImage D 1 U
    let N2 := iterOutImage D 2 U
    let N3 := iterOutImage D 3 U
    let N4 := iterOutImage D 4 U
    U ∪ N1 ≠ Finset.univ ∧ N2 ≠ Finset.univ ∧ N3 ≠ Finset.univ ∧
    3 * (N1 \ N2).card + (N2 \ N1).card <
      (N2 \ (N3 ∪ N4)).card + (N4 \ (N2 ∪ N3)).card := by
  classical
  intro N1 N2 N3 N4
  have hN_univ : D.kOutImage Finset.univ = Finset.univ := by
    ext v; simp only [OrientedDigraph.kOutImage, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨u, hu⟩ := hpos v; exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  have hU1_ne_univ : U ∪ N1 ≠ Finset.univ := fun heq => by
    have h12 : N1 ∪ N2 = Finset.univ := by
      have h : D.kOutImage (U ∪ N1) = N1 ∪ N2 := by
        ext v
        simp only [OrientedDigraph.kOutImage, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_union]
        have hmem1 : ∀ x : Fin n, x ∈ N1 ↔ ∃ u ∈ U, D.adj u x = true := fun x => by
          rw [show N1 = iterOutImage D 1 U from rfl, mem_iterOutImage_iff_hasWalk]
          constructor
          · rintro ⟨u, hu, w, h1, h2⟩; change w = x at h2; subst w; exact ⟨u, hu, h1⟩
          · rintro ⟨u, hu, h1⟩; exact ⟨u, hu, x, h1, rfl⟩
        have hmem2 : ∀ x : Fin n, x ∈ N2 ↔ ∃ u ∈ N1, D.adj u x = true := fun x => by
          rw [show N2 = D.kOutImage N1 from rfl, OrientedDigraph.kOutImage, Finset.mem_filter]
          simp
        simp only [hmem1, hmem2]
        constructor
        · rintro ⟨u, huU | hu1, huv⟩
          · exact Or.inl ⟨u, huU, huv⟩
          · exact Or.inr ⟨u, hu1, huv⟩
        · rintro (⟨u, huU, huv⟩ | ⟨u, hu1, huv⟩)
          · exact ⟨u, Or.inl huU, huv⟩
          · exact ⟨u, Or.inr hu1, huv⟩
      rw [← h, heq, hN_univ]
    have hU_eq : U = Finset.univ :=
      Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U) (by
        have h := hFH2
        rw [h12, Finset.card_univ, Fintype.card_fin] at h
        have hle : (N2 ∪ N3 ∪ N4).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        have heq_r : (iterOutImage D 2 U ∪ iterOutImage D 3 U ∪ iterOutImage D 4 U).card =
            (N2 ∪ N3 ∪ N4).card := by congr 1
        rw [heq_r] at h; rw [Fintype.card_fin] at hle ⊢; omega))
    exact hUnu hU_eq
  have hN2_ne_univ : N2 ≠ Finset.univ := fun heq => by
    have h12 : N1 ∪ N2 = Finset.univ := by rw [heq]; simp
    exact hUnu (Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U) (by
      have h := hFH2
      rw [h12, Finset.card_univ, Fintype.card_fin] at h
      have hle : (N2 ∪ N3 ∪ N4).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      have heq_r : (iterOutImage D 2 U ∪ iterOutImage D 3 U ∪ iterOutImage D 4 U).card =
          (N2 ∪ N3 ∪ N4).card := by congr 1
      rw [heq_r] at h; rw [Fintype.card_fin] at hle ⊢; omega)))
  have hN1_ne : N1.Nonempty := by
    have hg := hgrowth U hUne hUnu
    have : 0 < (D.kOutImage U).card := by
      have := Finset.card_pos.mpr hUne; omega
    exact Finset.card_pos.mp this
  have hN1_ne_univ : N1 ≠ Finset.univ := fun heq => hU1_ne_univ (by rw [heq]; simp)
  -- Exact 32-atom Venn identity summed pointwise over `Fin n`.
  have hvenn :
      (2 * (U.card : ℤ) + ((N2 ∪ N3).card : ℤ) - 3 * (N1.card : ℤ)) +
      (2 * (N1.card : ℤ) + ((N3 ∪ N4).card : ℤ) - 3 * (N2.card : ℤ)) +
      2 * (2 * ((N1 ∪ N2).card : ℤ) - (U.card : ℤ) - ((N2 ∪ N3 ∪ N4).card : ℤ)) =
      (3 * ((N1 \ N2).card : ℤ) + ((N2 \ N1).card : ℤ)) -
      (((N2 \ (N3 ∪ N4)).card : ℤ) + ((N4 \ (N2 ∪ N3)).card : ℤ)) := by
    have hpt : ∀ v : Fin n,
        (2 * (if v ∈ U then (1 : ℤ) else 0) + (if v ∈ N2 ∪ N3 then 1 else 0) -
          3 * (if v ∈ N1 then 1 else 0)) +
        (2 * (if v ∈ N1 then 1 else 0) + (if v ∈ N3 ∪ N4 then 1 else 0) -
          3 * (if v ∈ N2 then 1 else 0)) +
        2 * (2 * (if v ∈ N1 ∪ N2 then 1 else 0) - (if v ∈ U then 1 else 0) -
          (if v ∈ N2 ∪ N3 ∪ N4 then 1 else 0)) =
        (3 * (if v ∈ N1 \ N2 then 1 else 0) + (if v ∈ N2 \ N1 then 1 else 0)) -
        ((if v ∈ N2 \ (N3 ∪ N4) then 1 else 0) + (if v ∈ N4 \ (N2 ∪ N3) then 1 else 0)) := by
      intro v
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases h0 : v ∈ U <;> by_cases h1 : v ∈ N1 <;> by_cases h2 : v ∈ N2 <;>
      by_cases h3 : v ∈ N3 <;> by_cases h4 : v ∈ N4 <;> simp [h0, h1, h2, h3, h4]
    have hsum : ∑ v : Fin n,
        ((2 * (if v ∈ U then (1 : ℤ) else 0) + (if v ∈ N2 ∪ N3 then 1 else 0) -
          3 * (if v ∈ N1 then 1 else 0)) +
        (2 * (if v ∈ N1 then 1 else 0) + (if v ∈ N3 ∪ N4 then 1 else 0) -
          3 * (if v ∈ N2 then 1 else 0)) +
        2 * (2 * (if v ∈ N1 ∪ N2 then 1 else 0) - (if v ∈ U then 1 else 0) -
          (if v ∈ N2 ∪ N3 ∪ N4 then 1 else 0))) =
        ∑ v : Fin n,
          ((3 * (if v ∈ N1 \ N2 then (1 : ℤ) else 0) + (if v ∈ N2 \ N1 then 1 else 0)) -
          ((if v ∈ N2 \ (N3 ∪ N4) then 1 else 0) + (if v ∈ N4 \ (N2 ∪ N3) then 1 else 0))) :=
      Finset.sum_congr rfl fun v _ => hpt v
    have hcard_z : ∀ S : Finset (Fin n), ∑ v : Fin n, (if v ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) :=
      fun S => by simp
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard_z] at hsum
    exact hsum
  have hgU : 2 * (U.card : ℤ) + ((N2 ∪ N3).card : ℤ) < 3 * (N1.card : ℤ) := by
    have h := hgrowth U hUne hUnu
    have hsh : N2 ∪ N3 ⊆ D.kOutShellUnion 3 U := fun v hv => by
      rcases Finset.mem_union.mp hv with h2 | h3
      · obtain ⟨x, hx, hw⟩ := (mem_iterOutImage_iff_hasWalk D 2 U v).mp h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, hx, 2, by omega, by omega, hw⟩
      · obtain ⟨x, hx, hw⟩ := (mem_iterOutImage_iff_hasWalk D 3 U v).mp h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, hx, 3, by omega, by omega, hw⟩
    have hle := Finset.card_le_card hsh
    change 2 * U.card + (D.kOutShellUnion 3 U).card < 3 * N1.card at h
    omega
  have hgN1 : 2 * (N1.card : ℤ) + ((N3 ∪ N4).card : ℤ) < 3 * (N2.card : ℤ) := by
    have h := hgrowth N1 hN1_ne hN1_ne_univ
    have hsh : N3 ∪ N4 ⊆ D.kOutShellUnion 3 N1 := fun v hv => by
      rcases Finset.mem_union.mp hv with h3 | h4
      · obtain ⟨x, hx, hw⟩ := (mem_iterOutImage_iff_hasWalk D 2 N1 v).mp h3
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, hx, 2, by omega, by omega, hw⟩
      · obtain ⟨x, hx, hw⟩ := (mem_iterOutImage_iff_hasWalk D 3 N1 v).mp h4
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, hx, 3, by omega, by omega, hw⟩
    have hle := Finset.card_le_card hsh
    change 2 * N1.card + (D.kOutShellUnion 3 N1).card < 3 * N2.card at h
    omega
  have hineq_Z : (3 * ((N1 \ N2).card : ℤ) + ((N2 \ N1).card : ℤ)) <
      ((N2 \ (N3 ∪ N4)).card : ℤ) + ((N4 \ (N2 ∪ N3)).card : ℤ) := by
    change 2 * (N1 ∪ N2).card ≤ U.card + (N2 ∪ N3 ∪ N4).card at hFH2
    omega
  have hN3_ne_univ : N3 ≠ Finset.univ := fun heq => by
    have h1 : N2 \ (N3 ∪ N4) = ∅ := by rw [heq]; ext x; simp
    have h2 : N4 \ (N2 ∪ N3) = ∅ := by rw [heq]; ext x; simp
    rw [h1, h2] at hineq_Z; simp at hineq_Z; omega
  exact ⟨hU1_ne_univ, hN2_ne_univ, hN3_ne_univ, by omega⟩

/-- **`qfree4_two_sided_arc_seeded_oai_invariant` (Neon #1 `W9-T4`):**
    On every `QFree(4)` digraph `D`, the two-sided arc seed `(Δ ∪ Aᵀ, Δ ∪ A)` is
    `(A, A)`-compatible, and for every compatible `(P, Q)` containing `(P0, Q0)`,
    the complement candidates `R = V² \ R_{A²}(Q)` and `C = V² \ L_{A²}(P)` retain
    `P0 ⊆ R`, `Q0 ⊆ C`, and isolate every element of `P0` and `Q0`. -/
theorem qfree4_two_sided_arc_seeded_oai_invariant {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) :
    let r : Fin n → Fin n → Prop := fun a b => D.adj a b = true
    let P0 : Finset (Fin n × Fin n) := Finset.univ.filter fun x => x.1 = x.2 ∨ r x.2 x.1
    let Q0 : Finset (Fin n × Fin n) := Finset.univ.filter fun x => x.1 = x.2 ∨ r x.1 x.2
    OAI.SeymourSecondNeighborhood.Pruning.ConflictFree r P0 Q0 ∧
    ∀ P Q : Finset (Fin n × Fin n),
      OAI.SeymourSecondNeighborhood.Pruning.ConflictFree r P Q → P0 ⊆ P → Q0 ⊆ Q →
      let R : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun x => ¬∃ q ∈ Q, x.1 = q.1 ∧ ∃ t : Fin n, r q.2 t ∧ r t x.2
      let C : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun y => ¬∃ p ∈ P, y.2 = p.2 ∧ ∃ t : Fin n, r p.1 t ∧ r t y.1
      P0 ⊆ R ∧ Q0 ⊆ C ∧
      (∀ a ∈ P0, ∀ b ∈ C, ¬OAI.SeymourSecondNeighborhood.Pruning.Conflict r a b) ∧
      (∀ b ∈ Q0, ∀ a ∈ R, ¬OAI.SeymourSecondNeighborhood.Pruning.Conflict r a b) := by
  intro r P0 Q0
  have hcf0 : OAI.SeymourSecondNeighborhood.Pruning.ConflictFree r P0 Q0 := by
    rintro ⟨p, j⟩ hp ⟨i, s⟩ hq ⟨hpi, hsj⟩
    rcases (Finset.mem_filter.mp hp).2 with h1 | h1 <;>
    rcases (Finset.mem_filter.mp hq).2 with h2 | h2
    · dsimp only at h1 h2; subst h1; subst h2
      exact hfree ⟨2, by omega, by omega, p, ⟨i, hpi, p, hsj, rfl⟩⟩
    · dsimp only at h1 h2; subst h1
      exact hfree ⟨3, by omega, by omega, p, ⟨i, hpi, s, h2, p, hsj, rfl⟩⟩
    · dsimp only at h1 h2; subst h2
      exact hfree ⟨3, by omega, by omega, j, ⟨p, h1, i, hpi, j, hsj, rfl⟩⟩
    · dsimp only at h1 h2
      exact hfree ⟨4, by omega, by omega, j, ⟨p, h1, i, hpi, s, h2, j, hsj, rfl⟩⟩
  refine ⟨hcf0, fun P Q hcf hP0 hQ0 => ?_⟩
  intro R C
  refine ⟨fun ⟨p, j⟩ hp => ?_, fun ⟨i, s⟩ hq => ?_,
    fun ⟨p, j⟩ hp ⟨i, s⟩ hc ⟨hpi, hsj⟩ => ?_,
    fun ⟨i, s⟩ hq ⟨p, j⟩ hr ⟨hpi, hsj⟩ => ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨⟨q1, q2⟩, hqQ, hpq, t, hq2t, htj⟩
    dsimp only at hpq; subst hpq
    rcases (Finset.mem_filter.mp hp).2 with h1 | h1
    · dsimp only at h1; subst h1
      exact hcf (t, t) (hP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩))
        (p, q2) hqQ ⟨htj, hq2t⟩
    · dsimp only at h1
      exact hcf (j, t) (hP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr htj⟩))
        (p, q2) hqQ ⟨h1, hq2t⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨⟨p1, p2⟩, hpP, hsp, t, hp1t, hti⟩
    dsimp only at hsp; subst hsp
    rcases (Finset.mem_filter.mp hq).2 with h2 | h2
    · dsimp only at h2; subst h2
      exact hcf (p1, i) hpP (t, t) (hQ0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩))
        ⟨hp1t, hti⟩
    · dsimp only at h2
      exact hcf (p1, s) hpP (t, i) (hQ0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hti⟩))
        ⟨hp1t, h2⟩
  · apply (Finset.mem_filter.mp hc).2
    rcases (Finset.mem_filter.mp hp).2 with h1 | h1
    · dsimp only at h1; subst h1
      exact ⟨(s, s), hP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩),
        rfl, p, hsj, hpi⟩
    · dsimp only at h1
      exact ⟨(j, s), hP0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hsj⟩),
        rfl, p, h1, hpi⟩
  · apply (Finset.mem_filter.mp hr).2
    rcases (Finset.mem_filter.mp hq).2 with h2 | h2
    · dsimp only at h2; subst h2
      exact ⟨(p, p), hQ0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩),
        rfl, i, hpi, hsj⟩
    · dsimp only at h2
      exact ⟨(p, i), hQ0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hpi⟩),
        rfl, s, h2, hsj⟩

/-- All-`q` Mersenne circulant digraph `D_{2^{q+1}-1} = C_{2^{q+1}-1}^{1, 2, 4, ..., 2^q}` (`q ≥ 2`). -/
def mersenneDigraph (q : ℕ) (hq : 2 ≤ q) : OrientedDigraph (2 ^ (q + 1) - 1) where
  adj i j := decide (∃ k : Fin (q + 1), j.val = (i.val + 2 ^ k.val) % (2 ^ (q + 1) - 1))
  irrefl i := decide_eq_false (by
    rintro ⟨k, hk⟩
    have h1 : 1 ≤ 2 ^ k.val := Nat.one_le_two_pow
    have h2 : 2 ^ k.val ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)
    have h3 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    have h4 : 4 ≤ 2 ^ q := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
    have hi : i.val < 2 ^ (q + 1) - 1 := i.isLt
    by_cases hc : i.val + 2 ^ k.val < 2 ^ (q + 1) - 1
    · rw [Nat.mod_eq_of_lt hc] at hk; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hk; omega)
  antisymm i j hij := decide_eq_false (by
    obtain ⟨k1, hk1⟩ := of_decide_eq_true hij
    rintro ⟨k2, hk2⟩
    have h1 : 1 ≤ 2 ^ k1.val := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ k2.val := Nat.one_le_two_pow
    have h3 : 2 ^ k1.val ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by have := k1.isLt; omega)
    have h4 : 2 ^ k2.val ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by have := k2.isLt; omega)
    have h5 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    have h6 : 4 ≤ 2 ^ q := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
    have hne_sum : ∀ a b : Fin (q + 1), 2 ^ a.val + 2 ^ b.val ≠ 2 ^ (q + 1) - 1 := fun a b h => by
      have ha : 2 ^ a.val ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by have := a.isLt; omega)
      have hb : 2 ^ b.val ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by have := b.isLt; omega)
      by_cases ha0 : a.val = 0
      · rw [ha0, pow_zero] at h; omega
      · by_cases hb0 : b.val = 0
        · rw [hb0, pow_zero] at h; omega
        · have h2s : 2 ∣ 2 ^ a.val + 2 ^ b.val := dvd_add (dvd_pow_self 2 ha0) (dvd_pow_self 2 hb0)
          rw [h] at h2s
          omega
    have hi := i.isLt; have hj := j.isLt
    by_cases hc1 : i.val + 2 ^ k1.val < 2 ^ (q + 1) - 1 <;>
    by_cases hc2 : j.val + 2 ^ k2.val < 2 ^ (q + 1) - 1
    · rw [Nat.mod_eq_of_lt hc1] at hk1; rw [Nat.mod_eq_of_lt hc2] at hk2; omega
    · rw [Nat.mod_eq_of_lt hc1] at hk1
      have hmod2 : (j.val + 2 ^ k2.val) % (2 ^ (q + 1) - 1) =
          j.val + 2 ^ k2.val - (2 ^ (q + 1) - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at hk2; exact hne_sum k1 k2 (by omega)
    · rw [Nat.mod_eq_of_lt hc2] at hk2
      have hmod1 : (i.val + 2 ^ k1.val) % (2 ^ (q + 1) - 1) =
          i.val + 2 ^ k1.val - (2 ^ (q + 1) - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod1] at hk1; exact hne_sum k1 k2 (by omega)
    · have hmod1 : (i.val + 2 ^ k1.val) % (2 ^ (q + 1) - 1) =
          i.val + 2 ^ k1.val - (2 ^ (q + 1) - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (j.val + 2 ^ k2.val) % (2 ^ (q + 1) - 1) =
          j.val + 2 ^ k2.val - (2 ^ (q + 1) - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod1] at hk1; rw [hmod2] at hk2; omega)

/-- **`mersenne_collapse_tower_allQ` (Neon #1 `W9-T5`):**
    For every `q ≥ 2`, the Mersenne circulant `D_{2^{q+1}-1} = C_{2^{q+1}-1}^{1, 2, ..., 2^q}`
    is `QFree(q)` with exact walk powers `A^{q-1} = V² \ (Δ ∪ Aᵀ)` and `A^q = V² \ Δ`. -/
theorem mersenne_collapse_tower_allQ {q : ℕ} (hq : 2 ≤ q) :
    let D := mersenneDigraph q hq
    ¬D.hasDirectedCycleLe q ∧
    (∀ i j : Fin (2 ^ (q + 1) - 1),
      D.hasWalk (q - 1) i j ↔ i ≠ j ∧ D.adj j i = false) ∧
    (∀ i j : Fin (2 ^ (q + 1) - 1),
      D.hasWalk q i j ↔ i ≠ j) := by
  intro D
  let N : ℕ := 2 ^ (q + 1) - 1
  have h2q : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
  have h2q_ge4 : 4 ≤ 2 ^ q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
  have hN_pos : 0 < N := by omega
  let powSum (l : List (Fin (q + 1))) : ℕ := (l.map fun k => 2 ^ k.val).sum
  have hpowSum_erase : ∀ (l : List (Fin (q + 1))) (a : Fin (q + 1)), a ∈ l →
      powSum (l.erase a) + 2 ^ a.val = powSum l := by
    intro l a ha
    induction l with
    | nil => cases ha
    | cons x xs ih =>
        by_cases hxa : x = a
        · subst hxa; simp [powSum, Nat.add_comm]
        · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
          have hcons : (x :: xs).erase a = x :: xs.erase a := by
            rw [List.erase_cons]
            split_ifs with h
            · exfalso; exact hxa (by simp_all)
            · rfl
          dsimp only [powSum] at ih ⊢
          rw [hcons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          have := ih ha'; omega
  have hdouble_mod : ∀ a : Fin (q + 1),
      (2 ^ a.val + 2 ^ a.val) % N = 2 ^ ((a.val + 1) % (q + 1)) % N := fun a => by
    by_cases hlt : a.val < q
    · have h1 : (a.val + 1) % (q + 1) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show 2 ^ (a.val + 1) = 2 ^ a.val + 2 ^ a.val by ring]
    · have haq : a.val = q := by have := a.isLt; omega
      rw [haq, show (q + 1) % (q + 1) = 0 by simp, pow_zero,
        show 2 ^ q + 2 ^ q = N + 1 by omega, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  -- Carry-reduction lemma: every list reduces to a `Nodup` list of `≤` length with equal sum mod `N`.
  have hreduce : ∀ (m : ℕ) (l : List (Fin (q + 1))), l.length ≤ m →
      ∃ l' : List (Fin (q + 1)), l'.Nodup ∧ (l ≠ [] → l' ≠ []) ∧
        l'.length ≤ l.length ∧ powSum l' % N = powSum l % N := by
    intro m; induction m with
    | zero =>
        intro l hl
        have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; exact ⟨[], List.nodup_nil, fun h => (h rfl).elim, le_rfl, rfl⟩
    | succ m ih =>
        intro l hl
        by_cases hnd : l.Nodup
        · exact ⟨l, hnd, id, le_rfl, rfl⟩
        · have hdup : ∃ a : Fin (q + 1), 2 ≤ l.count a := by
            by_contra hall; push Not at hall
            apply hnd; rw [List.nodup_iff_count_le_one]
            intro a; have := hall a; omega
          obtain ⟨a, ha2⟩ := hdup
          have ha1 : a ∈ l := List.count_pos_iff.mp (by omega)
          let l1 := l.erase a
          have hc1 : l1.count a = l.count a - 1 := List.count_erase_self
          have ha2' : a ∈ l1 := List.count_pos_iff.mp (by omega)
          let l2 := l1.erase a
          let b : Fin (q + 1) := ⟨(a.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
          let lnew := b :: l2
          have hlen1 : l1.length = l.length - 1 := List.length_erase_of_mem ha1
          have hlen2 : l2.length = l1.length - 1 := List.length_erase_of_mem ha2'
          have hlen_new : lnew.length < l.length := by
            have := List.length_pos_of_mem ha2'
            change (b :: l2).length < l.length
            rw [List.length_cons]; omega
          have hsum_eq : powSum lnew % N = powSum l % N := by
            have hs1 := hpowSum_erase l a ha1
            have hs2 := hpowSum_erase l1 a ha2'
            have hpow : powSum l = powSum l2 + (2 ^ a.val + 2 ^ a.val) := by
              change powSum l2 + 2 ^ a.val = powSum l1 at hs2
              change powSum l1 + 2 ^ a.val = powSum l at hs1
              omega
            dsimp only [lnew, powSum] at *; simp only [List.map_cons, List.sum_cons]
            rw [hpow, Nat.add_mod (List.map (fun k : Fin (q + 1) => 2 ^ k.val) l2).sum,
              hdouble_mod a, ← Nat.add_mod, Nat.add_comm]
          obtain ⟨l', hnd', hne', hle', hmod'⟩ := ih lnew (by omega)
          exact ⟨l', hnd', fun _ => hne' (by simp [lnew]), by omega, hmod'.trans hsum_eq⟩
  -- Padding lemma: every nonempty list extends by 1 element (`2^a ↦ 2^{a-1} + 2^{a-1}`) mod `N`.
  have hpad : ∀ (l : List (Fin (q + 1))) (t : ℕ), l ≠ [] → l.length ≤ t →
      ∃ l' : List (Fin (q + 1)), l'.length = t ∧ powSum l' % N = powSum l % N := by
    intro l t hne hle
    suffices ∀ d : ℕ, ∀ s : List (Fin (q + 1)), s ≠ [] →
        ∃ s' : List (Fin (q + 1)), s'.length = s.length + d ∧ powSum s' % N = powSum s % N by
      obtain ⟨l', hl', hm'⟩ := this (t - l.length) l hne
      exact ⟨l', by omega, hm'⟩
    intro d; induction d with
    | zero => intro s _; exact ⟨s, by simp, rfl⟩
    | succ d ih =>
        intro s hs
        cases s with
        | nil => exact (hs rfl).elim
        | cons a xs =>
            let b : Fin (q + 1) := ⟨(a.val + q) % (q + 1), Nat.mod_lt _ (by omega)⟩
            have hb_mod : (2 ^ b.val + 2 ^ b.val) % N = 2 ^ a.val % N := by
              have h := hdouble_mod b
              have hidx : (b.val + 1) % (q + 1) = a.val := by
                have := a.isLt; dsimp [b]
                have hadd : ((a.val + q) % (q + 1) + 1) % (q + 1) = (a.val + q + 1) % (q + 1) := by
                  simp [Nat.add_mod]
                rw [hadd, show a.val + q + 1 = a.val + (q + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt this]
              rwa [hidx] at h
            have hstep : powSum (b :: b :: xs) % N = powSum (a :: xs) % N := by
              dsimp only [powSum]; simp only [List.map_cons, List.sum_cons]
              rw [show 2 ^ b.val + (2 ^ b.val + (xs.map fun k => 2 ^ k.val).sum) =
                    (2 ^ b.val + 2 ^ b.val) + (xs.map fun k => 2 ^ k.val).sum by omega,
                Nat.add_mod, hb_mod, ← Nat.add_mod]
            obtain ⟨s', hs', hm'⟩ := ih (b :: b :: xs) (by simp)
            exact ⟨s', by simp only [List.length_cons] at hs' ⊢; omega, hm'.trans hstep⟩
  -- Equivalence between `D.hasWalk t i j` and list of `t` generators summing mod `N`.
  have hwalk_iff : ∀ (t : ℕ) (i j : Fin N),
      D.hasWalk t i j ↔ ∃ l : List (Fin (q + 1)), l.length = t ∧ j.val = (i.val + powSum l) % N := by
    intro t; induction t with
    | zero =>
        intro i j; constructor
        · intro h; change i = j at h; subst h
          exact ⟨[], rfl, by simp [powSum, Nat.mod_eq_of_lt i.isLt]⟩
        · rintro ⟨l, hl, hj⟩
          rw [List.eq_nil_of_length_eq_zero hl] at hj
          simp [powSum, Nat.mod_eq_of_lt i.isLt] at hj
          exact Fin.ext hj.symm
    | succ t ih =>
        intro i j; constructor
        · rintro ⟨w, hiw, hwj⟩
          have ⟨k, hk⟩ : ∃ k : Fin (q + 1), w.val = (i.val + 2 ^ k.val) % N := by
            dsimp only [D, mersenneDigraph] at hiw; exact of_decide_eq_true hiw
          obtain ⟨l, hl, hj⟩ := (ih w j).mp hwj
          refine ⟨k :: l, by simp [hl], ?_⟩
          dsimp only [powSum] at hj ⊢; simp only [List.map_cons, List.sum_cons]
          rw [hj, hk, Nat.mod_add_mod, Nat.add_assoc]
        · rintro ⟨l, hl, hj⟩
          cases l with
          | nil => simp at hl
          | cons k xs =>
              let w : Fin N := ⟨(i.val + 2 ^ k.val) % N, Nat.mod_lt _ hN_pos⟩
              refine ⟨w, decide_eq_true
                (show ∃ k' : Fin (q + 1), w.val = (i.val + 2 ^ k'.val) % (2 ^ (q + 1) - 1) from ⟨k, rfl⟩),
                (ih w j).mpr ⟨xs, by simp at hl; exact hl, ?_⟩⟩
              dsimp only [w, powSum] at hj ⊢; simp only [List.map_cons, List.sum_cons] at hj
              rw [hj, Nat.mod_add_mod, Nat.add_assoc]
  have hsum_univ : ∑ k : Fin (q + 1), 2 ^ k.val = N := by
    have : ∀ m : ℕ, ∑ k : Fin m, 2 ^ k.val = 2 ^ m - 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          have := Nat.one_le_two_pow (n := m); omega
    exact this (q + 1)
  have hnodup_sum_eq : ∀ l : List (Fin (q + 1)), l.Nodup →
      powSum l = ∑ k ∈ l.toFinset, 2 ^ k.val := fun l hnd => by
    dsimp only [powSum]; rw [← List.sum_toFinset _ hnd]
  -- (1) `QFree(q)`.
  have hfree : ¬D.hasDirectedCycleLe q := by
    rintro ⟨t, ht1, htq, i, hi⟩
    obtain ⟨l, hl, hi_eq⟩ := (hwalk_iff t i i).mp hi
    obtain ⟨l', hnd', hne', hlen', hmod'⟩ := hreduce l.length l le_rfl
    have hl'_ne : l' ≠ [] := hne' (by intro h; rw [h] at hl; simp at hl; omega)
    have hpos_l' : 0 < powSum l' := by
      cases l' with
      | nil => exact (hl'_ne rfl).elim
      | cons k _ => dsimp [powSum]; simp
    have hlt_l' : powSum l' < N := by
      rw [hnodup_sum_eq l' hnd']
      have hcard_lt : l'.toFinset.card < (Finset.univ : Finset (Fin (q + 1))).card := by
        rw [List.toFinset_card_of_nodup hnd', Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hsub : l'.toFinset ⊆ Finset.univ.erase k0 := fun x hx =>
        Finset.mem_erase.mpr ⟨fun heq => hk0 (heq ▸ hx), Finset.mem_univ x⟩
      have h1 := Finset.sum_le_sum_of_subset hsub (f := fun k : Fin (q + 1) => 2 ^ k.val)
      have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin (q + 1) => 2 ^ k.val) (Finset.mem_univ k0)
      have hk0_pos : 0 < 2 ^ k0.val := Nat.pos_of_ne_zero (by positivity)
      rw [hsum_univ] at h2; omega
    have hmod_zero : powSum l % N = 0 := by
      have hi_lt := i.isLt
      have h1 : (i.val + powSum l % N) % N = i.val := by
        rw [Nat.add_mod_mod]; exact hi_eq.symm
      have h2 : powSum l % N < N := Nat.mod_lt _ hN_pos
      by_cases hc : i.val + powSum l % N < N
      · rw [Nat.mod_eq_of_lt hc] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [← hmod', Nat.mod_eq_of_lt hlt_l'] at hmod_zero; omega
  -- Binary representation of any `r ∈ [1, N - 1]`.
  have hbin : ∀ r : ℕ, 1 ≤ r → r < N →
      let S : Finset (Fin (q + 1)) := Finset.univ.filter fun k => r.testBit k.val
      S.Nonempty ∧ S ≠ Finset.univ ∧ ∑ k ∈ S, 2 ^ k.val = r := fun r hr1 hrN => by
    have hbit_sum : ∀ m : ℕ, ∀ x : ℕ, x < 2 ^ m →
        ∑ k ∈ (Finset.univ : Finset (Fin m)).filter (fun k => x.testBit k.val), 2 ^ k.val = x := by
      intro m; induction m with
      | zero => intro x hx; simp at hx; subst hx; simp
      | succ m ih =>
          intro x hx
          have hdiv : x / 2 < 2 ^ m := by
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            omega
          have hih := ih (x / 2) hdiv
          rw [Finset.sum_filter, Fin.sum_univ_succ]
          have h0 : (if x.testBit 0 then 2 ^ 0 else 0) = x % 2 := by
            rw [Nat.testBit_zero]
            by_cases h : x % 2 = 1
            · simp [h]
            · simp [h]; omega
          have hrest : ∑ k : Fin m, (if x.testBit k.succ.val then 2 ^ k.succ.val else 0) =
              2 * ∑ k : Fin m, (if (x / 2).testBit k.val then 2 ^ k.val else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Fin.val_succ, Nat.testBit_succ, pow_succ']; split_ifs <;> ring
          rw [Fin.val_zero, h0, hrest, ← Finset.sum_filter, hih]; omega
    have hsum_eq : ∑ k ∈ (Finset.univ : Finset (Fin (q + 1))).filter (fun k => r.testBit k.val),
        2 ^ k.val = r := hbit_sum (q + 1) r (by omega)
    refine ⟨?_, ?_, hsum_eq⟩
    · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_eq; omega
    · intro huniv; rw [huniv, hsum_univ] at hsum_eq; omega
  -- Helper: from `S` nonempty with `S.card ≤ t` and `bitSum S = r`, build walk of length `t`.
  have hbuild : ∀ (t : ℕ) (i j : Fin N),
      1 ≤ (j.val + N - i.val) % N → (j.val + N - i.val) % N < N →
      (Finset.univ.filter fun k : Fin (q + 1) => ((j.val + N - i.val) % N).testBit k.val).card ≤ t →
      D.hasWalk t i j := fun t i j hr1 hrN hcard => by
    let r : ℕ := (j.val + N - i.val) % N
    let S : Finset (Fin (q + 1)) := Finset.univ.filter fun k => r.testBit k.val
    obtain ⟨hSne, _, hSsum⟩ := hbin r hr1 hrN
    have htf : S.toList.toFinset = S := by ext x; simp
    have hl_ne : S.toList ≠ [] := fun h => by
      have h' := congrArg List.toFinset h; rw [htf, List.toFinset_nil] at h'
      exact hSne.ne_empty h'
    have hl_len : S.toList.length ≤ t := by rw [Finset.length_toList]; exact hcard
    have hl_sum : powSum S.toList = r := by
      rw [hnodup_sum_eq S.toList (Finset.nodup_toList S), htf]; exact hSsum
    obtain ⟨l', hl'_len, hl'_mod⟩ := hpad S.toList t hl_ne hl_len
    refine (hwalk_iff t i j).mpr ⟨l', hl'_len, ?_⟩
    rw [← Nat.add_mod_mod, hl'_mod, hl_sum, Nat.add_mod_mod]
    have hi := i.isLt; have hj := j.isLt
    have hcalc : (i.val + (j.val + N - i.val)) % N = j.val := by
      rw [show i.val + (j.val + N - i.val) = j.val + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    exact Eq.symm (by rw [Nat.add_mod_mod, hcalc])
  refine ⟨hfree, fun i j => ⟨fun hw => ?_, fun ⟨hne, hno_ji⟩ => ?_⟩,
    fun i j => ⟨fun hw => ?_, fun hne => ?_⟩⟩
  · refine ⟨fun heq => by subst heq; exact hfree ⟨q - 1, by omega, by omega, i, hw⟩, ?_⟩
    refine Bool.eq_false_iff.mpr fun hji => ?_
    exact hfree ⟨q - 1 + 1, by omega, by omega, i, D.hasWalk_trans hw ⟨i, hji, rfl⟩⟩
  · set r := (j.val + N - i.val) % N
    have hi := i.isLt; have hj := j.isLt
    have hr1 : 1 ≤ r := by
      by_contra h0; have hr0 : r = 0 := by omega
      have : i.val = j.val := by
        by_cases hle : i.val ≤ j.val
        · have : j.val + N - i.val = (j.val - i.val) + N := by omega
          have : (j.val + N - i.val) % N = j.val - i.val := by
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (j.val + N - i.val) % N = j.val + N - i.val := Nat.mod_eq_of_lt (by omega)
          omega
      exact hne (Fin.ext this)
    have hrN : r < N := Nat.mod_lt _ hN_pos
    let S : Finset (Fin (q + 1)) := Finset.univ.filter fun k => r.testBit k.val
    obtain ⟨_, hSnu, hSsum⟩ := hbin r hr1 hrN
    have hcard_le : S.card ≤ q - 1 := by
      have hlt_card : S.card < q + 1 := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hSnu⟩)
        simpa using this
      by_contra hgt
      have heq_q : S.card = q := by omega
      have hcomp_card : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
      obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hcomp_card
      have hS_eq : S = Finset.univ.erase k0 := by
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        have : x ∈ Sᶜ ↔ x = k0 := by rw [hk0]; simp
        simpa using this.not
      have hsum_erase : r + 2 ^ k0.val = N := by
        rw [← hSsum]
        change ∑ k ∈ S, 2 ^ k.val + 2 ^ k0.val = N
        rw [hS_eq, add_comm]
        exact (Finset.add_sum_erase Finset.univ (fun k : Fin (q + 1) => 2 ^ k.val)
          (Finset.mem_univ k0)).trans hsum_univ
      have hji : D.adj j i = true := decide_eq_true
        (show ∃ k : Fin (q + 1), i.val = (j.val + 2 ^ k.val) % (2 ^ (q + 1) - 1) from ⟨k0, by
          have : (j.val + 2 ^ k0.val) % N = i.val := by
            have h0 : (j.val + N - i.val + 2 ^ k0.val) % N = (r + 2 ^ k0.val) % N := by
              simp [r, Nat.add_mod]
            rw [hsum_erase, Nat.mod_self] at h0
            have hadd : (j.val + 2 ^ k0.val) % N < N := Nat.mod_lt _ hN_pos
            have h1 : ((j.val + 2 ^ k0.val) % N + (N - i.val)) % N = 0 := by
              rw [Nat.mod_add_mod]
              rwa [show j.val + 2 ^ k0.val + (N - i.val) = j.val + N - i.val + 2 ^ k0.val by omega]
            by_cases hc : (j.val + 2 ^ k0.val) % N + (N - i.val) < N
            · rw [Nat.mod_eq_of_lt hc] at h1; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
          exact this.symm⟩)
      rw [hji] at hno_ji; cases hno_ji
    exact hbuild (q - 1) i j hr1 hrN hcard_le
  · intro heq; subst heq; exact hfree ⟨q, by omega, le_rfl, i, hw⟩
  · set r := (j.val + N - i.val) % N
    have hi := i.isLt; have hj := j.isLt
    have hr1 : 1 ≤ r := by
      by_contra h0; have hr0 : r = 0 := by omega
      have : i.val = j.val := by
        by_cases hle : i.val ≤ j.val
        · have : (j.val + N - i.val) % N = j.val - i.val := by
            rw [show j.val + N - i.val = (j.val - i.val) + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (j.val + N - i.val) % N = j.val + N - i.val := Nat.mod_eq_of_lt (by omega)
          omega
      exact hne (Fin.ext this)
    have hrN : r < N := Nat.mod_lt _ hN_pos
    let S : Finset (Fin (q + 1)) := Finset.univ.filter fun k => r.testBit k.val
    obtain ⟨_, hSnu, _⟩ := hbin r hr1 hrN
    have hcard_le : S.card ≤ q := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hSnu⟩)
      simp at this; omega
    exact hbuild q i j hr1 hrN hcard_le

/-- **`pruning_vm_conservation_law` (Neon #1 `W9-T6`):**
    Exact linear objective inequality and arithmetic conservation law `k * t ≤ m` for
    complement-swapping `V^m` updates matching `SSG(k)`. -/
theorem pruning_vm_conservation_law {m k t : ℕ} (hm : 2 ≤ m) (_hk : 1 ≤ k) (ht : 1 ≤ t)
    (α : Fin m → ℝ) (hα_pos : ∀ i, 0 < α i) (σ : Fin m → Fin m)
    (Pcard P'card Ncard N2kcard : Fin m → ℝ) (Ntot W W' δ γ : ℝ)
    (hcap : (∑ i, Ncard i) + W = (t : ℝ) * Ntot)
    (hprune : ∑ i, α i * ((Ntot - N2kcard (σ i)) - P'card i) ≤ δ * W + γ * W') :
    let A : ℝ := ∑ i, α i
    let β (i : Fin m) : ℝ := ∑ j ∈ Finset.univ.filter (fun j => σ j = i), α j
    let M : ℝ := (∑ i, α i * Pcard i) + γ * W
    let M' : ℝ := (∑ i, α i * P'card i) + γ * W'
    (∑ i, ((A / (t : ℝ)) * Ncard i - α i * Pcard i - β i * N2kcard i)) +
      (A / (t : ℝ) - δ - γ) * W ≤ M' - M ∧
    (∀ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) → (∀ i, (k : ℝ) * lam i ≤ A / (t : ℝ)) →
      (∀ i, β i ≤ lam i) → k * t ≤ m) := by
  intro A β M M'
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hβ_sum : ∑ i, β i * N2kcard i = ∑ j, α j * N2kcard (σ j) := by
    dsimp only [β]
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hβ_tot : ∑ i, β i = A := by
    dsimp only [β, A]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hAN : A * Ntot = (A / (t : ℝ)) * (∑ i, Ncard i) + (A / (t : ℝ)) * W := by
    rw [← mul_add, hcap]; field_simp [ne_of_gt ht_pos]
  refine ⟨?_, fun lam _ hkl hβl => ?_⟩
  · have hlhs : ∑ i, ((A / (t : ℝ)) * Ncard i - α i * Pcard i - β i * N2kcard i) =
        (A / (t : ℝ)) * (∑ i, Ncard i) - (∑ i, α i * Pcard i) - (∑ j, α j * N2kcard (σ j)) := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ_sum]
    have hpr : A * Ntot - (∑ j, α j * N2kcard (σ j)) - (∑ i, α i * P'card i) ≤ δ * W + γ * W' := by
      dsimp only [A]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hprune
      linarith
    dsimp only [M, M']
    linarith
  · have hA_pos : 0 < A := Finset.sum_pos (fun i _ => hα_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have h1 : A ≤ ∑ i, lam i := by rw [← hβ_tot]; exact Finset.sum_le_sum fun i _ => hβl i
    have h2 : (k : ℝ) * (∑ i, lam i) ≤ (m : ℝ) * (A / (t : ℝ)) := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin m, (k : ℝ) * lam i
          ≤ ∑ _i : Fin m, A / (t : ℝ) := Finset.sum_le_sum fun i _ => hkl i
        _ = (m : ℝ) * (A / (t : ℝ)) := by simp
    have h3 : (k : ℝ) * A ≤ (m : ℝ) * (A / (t : ℝ)) :=
      (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)).trans h2
    have h4 : (k : ℝ) * (t : ℝ) * A ≤ (m : ℝ) * A := by
      have hm := mul_le_mul_of_nonneg_right h3 (le_of_lt ht_pos)
      have hs : (m : ℝ) * (A / (t : ℝ)) * (t : ℝ) = (m : ℝ) * A := by field_simp [ne_of_gt ht_pos]
      linarith
    have h5 : (k : ℝ) * (t : ℝ) ≤ (m : ℝ) := le_of_mul_le_mul_right h4 hA_pos
    exact_mod_cast h5

/-! ### Block C — Neon #2 `PB(2)` / Weighted Sullivan-2 & Two-Relation `OAI` Pruning
          (`P-T1`, `P-T2`, `P-T4`, `P-T5`, `P-T6`) -/

/-- Dominated (non-3-cycle) arc matrix `A_dom = A \ (A²)ᵀ`. -/
noncomputable def domAdjMat {n : ℕ} (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k =>
    if D.adj i k = true ∧ ¬∃ j : Fin n, D.adj k j = true ∧ D.adj j i = true then 1 else 0

/-- Weighted `Sullivan-1` matrix `S_1(D) = A - (H_2(D) - A)ᵀ`. -/
noncomputable def sull1Mat {n : ℕ} (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  D.adjMat - (kBallMat 2 D - D.adjMat).transpose

/-- Strict two-step gap matrix `N_2^{strict} = A² ∩ G`. -/
noncomputable def strictN2Mat {n : ℕ} (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if D.twoStepGap i j = true then 1 else 0

/-- Minimax existence of an optimal strategy `p* ∈ Δ_n` (`Uᵀ p* ≤ 0`) for any finite
    skew-symmetric matrix `U` (`Uᵀ = -U`), via Hahn–Banach separation. -/
private theorem exists_skew_optimal_strategy {n : ℕ} (hn : 0 < n)
    (U : Matrix (Fin n) (Fin n) ℝ) (hskew : U.transpose = -U) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ k : Fin n, (U.transpose.mulVec p) k ≤ 0 := by
  let B := U
  let Δ : Set (Fin n → ℝ) := { p | (∀ i : Fin n, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 }
  let K : Set (Fin n → ℝ) := { u | ∃ p ∈ Δ, ∀ j : Fin n, ∑ i : Fin n, p i * B i j ≤ u j }
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := fun p hp i _ =>
      ⟨hp.1 i, (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans (le_of_eq hp.2)⟩
    have hcl : IsClosed Δ := by
      have hEq : Δ = (⋂ i : Fin n, { p : Fin n → ℝ | 0 ≤ p i }) ∩
          { p : Fin n → ℝ | ∑ i : Fin n, p i = 1 } := by ext p; simp [Δ]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  have hK_conv : Convex ℝ K := by
    rintro u₁ ⟨p₁, hp₁, h1⟩ u₂ ⟨p₂, hp₂, h2⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, ⟨fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hp₁.1 i, hp₂.1 i],
      by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp₁.2, hp₂.2]; linarith⟩,
      fun j => by
        have hL : ∑ i : Fin n, (a • p₁ + b • p₂) i * B i j =
            a * (∑ i : Fin n, p₁ i * B i j) + b * (∑ i : Fin n, p₂ i * B i j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hL]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [h1 j, h2 j]⟩
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]
    intro us u hus hlim
    choose ps hps_mem hps_le using hus
    obtain ⟨p, hp_mem, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq hps_mem
    refine ⟨p, hp_mem, fun j => ?_⟩
    have hL : Filter.Tendsto (fun m => ∑ i : Fin n, ps (φ m) i * B i j) Filter.atTop
        (nhds (∑ i : Fin n, p i * B i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (B i j)
    have hR : Filter.Tendsto (fun m => us (φ m) j) Filter.atTop (nhds (u j)) :=
      (tendsto_pi_nhds.mp hlim j).comp hφ_mono.tendsto_atTop
    exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m => hps_le (φ m) j)
  have h0_mem : (0 : Fin n → ℝ) ∈ K := by
    by_contra hnotK
    obtain ⟨f, c, hsep_pt, hsep_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnotK
    -- Note `f 0 = 0 < c < f u` for all `u ∈ K`.
    rw [map_zero] at hsep_pt
    let r : Fin n → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin n → ℝ, f v = ∑ j : Fin n, v j * r j := fun v => by
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by simp [r, smul_eq_mul]
    have hp0_mem : (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) ∈ Δ :=
      ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hr_nn : ∀ j : Fin n, 0 ≤ r j := fun j => by
      by_contra hneg; push Not at hneg
      let s : ℝ := max 0 ((f (fun k => B ⟨0, hn⟩ k) - c) / (-r j)) + 1
      have hs_nn : 0 ≤ s := by dsimp [s]; positivity
      have hu_mem : (fun k => B ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) ∈ K :=
        ⟨Pi.single ⟨0, hn⟩ 1, hp0_mem, fun k => by
          have hsum : ∑ i : Fin n, (Pi.single ⟨0, hn⟩ (1 : ℝ) : Fin n → ℝ) i * B i k =
              B ⟨0, hn⟩ k := by
            rw [Finset.sum_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          linarith [mul_nonneg hs_nn hpk]⟩
      have hgt := hsep_K _ hu_mem
      have hf_add : f (fun k => B ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
          f (fun k => B ⟨0, hn⟩ k) + s * r j := by
        rw [hf_eq, hf_eq]
        have h1 : r j = ∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k := by
          rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        calc ∑ k : Fin n, (B ⟨0, hn⟩ k + s * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) * r k
            = (∑ k : Fin n, B ⟨0, hn⟩ k * r k) +
              s * (∑ k : Fin n, (Pi.single j (1 : ℝ) : Fin n → ℝ) k * r k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have hsm : (f (fun k => B ⟨0, hn⟩ k) - c) / (-r j) < s := by
        dsimp [s]; linarith [le_max_right 0 ((f (fun k => B ⟨0, hn⟩ k) - c) / (-r j))]
      have hmul := mul_lt_mul_of_pos_right hsm (by linarith : 0 < -r j)
      rw [div_mul_cancel₀ _ (by linarith : -r j ≠ 0)] at hmul
      linarith
    have hr_sum_pos : 0 < ∑ j : Fin n, r j := by
      by_contra hle; push Not at hle
      have hr0 : ∀ j : Fin n, r j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hr_nn k)).mp
          (le_antisymm hle (Finset.sum_nonneg fun k _ => hr_nn k)) j (Finset.mem_univ j)
      have hgt := hsep_K (fun k => B ⟨0, hn⟩ k) ⟨Pi.single ⟨0, hn⟩ 1, hp0_mem, fun k => by
        rw [Finset.sum_eq_single_of_mem ⟨0, hn⟩ (Finset.mem_univ _)]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]⟩
      rw [hf_eq] at hgt; simp [hr0] at hgt; linarith
    let q : Fin n → ℝ := fun j => r j / ∑ k : Fin n, r k
    have hq_mem : q ∈ Δ := ⟨fun j => div_nonneg (hr_nn j) (le_of_lt hr_sum_pos),
      by simp [q, ← Finset.sum_div, ne_of_gt hr_sum_pos]⟩
    have huq : (fun j => ∑ i : Fin n, q i * B i j) ∈ K := ⟨q, hq_mem, fun _ => le_rfl⟩
    have hgt := hsep_K _ huq
    rw [hf_eq] at hgt
    have hquad0 : ∑ j : Fin n, (∑ i : Fin n, q i * B i j) * r j = 0 := by
      have hmul : ∑ j : Fin n, (∑ i : Fin n, q i * B i j) * q j = 0 := by
        have hswap : ∑ j : Fin n, (∑ i : Fin n, q i * B i j) * q j =
            ∑ i : Fin n, ∑ j : Fin n, q i * B i j * q j := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        have hneg : ∑ i : Fin n, ∑ j : Fin n, q i * B i j * q j =
            -(∑ i : Fin n, ∑ j : Fin n, q i * B i j * q j) := by
          rw [← Finset.sum_neg_distrib]; simp_rw [← Finset.sum_neg_distrib]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            have hskew_ij : B j i = -B i j := by
              have h := congrFun (congrFun hskew i) j
              dsimp only [B] at h ⊢
              simp only [Matrix.transpose_apply, Matrix.neg_apply] at h ⊢
              linarith
            rw [hskew_ij]; ring
        linarith
      have hscale : ∑ j : Fin n, (∑ i : Fin n, q i * B i j) * r j =
          (∑ k : Fin n, r k) * ∑ j : Fin n, (∑ i : Fin n, q i * B i j) * q j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [q]; field_simp [ne_of_gt hr_sum_pos]
      rw [hscale, hmul, mul_zero]
    linarith
  obtain ⟨p, ⟨hp_nn, hp_sum⟩, hp_le⟩ := h0_mem
  refine ⟨p, hp_nn, hp_sum, fun k => ?_⟩
  have h1 : (U.transpose.mulVec p) k = ∑ i : Fin n, p i * U i k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1]; exact hp_le k

/-- **`weighted_pb2_and_sullivan1_all_tournaments` (Neon #2 `P-T1`):**
    For every finite tournament `D` (`n > 0`), Fisher's optimal skew strategy `p* ∈ Δ_n`
    (`(Aᵀ - A) p* ≤ 0`) satisfies `A_domᵀ p* = 0`, closing both weighted `PB(2)`
    (`P_2ᵀ p* ≤ 0`, hence `∀ x ∈ Δ_n, ∃ i, (P_2 x)_i ≤ 0`) and weighted `Sullivan-1`
    (`S_1ᵀ p* = 0`, hence `∀ x ∈ Δ_n, ∃ i, (S_1 x)_i ≤ 0`) unconditionally!
    Corollary: every strictly positive weighted-Eulerian tournament has `A_dom = 0`
    and `xᵀ P_2 x = 0`. -/
theorem weighted_pb2_and_sullivan1_all_tournaments {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n)
    (htourn : ∀ i j : Fin n, i ≠ j → D.adj i j = true ∨ D.adj j i = true) :
    (∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ k, ((D.adjMat.transpose - D.adjMat).mulVec p) k ≤ 0) ∧
      (∀ k, ((domAdjMat D).transpose.mulVec p) k = 0) ∧
      (∀ k, ((pbkMat 2 D).transpose.mulVec p) k ≤ 0) ∧
      (∀ k, ((sull1Mat D).transpose.mulVec p) k = 0)) ∧
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∃ i, (pbkMat 2 D).mulVec x i ≤ 0) ∧ (∃ i, (sull1Mat D).mulVec x i ≤ 0)) ∧
    (∀ x : Fin n → ℝ, (∀ i, 0 < x i) →
      (∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) →
      domAdjMat D = 0 ∧ dotProduct x ((pbkMat 2 D).mulVec x) = 0) := by
  let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose
  have hskew : U.transpose = -U := by
    ext i j; simp [U, Matrix.transpose_apply]
  obtain ⟨p, hp_nn, hp_sum, hp_U⟩ := exists_skew_optimal_strategy hn U hskew
  have hH2_tourn : ∀ k i : Fin n,
      kBallMat 2 D k i =
        (if k = i then (0 : ℝ) else 1) - (domAdjMat D).transpose k i := by
    intro k i
    simp only [kBallMat, domAdjMat, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hki : k = i
    · subst hki
      have hfalse : D.cumBall 2 k k = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 k k).mp h
        interval_cases t
        · obtain ⟨w, hkw, hwk⟩ := hw; change w = k at hwk; subst w
          rw [D.irrefl] at hkw; cases hkw
        · obtain ⟨w, hkw, z, hwk, hzk⟩ := hw; change z = k at hzk; subst z
          rw [D.antisymm k w hkw] at hwk; cases hwk
      simp [hfalse, D.irrefl]
    · simp only [hki, ↓reduceIte]
      rcases htourn k i hki with hk_i | hi_k
      · have hball : D.cumBall 2 k i = true :=
          (D.cumBall_eq_true_iff 2 k i).mpr ⟨1, le_rfl, by omega, ⟨i, hk_i, rfl⟩⟩
        have hnot_ik : D.adj i k = false := D.antisymm k i hk_i
        simp [hball, hnot_ik]
      · have hiff : D.cumBall 2 k i = true ↔ ∃ j : Fin n, D.adj k j = true ∧ D.adj j i = true := by
          rw [D.cumBall_eq_true_iff]; constructor
          · rintro ⟨t, ht1, ht2, hw⟩; interval_cases t
            · obtain ⟨w, hkw, hwi⟩ := hw; change w = i at hwi; subst w
              rw [D.antisymm i k hi_k] at hkw; cases hkw
            · obtain ⟨j, hkj, z, hji, hzi⟩ := hw; change z = i at hzi; subst z
              exact ⟨j, hkj, hji⟩
          · rintro ⟨j, hkj, hji⟩; exact ⟨2, by omega, le_rfl, ⟨j, hkj, i, hji, rfl⟩⟩
        by_cases h2 : ∃ j : Fin n, D.adj k j = true ∧ D.adj j i = true
        · simp [hiff.mpr h2, hi_k, h2]
        · have hf : D.cumBall 2 k i = false := Bool.eq_false_iff.mpr fun h => h2 (hiff.mp h)
          simp [hf, hi_k, h2]
  have hP2T_eq : (pbkMat 2 D).transpose =
      (D.adjMat.transpose - D.adjMat) + (domAdjMat D).transpose := by
    ext k i
    simp only [pbkMat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, hH2_tourn k i]
    by_cases hki : k = i
    · subst hki; simp [D.adjMat_diag]
    · simp only [hki, ↓reduceIte, OrientedDigraph.adjMat, Matrix.of_apply]
      rcases htourn k i hki with h1 | h2
      · simp [h1, D.antisymm k i h1]; ring
      · simp [h2, D.antisymm i k h2]; ring
  have hS1T_eq : (sull1Mat D).transpose = (domAdjMat D).transpose := by
    ext k i
    simp only [sull1Mat, Matrix.transpose_apply, Matrix.sub_apply, hH2_tourn k i]
    by_cases hki : k = i
    · subst hki; simp [D.adjMat_diag]
    · simp only [hki, ↓reduceIte, OrientedDigraph.adjMat, Matrix.of_apply]
      rcases htourn k i hki with h1 | h2
      · simp [h1, D.antisymm k i h1]
      · simp [h2, D.antisymm i k h2]
  have hdom_zero_of_skew : ∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 →
      (∀ k, ((D.adjMat.transpose - D.adjMat).mulVec q) k ≤ 0) →
      ∀ k, ((domAdjMat D).transpose.mulVec q) k = 0 := fun q hq_nn hq_sum hq_le => by
    have hld_eval : ∀ v : Fin n,
        ((D.adjMat.transpose - D.adjMat).mulVec q) v =
          (∑ j ∈ D.inNbrs v, q j) - (∑ j ∈ D.outNbrs v, q j) := fun v => by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
        OrientedDigraph.adjMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
        OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.sum_filter]
      exact congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
        (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
    have hpart_t : ∀ v : Fin n,
        q v + (∑ j ∈ D.outNbrs v, q j) + (∑ j ∈ D.inNbrs v, q j) = 1 := fun v => by
      have hp := gapNbrs_partition_sum D q v
      have hG : D.gapNbrs v = ∅ := by
        ext j; simp only [OrientedDigraph.gapNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, h3⟩
        rcases htourn v j (Ne.symm h1) with h | h
        · rw [h] at h2; cases h2
        · rw [h] at h3; cases h3
      rw [hG, Finset.sum_empty, add_zero, hq_sum] at hp; exact hp
    have hq_quad : ∑ v : Fin n, q v * ((D.adjMat.transpose - D.adjMat).mulVec q) v = 0 := by
      have h1 : dotProduct q ((D.adjMat.transpose - D.adjMat).mulVec q) =
          -dotProduct q ((D.adjMat.transpose - D.adjMat).mulVec q) := by
        conv_lhs =>
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_sub, Matrix.transpose_transpose,
            show D.adjMat - D.adjMat.transpose = -(D.adjMat.transpose - D.adjMat) by abel,
            Matrix.neg_mulVec, neg_dotProduct]
        exact congrArg Neg.neg (dotProduct_comm _ _)
      dsimp only [dotProduct] at h1; linarith
    have hdiag_eq : ∀ i : Fin n, 0 < q i →
        (∑ j ∈ D.inNbrs i, q j) = ∑ j ∈ D.outNbrs i, q j := fun i hi_pos => by
      have hz := (Finset.sum_eq_zero_iff_of_nonpos
        (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hq_nn v) (hq_le v))).mp hq_quad i (Finset.mem_univ i)
      have h0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hi_pos)
      rw [hld_eval] at h0; linarith
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, domAdjMat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hdom
    · suffices q i = 0 by simp [this]
      by_contra hnz
      have hi_pos : 0 < q i := lt_of_le_of_ne (hq_nn i) (Ne.symm hnz)
      obtain ⟨hik, hnot2⟩ := hdom
      have hO_sub : D.outNbrs k ⊆ (D.outNbrs i).erase k := fun j hj => by
        have hkj : D.adj k j = true := (Finset.mem_filter.mp hj).2
        have hjk_ne : j ≠ k := fun h => by subst j; rw [D.irrefl] at hkj; cases hkj
        have hji_ne : j ≠ i := fun h => by subst j; rw [D.antisymm i k hik] at hkj; cases hkj
        have hij : D.adj i j = true := (htourn i j (Ne.symm hji_ne)).resolve_right fun hji =>
          hnot2 ⟨j, hkj, hji⟩
        exact Finset.mem_erase.mpr ⟨hjk_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩⟩
      have hdk_le : ∑ j ∈ D.outNbrs k, q j ≤ (∑ j ∈ D.outNbrs i, q j) - q k := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hO_sub fun j _ _ => hq_nn j
        have hadd := Finset.add_sum_erase (D.outNbrs i) q
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik⟩)
        linarith
      have hlk_le := hq_le k; rw [hld_eval] at hlk_le
      linarith [hdiag_eq i hi_pos, hpart_t i, hpart_t k, hdk_le, hlk_le, hi_pos, hq_nn k]
    · ring
  have hmain : ∃ q : Fin n → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      (∀ k, ((D.adjMat.transpose - D.adjMat).mulVec q) k ≤ 0) :=
    ⟨p, hp_nn, hp_sum, fun k => by
      have := hp_U k
      simpa only [U, Matrix.transpose_sub, Matrix.transpose_transpose] using this⟩
  obtain ⟨q, hq_nn, hq_sum, hq_le⟩ := hmain
  have hdom0 := hdom_zero_of_skew q hq_nn hq_sum hq_le
  have hP2_le : ∀ k, ((pbkMat 2 D).transpose.mulVec q) k ≤ 0 := fun k => by
    rw [hP2T_eq, Matrix.add_mulVec, Pi.add_apply, hdom0 k, add_zero]; exact hq_le k
  have hS1_eq0 : ∀ k, ((sull1Mat D).transpose.mulVec q) k = 0 := fun k => by
    rw [hS1T_eq]; exact hdom0 k
  refine ⟨⟨q, hq_nn, hq_sum, hq_le, hdom0, hP2_le, hS1_eq0⟩, fun x hx_nn hx_sum => ?_, ?_⟩
  · have hex_nonpos : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
        (∀ k, (M.transpose.mulVec q) k ≤ 0) → ∃ i, (M.mulVec x) i ≤ 0 := fun M hM => by
      by_contra hall; push Not at hall
      have hpos : 0 < dotProduct q (M.mulVec x) := by
        have hne : ∃ i, 0 < q i := by
          by_contra h0; push Not at h0
          linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hq_nn i)]
        obtain ⟨i0, hi0⟩ := hne
        exact Finset.sum_pos' (fun i _ => mul_nonneg (hq_nn i) (le_of_lt (hall i)))
          ⟨i0, Finset.mem_univ i0, mul_pos hi0 (hall i0)⟩
      have hle : dotProduct q (M.mulVec x) ≤ 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hx_nn k) (hM k)
      linarith
    exact ⟨hex_nonpos (pbkMat 2 D) hP2_le, hex_nonpos (sull1Mat D) (fun k => le_of_eq (hS1_eq0 k))⟩
  · intro x hx_pos heul
    have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let q' : Fin n → ℝ := fun i => x i / ∑ j, x j
    have hq'_le : ∀ k, ((D.adjMat.transpose - D.adjMat).mulVec q') k ≤ 0 := fun k => by
      have : ((D.adjMat.transpose - D.adjMat).mulVec q') k =
          ((∑ j ∈ D.inNbrs k, x j) - (∑ j ∈ D.outNbrs k, x j)) / ∑ j, x j := by
        simp only [q', Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
          OrientedDigraph.adjMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
          OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.sum_filter]
        rw [sub_div, Finset.sum_div, Finset.sum_div]
        exact congrArg₂ (· - ·)
          (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
          (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
      rw [this, heul k, sub_self, zero_div]
    have hdom_q' := hdom_zero_of_skew q' (fun i => div_nonneg (le_of_lt (hx_pos i)) (le_of_lt hsum_pos))
      (by simp [q', ← Finset.sum_div, ne_of_gt hsum_pos]) hq'_le
    have hdom_mat : domAdjMat D = 0 := by
      ext i k
      have hk := hdom_q' k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hk
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by
        dsimp [domAdjMat, Matrix.of_apply]
        split_ifs
        · exact mul_nonneg (by norm_num) (div_nonneg (le_of_lt (hx_pos a)) (le_of_lt hsum_pos))
        · simp).mp hk i (Finset.mem_univ i)
      have hqi_pos : 0 < q' i := div_pos (hx_pos i) hsum_pos
      simpa [mul_eq_zero, ne_of_gt hqi_pos] using hterm
    refine ⟨hdom_mat, ?_⟩
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP2T_eq, hdom_mat,
      Matrix.transpose_zero, add_zero]
    have hskew_q : dotProduct ((D.adjMat.transpose - D.adjMat).mulVec x) x = 0 := by
      have h1 : dotProduct ((D.adjMat.transpose - D.adjMat).mulVec x) x =
          -dotProduct ((D.adjMat.transpose - D.adjMat).mulVec x) x := by
        conv_lhs =>
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_sub, Matrix.transpose_transpose,
            show D.adjMat - D.adjMat.transpose = -(D.adjMat.transpose - D.adjMat) by abel,
            Matrix.neg_mulVec, neg_dotProduct]
      linarith
    exact hskew_q

/-- **`pb2_adom_decomposition_and_adomFree_closure` (Neon #2 `P-T2`):**
    Exact matrix identities `S_1 = A_dom - (N_2^{strict})ᵀ`, `P_2 = U + S_1`,
    `2 A - H_2 = U + S_1ᵀ`, plus 1-line closure of both `PB(2)` and `Sullivan-1`
    on all `A_dom`-free (in particular diameter-≤ 2) oriented graphs. -/
theorem pb2_adom_decomposition_and_adomFree_closure {n : ℕ} (D : OrientedDigraph n) :
    let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose
    sull1Mat D = domAdjMat D - (strictN2Mat D).transpose ∧
    pbkMat 2 D = U + sull1Mat D ∧
    ((2 : ℝ) • D.adjMat - kBallMat 2 D) = U + (sull1Mat D).transpose ∧
    (domAdjMat D = 0 → ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
      (∀ i, (sull1Mat D).mulVec x i ≤ 0) ∧ (∃ i, (pbkMat 2 D).mulVec x i ≤ 0)) ∧
    ((∀ i j : Fin n, i ≠ j → D.cumBall 2 i j = true) → domAdjMat D = 0) := by
  intro U
  have hS1_eq : sull1Mat D = domAdjMat D - (strictN2Mat D).transpose := by
    ext i j
    simp only [sull1Mat, domAdjMat, strictN2Mat, kBallMat, OrientedDigraph.adjMat,
      Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      have hf : D.cumBall 2 i i = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 i i).mp h
        interval_cases t
        · obtain ⟨w, h1, h2⟩ := hw; change w = i at h2; subst w; rw [D.irrefl] at h1; cases h1
        · obtain ⟨w, h1, z, h2, h3⟩ := hw; change z = i at h3; subst z
          rw [D.antisymm i w h1] at h2; cases h2
      simp [hf, D.irrefl, OrientedDigraph.twoStepGap, OrientedDigraph.isGap]
    · by_cases ha_ij : D.adj i j = true
      · have hno_ji : D.adj j i = false := D.antisymm i j ha_ij
        have hgap_f : D.isGap j i = false := by simp [OrientedDigraph.isGap, ha_ij]
        have h2_iff : D.cumBall 2 j i = true ↔ ∃ w, D.adj j w = true ∧ D.adj w i = true := by
          rw [D.cumBall_eq_true_iff]; constructor
          · rintro ⟨t, ht1, ht2, hw⟩; interval_cases t
            · obtain ⟨w, h1, h2⟩ := hw; change w = i at h2; subst w; rw [hno_ji] at h1; cases h1
            · obtain ⟨w, h1, z, h2, h3⟩ := hw; change z = i at h3; subst z; exact ⟨w, h1, h2⟩
          · rintro ⟨w, h1, h2⟩; exact ⟨2, by omega, le_rfl, ⟨w, h1, i, h2, rfl⟩⟩
        by_cases h2 : ∃ w, D.adj j w = true ∧ D.adj w i = true
        · simp [ha_ij, hno_ji, hgap_f, h2_iff.mpr h2, h2, OrientedDigraph.twoStepGap]
        · have hf : D.cumBall 2 j i = false := Bool.eq_false_iff.mpr fun h => h2 (h2_iff.mp h)
          simp [ha_ij, hno_ji, hgap_f, hf, h2, OrientedDigraph.twoStepGap]
      · have ha_f : D.adj i j = false := Bool.eq_false_iff.mpr ha_ij
        by_cases ha_ji : D.adj j i = true
        · have hcb : D.cumBall 2 j i = true :=
            (D.cumBall_eq_true_iff 2 j i).mpr ⟨1, le_rfl, by omega, ⟨i, ha_ji, rfl⟩⟩
          have hgap_f : D.isGap j i = false := by simp [OrientedDigraph.isGap, ha_ji]
          simp [ha_f, ha_ji, hcb, hgap_f, OrientedDigraph.twoStepGap]
        · have hji_f : D.adj j i = false := Bool.eq_false_iff.mpr ha_ji
          have hgap_t : D.isGap j i = true :=
            (D.isGap_eq_true_iff j i).mpr ⟨Ne.symm hij, hji_f, ha_f⟩
          have hiff : D.cumBall 2 j i = true ↔ D.twoStepGap j i = true := by
            rw [D.cumBall_eq_true_iff]
            simp only [OrientedDigraph.twoStepGap, Bool.and_eq_true, hgap_t, true_and,
              D.hasWalkBool_eq_true_iff 2 j i]
            constructor
            · rintro ⟨t, ht1, ht2, hw⟩; interval_cases t
              · obtain ⟨w, h1, h2⟩ := hw; change w = i at h2; subst w; rw [hji_f] at h1; cases h1
              · exact hw
            · intro hw; exact ⟨2, by omega, le_rfl, hw⟩
          by_cases ht : D.twoStepGap j i = true
          · simp [ha_f, hji_f, hiff.mpr ht, ht]
          · have hf : D.cumBall 2 j i = false := Bool.eq_false_iff.mpr fun h => ht (hiff.mp h)
            simp [ha_f, hji_f, hf, ht]
  have hP2_eq : pbkMat 2 D = U + sull1Mat D := by
    ext i j; simp [pbkMat, U, sull1Mat]; ring
  have hOAI_eq : ((2 : ℝ) • D.adjMat - kBallMat 2 D) = U + (sull1Mat D).transpose := by
    ext i j; simp [U, sull1Mat]; ring
  refine ⟨hS1_eq, hP2_eq, hOAI_eq, fun hdom x hx_nn hx_sum => ?_, fun hdiam => ?_⟩
  · have hS1_np : ∀ i, (sull1Mat D).mulVec x i ≤ 0 := fun i => by
      rw [hS1_eq, hdom, zero_sub, Matrix.neg_mulVec, Pi.neg_apply]
      have hnn : 0 ≤ ((strictN2Mat D).transpose.mulVec x) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, strictN2Mat, Matrix.of_apply]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (by split_ifs <;> norm_num) (hx_nn j)
      linarith
    have hU_ex : ∃ i, (U.mulVec x) i ≤ 0 := by
      by_contra hall; push Not at hall
      have hne : ∃ i, 0 < x i := by
        by_contra h0; push Not at h0
        linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hx_nn i)]
      obtain ⟨i0, hi0⟩ := hne
      have hpos : 0 < dotProduct x (U.mulVec x) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hx_nn i) (le_of_lt (hall i)))
          ⟨i0, Finset.mem_univ i0, mul_pos hi0 (hall i0)⟩
      have h0 : dotProduct x (U.mulVec x) = 0 := by
        have h1 : dotProduct x (U.mulVec x) = -dotProduct x (U.mulVec x) := by
          conv_lhs =>
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              show U.transpose = -U by ext a b; simp [U],
              Matrix.neg_mulVec, neg_dotProduct]
          exact congrArg Neg.neg (dotProduct_comm _ _)
        linarith
      linarith
    obtain ⟨i, hi⟩ := hU_ex
    refine ⟨hS1_np, ⟨i, ?_⟩⟩
    rw [hP2_eq, Matrix.add_mulVec, Pi.add_apply]; linarith [hS1_np i]
  · ext i k
    simp only [domAdjMat, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h
    · exfalso; obtain ⟨hik, hno⟩ := h
      have hki_ne : k ≠ i := fun heq => by subst heq; rw [D.irrefl] at hik; cases hik
      obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff 2 k i).mp (hdiam k i hki_ne)
      interval_cases t
      · obtain ⟨w, hkw, hwi⟩ := hw; change w = i at hwi; subst w
        rw [D.antisymm i k hik] at hkw; cases hkw
      · obtain ⟨j, hkj, z, hji, hzi⟩ := hw; change z = i at hzi; subst z
        exact hno ⟨j, hkj, hji⟩
    · rfl

/-- General lexicographic substitution `H[B_1, ..., B_r]` indexed via `Fintype.equivFin`. -/
noncomputable def lexSub {r : ℕ} (H : OrientedDigraph r) {sz : Fin r → ℕ}
    (B : (a : Fin r) → OrientedDigraph (sz a)) :
    OrientedDigraph (Fintype.card (Σ a : Fin r, Fin (sz a))) :=
  let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
  { adj := fun x y =>
      let p := e.symm x
      let q := e.symm y
      if h : p.1 = q.1 then (B p.1).adj p.2 (h ▸ q.2) else H.adj p.1 q.1
    irrefl := fun x => by simp [(B (e.symm x).1).irrefl]
    antisymm := fun x y hxy => by
      rcases hx : e.symm x with ⟨a1, u1⟩
      rcases hy : e.symm y with ⟨a2, u2⟩
      by_cases h : a1 = a2
      · subst h
        have hxy' : (B a1).adj u1 u2 = true := by
          dsimp only at hxy; rw [hx, hy] at hxy; simpa using hxy
        dsimp only; simp [(B a1).antisymm u1 u2 hxy']
      · have hxy' : H.adj a1 a2 = true := by
          dsimp only at hxy; rw [hx, hy] at hxy; simpa [h] using hxy
        dsimp only; simp [Ne.symm h, H.antisymm a1 a2 hxy'] }

private lemma lexSub_adj_same {r : ℕ} (H : OrientedDigraph r) {sz : Fin r → ℕ}
    (B : (a : Fin r) → OrientedDigraph (sz a))
    (x y : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))))
    (a : Fin r) (u v : Fin (sz a))
    (hx : (Fintype.equivFin (Σ a : Fin r, Fin (sz a))).symm x = ⟨a, u⟩)
    (hy : (Fintype.equivFin (Σ a : Fin r, Fin (sz a))).symm y = ⟨a, v⟩) :
    (lexSub H B).adj x y = (B a).adj u v := by
  have hgen : ∀ (p q : Σ a : Fin r, Fin (sz a)), p = ⟨a, u⟩ → q = ⟨a, v⟩ →
      (if h : p.1 = q.1 then (B p.1).adj p.2 (h ▸ q.2) else H.adj p.1 q.1) = (B a).adj u v := by
    rintro _ _ rfl rfl; simp
  exact hgen _ _ hx hy

private lemma lexSub_adj_ne {r : ℕ} (H : OrientedDigraph r) {sz : Fin r → ℕ}
    (B : (a : Fin r) → OrientedDigraph (sz a))
    (x y : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))))
    (a b : Fin r) (u : Fin (sz a)) (v : Fin (sz b))
    (hx : (Fintype.equivFin (Σ a : Fin r, Fin (sz a))).symm x = ⟨a, u⟩)
    (hy : (Fintype.equivFin (Σ a : Fin r, Fin (sz a))).symm y = ⟨b, v⟩)
    (hab : a ≠ b) :
    (lexSub H B).adj x y = H.adj a b := by
  simp [lexSub, hx, hy, hab]

lemma lexSub_not_hasDirectedCycleLe {r k : ℕ} (H : OrientedDigraph r) {sz : Fin r → ℕ}
    (B : (a : Fin r) → OrientedDigraph (sz a))
    (hH : ¬H.hasDirectedCycleLe k) (hB : ∀ a : Fin r, ¬(B a).hasDirectedCycleLe k) :
    ¬(lexSub H B).hasDirectedCycleLe k := by
  let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
  have hproj : ∀ (t : ℕ) (x y : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))))
      (a b : Fin r) (u : Fin (sz a)) (v : Fin (sz b)),
      e.symm x = ⟨a, u⟩ → e.symm y = ⟨b, v⟩ →
      1 ≤ t → (lexSub H B).hasWalk t x y →
      (∃ h : a = b, (B a).hasWalk t u (h ▸ v)) ∨
      ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ t ∧ H.hasWalk t' a b := by
    intro t; induction t with
    | zero => intro _ _ _ _ _ _ _ _ ht; omega
    | succ t ih =>
        intro x y a b u v hx hy _ ⟨w, hxw, hwy⟩
        cases t with
        | zero =>
            change w = y at hwy; subst w
            by_cases h : a = b
            · subst h
              rw [lexSub_adj_same H B x y a u v hx hy] at hxw
              exact Or.inl ⟨rfl, ⟨v, hxw, rfl⟩⟩
            · rw [lexSub_adj_ne H B x y a b u v hx hy h] at hxw
              exact Or.inr ⟨1, le_rfl, le_rfl, ⟨b, hxw, rfl⟩⟩
        | succ t' =>
            rcases hw : e.symm w with ⟨c, z⟩
            by_cases h : a = c
            · subst h
              rw [lexSub_adj_same H B x w a u z hx hw] at hxw
              rcases ih w y a b z v hw hy (by omega) hwy with ⟨heq, hBwy⟩ | ⟨s, hs1, hst, hHwy⟩
              · subst heq; exact Or.inl ⟨rfl, ⟨z, hxw, hBwy⟩⟩
              · exact Or.inr ⟨s, hs1, by omega, hHwy⟩
            · rw [lexSub_adj_ne H B x w a c u z hx hw h] at hxw
              rcases ih w y c b z v hw hy (by omega) hwy with ⟨heq, _⟩ | ⟨s, hs1, hst, hHwy⟩
              · subst heq; exact Or.inr ⟨1, le_rfl, by omega, ⟨c, hxw, rfl⟩⟩
              · exact Or.inr ⟨1 + s, by omega, by omega, H.hasWalk_trans ⟨c, hxw, rfl⟩ hHwy⟩
  rintro ⟨t, ht1, htk, x, hx⟩
  rcases hxe : e.symm x with ⟨a, u⟩
  rcases hproj t x x a a u u hxe hxe ht1 hx with ⟨_, hBw⟩ | ⟨t', ht1', htt, hHw⟩
  · exact hB a ⟨t, ht1, htk, u, hBw⟩
  · exact hH ⟨t', ht1', htt.trans htk, a, hHw⟩

/-- **`vertexTransitive_weighted_pb_pow2_and_lexSub` (Neon #2 `P-T4`):**
    1. On every finite vertex-transitive `QFree(2^m)` digraph (`m ≥ 1`), uniform `p_0 = 1/n`
       certifies `P_{2^m}(D)ᵀ p_0 ≤ 0`, giving weighted `PB(2^m)` (hence arbitrary-weight
       `CH(2^m)` and `CH(2^m + 1)` if `QFree(2^m + 1)`).
    2. Product-dual preservation of `P_k(D)ᵀ p ≤ 0` under arbitrary lexicographic substitution
       `lexSub H B` (with `H ∈ QFree(k)`). -/
theorem vertexTransitive_weighted_pb_pow2_and_lexSub :
    (∀ {n m : ℕ}, 1 ≤ m → 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe (2 ^ m) →
      (∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n), σ u = v ∧ ∀ a b, D.adj (σ a) (σ b) = D.adj a b) →
      let p0 : Fin n → ℝ := fun _ => 1 / (n : ℝ)
      (∀ v : Fin n, ((pbkMat (2 ^ m) D).transpose.mulVec p0) v ≤ 0) ∧
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        (∃ i, (pbkMat (2 ^ m) D).mulVec x i ≤ 0) ∧
        (∃ i, x i + (2 ^ m : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1) ∧
        (¬D.hasDirectedCycleLe (2 ^ m + 1) →
          ∃ i, x i + ((2 ^ m : ℝ) + 1) * (∑ j ∈ D.outNbrs i, x j) ≤ 1))) ∧
    (∀ {r k : ℕ}, 1 ≤ k → ∀ (H : OrientedDigraph r), ¬H.hasDirectedCycleLe k →
      ∀ {sz : Fin r → ℕ} (B : (a : Fin r) → OrientedDigraph (sz a))
        (q : Fin r → ℝ) (rDual : (a : Fin r) → Fin (sz a) → ℝ),
        (∀ a, 0 ≤ q a) → (∀ a, ((pbkMat k H).transpose.mulVec q) a ≤ 0) →
        (∀ a u, 0 ≤ rDual a u) → (∀ a, ∑ u, rDual a u = 1) →
        (∀ a u, ((pbkMat k (B a)).transpose.mulVec (rDual a)) u ≤ 0) →
        let e := Fintype.equivFin (Σ a : Fin r, Fin (sz a))
        let D := lexSub H B
        let p : Fin (Fintype.card (Σ a : Fin r, Fin (sz a))) → ℝ :=
          fun i => q (e.symm i).1 * rDual (e.symm i).1 (e.symm i).2
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = ∑ a, q a ∧
        ∀ i, ((pbkMat k D).transpose.mulVec p) i ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro n m hm hn D hfree hvt p0
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hball_eq : ∀ (r : ℕ) (u v : Fin n),
        (D.kStrictBall r u).card = (D.kStrictBall r v).card := fun r u v => by
      obtain ⟨σ, hσu, hσ⟩ := hvt u v
      have hwalk_σ : ∀ (t : ℕ) (a b : Fin n), D.hasWalk t a b → D.hasWalk t (σ a) (σ b) := by
        intro t; induction t with
        | zero => intro a b h; change a = b at h; subst h; rfl
        | succ t ih => intro a b ⟨w, haw, hwb⟩; exact ⟨σ w, by rw [hσ]; exact haw, ih w b hwb⟩
      have hwalk_inv : ∀ (t : ℕ) (a b : Fin n), D.hasWalk t a b → D.hasWalk t (σ.symm a) (σ.symm b) := by
        intro t; induction t with
        | zero => intro a b h; change a = b at h; subst h; rfl
        | succ t ih =>
            intro a b ⟨w, haw, hwb⟩
            refine ⟨σ.symm w, ?_, ih w b hwb⟩
            have := hσ (σ.symm a) (σ.symm w); simp at this; rw [← this]; exact haw
      refine Finset.card_bij (fun w _ => σ w)
        (fun w hw => by
          obtain ⟨hnu, hbm⟩ := Finset.mem_erase.mp hw
          obtain ⟨t, ht1, htr, hww⟩ := (D.cumBall_eq_true_iff r u w).mp (Finset.mem_filter.mp hbm).2
          exact Finset.mem_erase.mpr ⟨fun heq => hnu (σ.injective (by rwa [hσu])),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff r v _).mpr ⟨t, ht1, htr, hσu ▸ hwalk_σ t u w hww⟩⟩⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun w hw => by
          obtain ⟨hnv, hbm⟩ := Finset.mem_erase.mp hw
          obtain ⟨t, ht1, htr, hww⟩ := (D.cumBall_eq_true_iff r v w).mp (Finset.mem_filter.mp hbm).2
          refine ⟨σ.symm w, Finset.mem_erase.mpr ⟨fun heq => hnv (by
              have := congrArg σ heq; simp [hσu] at this; exact this),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff r u _).mpr ⟨t, ht1, htr, by
                have hsu : σ.symm v = u := by rw [← hσu, Equiv.symm_apply_apply]
                exact hsu ▸ hwalk_inv t v w hww⟩⟩⟩, by simp⟩)
    have hcb1 : ∀ u v : Fin n, D.cumBall 1 u v = true ↔ D.adj u v = true := fun u v => by
      rw [D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, ht1, ht2, hw⟩
        have ht : t = 1 := by omega
        subst ht; obtain ⟨z, huz, hzv⟩ := hw; change z = v at hzv; subst z; exact huz
      · intro h; exact ⟨1, le_rfl, le_rfl, ⟨v, h, rfl⟩⟩
    have hdeg_eq : ∀ u v : Fin n, D.outDeg u = D.outDeg v := fun u v => by
      have h1 : ∀ w, D.kStrictBall 1 w = D.outNbrs w := fun w => by
        have hfree1 := D.not_hasDirectedCycleLe_of_le (by have := Nat.one_le_two_pow (n := m); omega) hfree
        rw [D.kStrictBall_eq_kOutBall hfree1]; ext z
        simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, hcb1]
      unfold OrientedDigraph.outDeg; rw [← h1 u, ← h1 v]; exact hball_eq 1 u v
    have hin_eq : ∀ u v : Fin n, D.inDeg u = D.inDeg v := fun u v => by
      obtain ⟨σ, hσu, hσ⟩ := hvt u v
      refine Finset.card_bij (fun w _ => σ w)
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hw).2; rw [← hσu, hσ]; exact this⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun w hw => ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := (Finset.mem_filter.mp hw).2
          have := hσ (σ.symm w) u; simp [hσu] at this; rwa [← this]⟩, by simp⟩)
    have hin_eq_out : ∀ v : Fin n, D.inDeg v = D.outDeg v := fun v => by
      have hsum : ∑ u : Fin n, D.inDeg u = ∑ u : Fin n, D.outDeg u := by
        simp only [OrientedDigraph.inDeg, OrientedDigraph.outDeg,
          OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]
        exact Finset.sum_comm
      have hL : ∑ u : Fin n, D.inDeg u = n * D.inDeg v := by
        rw [Finset.sum_congr rfl fun u _ => hin_eq u v]; simp
      have hR : ∑ u : Fin n, D.outDeg u = n * D.outDeg v := by
        rw [Finset.sum_congr rfl fun u _ => hdeg_eq u v]; simp
      exact Nat.eq_of_mul_eq_mul_left hn (hL.symm.trans (hsum.trans hR))
    have hpow : ∀ t : ℕ, t ≤ m → ∀ v : Fin n, 2 ^ t * D.outDeg v ≤ (D.kStrictBall (2 ^ t) v).card := by
      intro t; induction t with
      | zero =>
          intro _ v
          have h1 : D.kStrictBall 1 v = D.outNbrs v := by
            have hfree1 := D.not_hasDirectedCycleLe_of_le (Nat.one_le_two_pow (n := m)) hfree
            rw [D.kStrictBall_eq_kOutBall hfree1]; ext z
            simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
              Finset.mem_univ, true_and, hcb1]
          simp [h1, OrientedDigraph.outDeg]
      | succ t ih =>
          intro ht v
          have hfree_r : ¬D.hasDirectedCycleLe (2 * 2 ^ t) :=
            D.not_hasDirectedCycleLe_of_le (by
              have : 2 * 2 ^ t = 2 ^ (t + 1) := by ring
              rw [this]; exact Nat.pow_le_pow_right (by omega) ht) hfree
          obtain ⟨i, hi⟩ := dyadic_oai_pow_bound (r := 2 ^ t) Nat.one_le_two_pow hn D hfree_r
            p0 (fun _ => by positivity) (by simp [p0, ne_of_gt hn_pos])
          simp only [p0, Finset.sum_const, nsmul_eq_mul] at hi
          have hstep : 2 * (D.kStrictBall (2 ^ t) i).card ≤ (D.kStrictBall (2 * 2 ^ t) i).card := by
            have hreal : (2 * (D.kStrictBall (2 ^ t) i).card : ℝ) ≤
                ((D.kStrictBall (2 * 2 ^ t) i).card : ℝ) := by
              have := mul_le_mul_of_nonneg_right hi (le_of_lt hn_pos)
              have hcancel : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hn_pos)
              nlinarith
            exact_mod_cast hreal
          rw [hball_eq (2 ^ t) i v, hball_eq (2 * 2 ^ t) i v] at hstep
          have hih := ih (by omega) v
          rw [show 2 ^ (t + 1) = 2 * 2 ^ t by ring]
          calc 2 * 2 ^ t * D.outDeg v = 2 * (2 ^ t * D.outDeg v) := by ring
            _ ≤ 2 * (D.kStrictBall (2 ^ t) v).card := Nat.mul_le_mul_left 2 hih
            _ ≤ (D.kStrictBall (2 * 2 ^ t) v).card := hstep
    have hp0_le : ∀ v : Fin n, ((pbkMat (2 ^ m) D).transpose.mulVec p0) v ≤ 0 := fun v => by
      have heval : ((pbkMat (2 ^ m) D).transpose.mulVec p0) v =
          ((2 ^ m : ℝ) * (D.inDeg v : ℝ) - ((D.kStrictBall (2 ^ m) v).card : ℝ)) / (n : ℝ) := by
        simp only [pbkMat, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
          Matrix.smul_apply, smul_eq_mul, OrientedDigraph.adjMat, kBallMat, Matrix.of_apply,
          p0, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : ∑ j : Fin n, (if D.adj j v = true then (1 : ℝ) else 0) = (D.inDeg v : ℝ) := by
          rw [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
        have h2 : ∑ j : Fin n, (if D.cumBall (2 ^ m) v j = true then (1 : ℝ) else 0) =
            ((D.kStrictBall (2 ^ m) v).card : ℝ) := by
          rw [D.kStrictBall_eq_kOutBall hfree, OrientedDigraph.kOutBall, Finset.card_filter,
            Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
        rw [h1, h2]; push_cast; ring
      rw [heval]; refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hn_pos)
      have hcard := hpow m le_rfl v; rw [← hin_eq_out v] at hcard
      have hreal : ((2 ^ m * D.inDeg v : ℕ) : ℝ) ≤ ((D.kStrictBall (2 ^ m) v).card : ℝ) := by
        exact_mod_cast hcard
      push_cast at hreal; linarith
    refine ⟨hp0_le, fun x hx_nn hx_sum => ?_⟩
    have hpb : ∃ i, (pbkMat (2 ^ m) D).mulVec x i ≤ 0 := by
      by_contra hall; push Not at hall
      have hpos : 0 < dotProduct p0 ((pbkMat (2 ^ m) D).mulVec x) :=
        Finset.sum_pos (fun i _ => mul_pos (by dsimp [p0]; positivity) (hall i))
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hle : dotProduct p0 ((pbkMat (2 ^ m) D).mulVec x) ≤ 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        exact Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hx_nn v) (hp0_le v)
      linarith
    have ⟨hch1, hch2⟩ := pbK_implies_CH_k_and_succ D x hx_nn hx_sum hpb
    exact ⟨hpb, by simpa using hch1 hfree, fun hfree1 => by simpa using hch2 hfree1⟩
  · intro r k hk H hH_free sz B q rDual hq_nn hq_le hr_nn hr_sum hr_le e D p
    have hp_nn : ∀ i, 0 ≤ p i := fun i => mul_nonneg (hq_nn _) (hr_nn _ _)
    have hp_sum : ∑ i, p i = ∑ a, q a := by
      have : ∑ i, p i = ∑ s : Σ a : Fin r, Fin (sz a), q s.1 * rDual s.1 s.2 :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [this, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun a _ => by dsimp only; rw [← Finset.mul_sum, hr_sum a, mul_one]
    refine ⟨hp_nn, hp_sum, fun i => ?_⟩
    set a := (e.symm i).1; set u := (e.symm i).2
    have hi_symm : e.symm i = ⟨a, u⟩ := (Sigma.eta _).symm
    have hD_in : ∑ j : Fin (Fintype.card (Σ b : Fin r, Fin (sz b))), D.adjMat j i * p j =
        q a * (∑ v ∈ (B a).inNbrs u, rDual a v) + ∑ b ∈ H.inNbrs a, q b := by
      have hsig : ∑ j, D.adjMat j i * p j =
          ∑ s : Σ b : Fin r, Fin (sz b),
            (if D.adj (e s) i = true then (1 : ℝ) else 0) * (q s.1 * rDual s.1 s.2) :=
        Fintype.sum_equiv e.symm _ _ fun j => by simp [D, OrientedDigraph.adjMat, p]
      rw [hsig, Fintype.sum_sigma]
      have hsplit : ∀ b : Fin r,
          ∑ v : Fin (sz b),
            (if D.adj (e ⟨b, v⟩) i = true then (1 : ℝ) else 0) * (q b * rDual b v) =
          if b = a then q a * ∑ v ∈ (B a).inNbrs u, rDual a v
          else if b ∈ H.inNbrs a then q b else 0 := fun b => by
        by_cases hba : b = a
        · subst b; rw [ite_eq_left rfl]
          simp only [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hcond : D.adj (e ⟨a, v⟩) i = (B a).adj v u :=
            lexSub_adj_same H B _ _ a v u (Equiv.symm_apply_apply _ _) hi_symm
          rw [hcond]; split_ifs <;> ring
        · simp only [hba, ↓reduceIte]
          have hcond : ∀ v : Fin (sz b), D.adj (e ⟨b, v⟩) i = H.adj b a := fun v =>
            lexSub_adj_ne H B _ _ b a v u (Equiv.symm_apply_apply _ _) hi_symm hba
          simp_rw [hcond]
          by_cases hH : H.adj b a = true
          · have hmem : b ∈ H.inNbrs a := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hH⟩
            simp [hH, hmem, ← Finset.mul_sum, hr_sum b]
          · have hnm : b ∉ H.inNbrs a := fun hm => hH (Finset.mem_filter.mp hm).2
            simp [hH, hnm]
      simp_rw [hsplit]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [↓reduceIte]; congr 1
      have h1 : ∑ b ∈ Finset.univ.erase a,
          (if b = a then q a * ∑ v ∈ (B a).inNbrs u, rDual a v
            else if b ∈ H.inNbrs a then q b else 0) =
          ∑ b ∈ Finset.univ.erase a, if b ∈ H.inNbrs a then q b else 0 :=
        Finset.sum_congr rfl fun b hb => by
          have : b ≠ a := (Finset.mem_erase.mp hb).1
          simp [this]
      rw [h1, ← Finset.sum_filter]
      have hf : (Finset.univ.erase a).filter (fun b => b ∈ H.inNbrs a) = H.inNbrs a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          and_iff_right_iff_imp]
        intro hb heq; subst heq; have := (Finset.mem_filter.mp hb).2; rw [H.irrefl] at this; cases this
      rw [hf]
    have hD_ball : q a * (∑ v ∈ (B a).kOutBall k u, rDual a v) + ∑ b ∈ H.kOutBall k a, q b ≤
        ∑ j : Fin (Fintype.card (Σ b : Fin r, Fin (sz b))), kBallMat k D i j * p j := by
      have hsig : ∑ j, kBallMat k D i j * p j =
          ∑ s : Σ b : Fin r, Fin (sz b),
            (if D.cumBall k i (e s) = true then (1 : ℝ) else 0) * (q s.1 * rDual s.1 s.2) :=
        Fintype.sum_equiv e.symm _ _ fun j => by simp [kBallMat, p]
      rw [hsig, Fintype.sum_sigma]
      have hterm_ge : ∀ b : Fin r,
          (if b = a then q a * ∑ v ∈ (B a).kOutBall k u, rDual a v
           else if b ∈ H.kOutBall k a then q b else 0) ≤
          ∑ v : Fin (sz b),
            (if D.cumBall k i (e ⟨b, v⟩) = true then (1 : ℝ) else 0) * (q b * rDual b v) := by
        intro b
        by_cases hba : b = a
        · subst b; rw [ite_eq_left rfl]
          simp only [OrientedDigraph.kOutBall, Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          have hlift : ∀ (t : ℕ) (w1 w2 : Fin (sz a)),
              (B a).hasWalk t w1 w2 → D.hasWalk t (e ⟨a, w1⟩) (e ⟨a, w2⟩) := by
            intro t; induction t with
            | zero => intro w1 w2 h; change w1 = w2 at h; subst h; rfl
            | succ t ih =>
                intro w1 w2 ⟨z, h1, h2⟩
                refine ⟨e ⟨a, z⟩, ?_, ih z w2 h2⟩
                rw [show D.adj (e ⟨a, w1⟩) (e ⟨a, z⟩) = (B a).adj w1 z from
                  lexSub_adj_same H B _ _ a w1 z (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)]
                exact h1
          by_cases hcb : (B a).cumBall k u v = true
          · obtain ⟨t, ht1, htk, hw⟩ := ((B a).cumBall_eq_true_iff k u v).mp hcb
            have hi_eq : i = e ⟨a, u⟩ := by rw [← hi_symm, Equiv.apply_symm_apply]
            have hcbD : D.cumBall k i (e ⟨a, v⟩) = true :=
              (D.cumBall_eq_true_iff k i _).mpr ⟨t, ht1, htk, hi_eq ▸ hlift t u v hw⟩
            simp [hcb, hcbD]
          · simp [hcb]
            split_ifs
            · exact mul_nonneg (hq_nn a) (hr_nn a v)
            · norm_num
        · simp only [hba, ↓reduceIte]
          by_cases hcbH : b ∈ H.kOutBall k a
          · obtain ⟨t, ht1, htk, hw⟩ := (H.cumBall_eq_true_iff k a b).mp (Finset.mem_filter.mp hcbH).2
            have hlift_H : ∀ (s : ℕ) (c1 c2 : Fin r) (w1 : Fin (sz c1)) (w2 : Fin (sz c2)),
                1 ≤ s → H.hasWalk s c1 c2 → D.hasWalk s (e ⟨c1, w1⟩) (e ⟨c2, w2⟩) := by
              intro s; induction s with
              | zero => intro _ _ _ _ hs; omega
              | succ s ih =>
                  intro c1 c2 w1 w2 _ ⟨c', h1, h2⟩
                  cases s with
                  | zero =>
                      change c' = c2 at h2; subst c'
                      have hne : c1 ≠ c2 := fun h => by subst c1; rw [H.irrefl] at h1; cases h1
                      exact ⟨e ⟨c2, w2⟩, by
                        rw [show D.adj (e ⟨c1, w1⟩) (e ⟨c2, w2⟩) = H.adj c1 c2 from
                          lexSub_adj_ne H B _ _ c1 c2 w1 w2 (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _) hne]
                        exact h1, rfl⟩
                  | succ s' =>
                      have hne : c1 ≠ c' := fun h => by subst c1; rw [H.irrefl] at h1; cases h1
                      by_cases hsz : 0 < sz c'
                      · exact ⟨e ⟨c', ⟨0, hsz⟩⟩, by
                          rw [show D.adj (e ⟨c1, w1⟩) (e ⟨c', ⟨0, hsz⟩⟩) = H.adj c1 c' from
                            lexSub_adj_ne H B _ _ c1 c' w1 ⟨0, hsz⟩ (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _) hne]
                          exact h1,
                          ih c' c2 ⟨0, hsz⟩ w2 (by omega) h2⟩
                      · have hsum1 := hr_sum c'
                        have hemp : (Finset.univ : Finset (Fin (sz c'))) = ∅ := by
                          ext x; exact absurd x.isLt (by omega)
                        rw [hemp, Finset.sum_empty] at hsum1; norm_num at hsum1
            have hsum_eq : ∑ v : Fin (sz b),
                (if D.cumBall k i (e ⟨b, v⟩) = true then (1 : ℝ) else 0) * (q b * rDual b v) = q b := by
              have hval : ∀ v : Fin (sz b), D.cumBall k i (e ⟨b, v⟩) = true := fun v =>
                (D.cumBall_eq_true_iff k i _).mpr ⟨t, ht1, htk, by
                  have hi_eq : i = e ⟨a, u⟩ := by rw [← hi_symm, Equiv.apply_symm_apply]
                  exact hi_eq ▸ hlift_H t a b u v ht1 hw⟩
              simp only [hval, ↓reduceIte, one_mul]
              rw [← Finset.mul_sum, hr_sum b, mul_one]
            rw [ite_eq_left hcbH, hsum_eq]
          · simp only [hcbH, ↓reduceIte]
            exact Finset.sum_nonneg fun v _ => mul_nonneg (by split_ifs <;> norm_num)
              (mul_nonneg (hq_nn b) (hr_nn b v))
      have hsum_ge := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm_ge b
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at hsum_ge
      simp only [↓reduceIte] at hsum_ge
      have h1 : ∑ b ∈ Finset.univ.erase a,
          (if b = a then q a * ∑ v ∈ (B a).kOutBall k u, rDual a v
            else if b ∈ H.kOutBall k a then q b else 0) = ∑ b ∈ H.kOutBall k a, q b := by
        calc _ = ∑ b ∈ Finset.univ.erase a, if b ∈ H.kOutBall k a then q b else 0 :=
              Finset.sum_congr rfl fun b hb => by
                have : b ≠ a := (Finset.mem_erase.mp hb).1; simp [this]
          _ = ∑ b ∈ (Finset.univ.erase a).filter (· ∈ H.kOutBall k a), q b := by rw [← Finset.sum_filter]
          _ = ∑ b ∈ H.kOutBall k a, q b := by
              congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, and_iff_right_iff_imp]
              intro hb heq; subst b; exact H.self_not_mem_kOutBall hH_free a hb
      rw [h1] at hsum_ge; exact hsum_ge
    have hP_eval : ∀ {m : ℕ} (E : OrientedDigraph m) (v : Fin m) (y : Fin m → ℝ),
        ((pbkMat k E).transpose.mulVec y) v =
          (k : ℝ) * (∑ j ∈ E.inNbrs v, y j) - ∑ j ∈ E.kOutBall k v, y j := fun E v y => by
      simp only [pbkMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, OrientedDigraph.adjMat,
        kBallMat, Matrix.of_apply, OrientedDigraph.inNbrs, OrientedDigraph.kOutBall,
        Finset.sum_filter, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      exact congrArg₂ (· - ·)
        (congrArg ((k : ℝ) * ·) (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring))
        (Finset.sum_congr rfl fun j _ => by split_ifs <;> ring)
    have hD_eval : ((pbkMat k D).transpose.mulVec p) i =
        (k : ℝ) * (∑ j, D.adjMat j i * p j) - ∑ j, kBallMat k D i j * p j := by
      simp only [pbkMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
    rw [hD_eval, hD_in]
    have hH_le := hq_le a; rw [hP_eval] at hH_le
    have hB_le := hr_le a u; rw [hP_eval] at hB_le
    nlinarith [hq_nn a, hD_ball]

/-- **`exact_weighted_two_path_bilinear_identity` (Neon #2 `P-T5`):**
    Exact zero-slack weighted 2-path bilinear identity for every finite oriented graph `D`
    and all vectors `x, y : Fin n → ℝ`. -/
theorem exact_weighted_two_path_bilinear_identity {n : ℕ} (D : OrientedDigraph n)
    (x y : Fin n → ℝ) :
    let Gin (v : Fin n) :=
      ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, if D.isGap u w = true then x u * x w else 0
    let s2revSet (v : Fin n) := D.kInBall 2 v \ D.inNbrs v
    let Mmiss (v : Fin n) :=
      ∑ u ∈ s2revSet v, x u * ∑ w ∈ D.inNbrs v, if D.adj u w = true then 0 else x w
    ∑ w : Fin n, x w * (∑ u ∈ D.inNbrs w, x u) * (∑ v ∈ D.outNbrs w, y v) =
      ∑ v : Fin n, y v *
        ((1 / 2 : ℝ) * ((∑ u ∈ D.inNbrs v, x u) ^ 2 - (∑ u ∈ D.inNbrs v, (x u) ^ 2) - Gin v) +
          (∑ u ∈ D.inNbrs v, x u) * (∑ u ∈ s2revSet v, x u) - Mmiss v) := by
  intro Gin s2revSet Mmiss
  have hlhs : ∑ w : Fin n, x w * (∑ u ∈ D.inNbrs w, x u) * (∑ v ∈ D.outNbrs w, y v) =
      ∑ v : Fin n, y v * ∑ w ∈ D.inNbrs v, ∑ u ∈ D.inNbrs w, x u * x w := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, OrientedDigraph.outNbrs, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [OrientedDigraph.inNbrs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwv : D.adj w v = true
    · simp only [hwv, ↓reduceIte]
      exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    · simp [hwv]
  rw [hlhs]; refine Finset.sum_congr rfl fun v _ => ?_; congr 1
  have hpart_w : ∑ w ∈ D.inNbrs v, ∑ u ∈ D.inNbrs w, x u * x w =
      (∑ w ∈ D.inNbrs v, ∑ u ∈ D.inNbrs v, if D.adj u w = true then x u * x w else 0) +
      (∑ w ∈ D.inNbrs v, ∑ u ∈ s2revSet v, if D.adj u w = true then x u * x w else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwv : D.adj w v = true := (Finset.mem_filter.mp hw).2
    have hdisj : Disjoint (D.inNbrs v) (s2revSet v) := disjoint_sdiff_self_right
    have hsub : D.inNbrs w ⊆ D.inNbrs v ∪ s2revSet v := fun u hu => by
      have huw : D.adj u w = true := (Finset.mem_filter.mp hu).2
      by_cases huv : u ∈ D.inNbrs v
      · exact Finset.mem_union_left _ huv
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u,
            (D.cumBall_eq_true_iff 2 u v).mpr ⟨2, by omega, le_rfl, ⟨w, huw, v, hwv, rfl⟩⟩⟩, huv⟩)
    calc ∑ u ∈ D.inNbrs w, x u * x w
        = ∑ u ∈ D.inNbrs v ∪ s2revSet v, if D.adj u w = true then x u * x w else 0 := by
            rw [← Finset.sum_filter]; congr 1; ext u
            simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; exact ⟨hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩), h⟩
            · exact And.right
      _ = _ := Finset.sum_union hdisj
  have h1 : 2 * (∑ w ∈ D.inNbrs v, ∑ u ∈ D.inNbrs v, if D.adj u w = true then x u * x w else 0) =
      (∑ u ∈ D.inNbrs v, x u) ^ 2 - (∑ u ∈ D.inNbrs v, (x u) ^ 2) - Gin v := by
    have hsq : (∑ u ∈ D.inNbrs v, x u) ^ 2 =
        ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, x u * x w := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    have hdiag : ∑ u ∈ D.inNbrs v, (x u) ^ 2 =
        ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, if u = w then x u * x w else 0 :=
      Finset.sum_congr rfl fun u hu => by simp [hu, sq]
    have hswap : ∑ w ∈ D.inNbrs v, ∑ u ∈ D.inNbrs v, (if D.adj u w = true then x u * x w else 0) =
        ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, (if D.adj u w = true then x u * x w else 0) :=
      Finset.sum_comm
    have hrev : ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, (if D.adj u w = true then x u * x w else 0) =
        ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, (if D.adj w u = true then x u * x w else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
        split_ifs <;> ring
    rw [hswap, hsq, hdiag]; dsimp only [Gin]
    have hcomb : ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v,
        ((if D.adj u w = true then x u * x w else 0) +
         (if D.adj w u = true then x u * x w else 0) +
         (if u = w then x u * x w else 0) +
         (if D.isGap u w = true then x u * x w else 0)) =
        ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, x u * x w :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by
        by_cases heq : u = w
        · subst heq; simp [D.irrefl, OrientedDigraph.isGap]
        · by_cases h1 : D.adj u w = true
          · simp [heq, h1, D.antisymm u w h1, OrientedDigraph.isGap]
          · by_cases h2 : D.adj w u = true
            · simp [heq, h1, h2, OrientedDigraph.isGap]
            · have hg : D.isGap u w = true := (D.isGap_eq_true_iff u w).mpr
                ⟨heq, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2⟩
              simp [heq, h1, h2, hg]
    simp only [Finset.sum_add_distrib] at hcomb
    linarith [hrev, hcomb]
  have h2 : ∑ w ∈ D.inNbrs v, ∑ u ∈ s2revSet v, (if D.adj u w = true then x u * x w else 0) =
      (∑ u ∈ D.inNbrs v, x u) * (∑ u ∈ s2revSet v, x u) - Mmiss v := by
    rw [Finset.sum_comm]
    have hprod : (∑ u ∈ D.inNbrs v, x u) * (∑ u ∈ s2revSet v, x u) =
        ∑ u ∈ s2revSet v, x u * ∑ w ∈ D.inNbrs v, x w := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    rw [hprod]; dsimp only [Mmiss]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  linarith [hpart_w, h1, h2]

/-- **`unconditional_two_d_le_l_plus_two_s2rev` (Neon #2 `P-T5`):**
    Unconditional weighted bound `∃ v ∈ supp(x), 2 d_v(x) ≤ l_v(x) + 2 s_2^{rev}(v; x)`
    for every finite oriented graph `D` and every `x ∈ Δ_n`. -/
theorem unconditional_two_d_le_l_plus_two_s2rev {n : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    let d (v : Fin n) := ∑ w ∈ D.outNbrs v, x w
    let l (v : Fin n) := ∑ u ∈ D.inNbrs v, x u
    let s2rev (v : Fin n) := ∑ u ∈ D.kInBall 2 v \ D.inNbrs v, x u
    (∑ v : Fin n, x v * l v * (2 * d v - l v - 2 * s2rev v) ≤ 0) ∧
    ∃ v : Fin n, 0 < x v ∧ 2 * d v ≤ l v + 2 * s2rev v := by
  intro d l s2rev
  have hid := exact_weighted_two_path_bilinear_identity D x x
  have hsum_np : ∑ v : Fin n, x v * l v * (2 * d v - l v - 2 * s2rev v) ≤ 0 := by
    have heq : ∑ v : Fin n, x v * l v * (2 * d v - l v - 2 * s2rev v) =
        -∑ v : Fin n, x v *
          ((∑ u ∈ D.inNbrs v, (x u) ^ 2) +
            (∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, if D.isGap u w = true then x u * x w else 0) +
            2 * ∑ u ∈ D.kInBall 2 v \ D.inNbrs v, x u *
              ∑ w ∈ D.inNbrs v, if D.adj u w = true then 0 else x w) := by
      have h2 := congrArg (2 * ·) hid
      rw [Finset.mul_sum, Finset.mul_sum] at h2
      have hL : ∑ v, 2 * (x v * l v * d v) = ∑ v, x v * l v * (2 * d v) :=
        Finset.sum_congr rfl fun v _ => by ring
      rw [hL] at h2
      calc ∑ v, x v * l v * (2 * d v - l v - 2 * s2rev v)
          = (∑ v, x v * l v * (2 * d v)) - (∑ v, x v * l v * (l v + 2 * s2rev v)) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
        _ = (∑ v, 2 * (x v * ((1 / 2 : ℝ) * (l v ^ 2 - (∑ u ∈ D.inNbrs v, (x u) ^ 2) -
                (∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, if D.isGap u w = true then x u * x w else 0)) +
                l v * s2rev v -
                ∑ u ∈ D.kInBall 2 v \ D.inNbrs v, x u *
                  ∑ w ∈ D.inNbrs v, if D.adj u w = true then 0 else x w))) -
              (∑ v, x v * l v * (l v + 2 * s2rev v)) := by rw [h2]
        _ = _ := by
              rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
    rw [heq]; refine neg_nonpos.mpr (Finset.sum_nonneg fun v _ => mul_nonneg (hx_nn v) ?_)
    have h1 : 0 ≤ ∑ u ∈ D.inNbrs v, (x u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ u ∈ D.inNbrs v, ∑ w ∈ D.inNbrs v, if D.isGap u w = true then x u * x w else 0 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => by
        split_ifs
        · exact mul_nonneg (hx_nn u) (hx_nn w)
        · norm_num
    have h3 : 0 ≤ ∑ u ∈ D.kInBall 2 v \ D.inNbrs v, x u *
        ∑ w ∈ D.inNbrs v, if D.adj u w = true then 0 else x w :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hx_nn u) (Finset.sum_nonneg fun w _ => by
        split_ifs
        · norm_num
        · exact hx_nn w)
    linarith
  refine ⟨hsum_np, ?_⟩
  by_cases hxl : ∃ v : Fin n, 0 < x v * l v
  · by_contra hall; push Not at hall
    have hpos : 0 < ∑ v : Fin n, x v * l v * (2 * d v - l v - 2 * s2rev v) := by
      obtain ⟨v0, hv0⟩ := hxl
      have hx0 : 0 < x v0 := by
        by_contra h; have : x v0 = 0 := le_antisymm (not_lt.mp h) (hx_nn v0); simp [this] at hv0
      refine Finset.sum_pos' (fun v _ => ?_) ⟨v0, Finset.mem_univ v0, mul_pos hv0 (by linarith [hall v0 hx0])⟩
      by_cases hv : 0 < x v
      · exact mul_nonneg (mul_nonneg (hx_nn v) (Finset.sum_nonneg fun _ _ => hx_nn _))
          (by linarith [hall v hv])
      · have : x v = 0 := le_antisymm (not_lt.mp hv) (hx_nn v); simp [this]
    linarith
  · push Not at hxl
    have hno_pos : ∃ v0 : Fin n, 0 < x v0 := by
      by_contra h0; push Not at h0
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hx_nn i)]
    obtain ⟨v0, hv0⟩ := hno_pos
    have hd0 : d v0 = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      by_contra hnz
      have hxw : 0 < x w := lt_of_le_of_ne (hx_nn w) (Ne.symm hnz)
      have hv_in : v0 ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, (Finset.mem_filter.mp hw).2⟩
      have hlw : 0 < l w := lt_of_lt_of_le hv0 (Finset.single_le_sum (f := x) (fun _ _ => hx_nn _) hv_in)
      linarith [hxl w, mul_pos hxw hlw]
    have hlnn : 0 ≤ l v0 := Finset.sum_nonneg fun _ _ => hx_nn _
    have hsnn : 0 ≤ s2rev v0 := Finset.sum_nonneg fun _ _ => hx_nn _
    exact ⟨v0, hv0, by linarith⟩

/-- Two-relation conflict predicate on `V₁ × V₂`: `r₁(a.1, b.1) ∧ r₂(b.2, a.2)`. -/
def Conflict₂ {V₁ V₂ : Type*} (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop)
    (a b : V₁ × V₂) : Prop :=
  r₁ a.1 b.1 ∧ r₂ b.2 a.2

/-- Two-relation support condition. -/
def Supported₂ {V : Type*} (r : V → V → Prop) (a : V → V → ℝ) : Prop :=
  ∀ x y, ¬r x y → a x y = 0

/-- Two-relation conflict-top corner set `Z₂`. -/
noncomputable def Z₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop) (R C : Finset (V₁ × V₂)) : Finset (V₁ × V₂) := by
  classical
  exact Finset.univ.filter fun z => ∃ p s, (p, z.2) ∈ R ∧ (z.1, s) ∈ C ∧ r₁ p z.1 ∧ r₂ s z.2

/-- Two-relation conflict-bottom corner set `H₂`. -/
noncomputable def H₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop) (R C : Finset (V₁ × V₂)) : Finset (V₁ × V₂) := by
  classical
  exact Finset.univ.filter fun h => ∃ i j, (h.1, j) ∈ R ∧ (i, h.2) ∈ C ∧ r₁ h.1 i ∧ r₂ h.2 j

/-- Two-relation pruning operator `L_{r₁}`. -/
noncomputable def matrixL₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop) (R C : Finset (V₁ × V₂)) (a : V₁ → V₁ → ℝ) :
    Matrix ↥(Z₂ r₁ r₂ R C) ↥R ℝ :=
  Matrix.of fun z left => if z.val.2 = left.val.2 then a left.val.1 z.val.1 else 0

/-- Two-relation pruning operator `N_{r₂}`. -/
noncomputable def matrixN₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop) (R C : Finset (V₁ × V₂)) (b : V₂ → V₂ → ℝ) :
    Matrix ↥C ↥(Z₂ r₁ r₂ R C) ℝ :=
  Matrix.of fun right z => if right.val.1 = z.val.1 then b right.val.2 z.val.2 else 0

/-- Two-relation pruning operator `B_{r₂}`. -/
noncomputable def matrixB₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop) (R C : Finset (V₁ × V₂)) (b : V₂ → V₂ → ℝ) :
    Matrix ↥(H₂ r₁ r₂ R C) ↥R ℝ :=
  Matrix.of fun h left => if h.val.1 = left.val.1 then b h.val.2 left.val.2 else 0

/-- Two-relation pruning operator `A_{r₁}`. -/
noncomputable def matrixA₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop) (R C : Finset (V₁ × V₂)) (a : V₁ → V₁ → ℝ) :
    Matrix ↥C ↥(H₂ r₁ r₂ R C) ℝ :=
  Matrix.of fun right h => if right.val.2 = h.val.2 then a h.val.1 right.val.1 else 0

/-- **`two_relation_commuting_square_pruning` (Neon #2 `P-T6`):**
    Exact commuting-square identity `N_{r₂} * L_{r₁} = A_{r₁} * B_{r₂}` lifted to ANY
    two independent binary relations `r₁` on `V₁` and `r₂` on `V₂`. -/
theorem two_relation_commuting_square_pruning {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (r₁ : V₁ → V₁ → Prop) (r₂ : V₂ → V₂ → Prop) (R C : Finset (V₁ × V₂))
    (a : V₁ → V₁ → ℝ) (b : V₂ → V₂ → ℝ)
    (ha : Supported₂ r₁ a) (hb : Supported₂ r₂ b) :
    matrixN₂ r₁ r₂ R C b * matrixL₂ r₁ r₂ R C a =
      matrixA₂ r₁ r₂ R C a * matrixB₂ r₁ r₂ R C b ∧
    ∀ (right : ↥C) (left : ↥R),
      (matrixN₂ r₁ r₂ R C b * matrixL₂ r₁ r₂ R C a) right left =
        a left.val.1 right.val.1 * b right.val.2 left.val.2 := by
  classical
  have hNL : ∀ (right : ↥C) (left : ↥R),
      (matrixN₂ r₁ r₂ R C b * matrixL₂ r₁ r₂ R C a) right left =
        a left.val.1 right.val.1 * b right.val.2 left.val.2 := fun right left => by
    by_cases hprod : a left.val.1 right.val.1 * b right.val.2 left.val.2 = 0
    · rw [hprod, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      dsimp only [matrixN₂, matrixL₂, Matrix.of_apply]
      by_cases hi : right.val.1 = z.val.1
      · by_cases hj : z.val.2 = left.val.2
        · rw [ite_eq_left hi, ite_eq_left hj, ← hi, hj, mul_comm]; exact hprod
        · rw [ite_eq_right hj, mul_zero]
      · rw [ite_eq_right hi, zero_mul]
    · have hr1 : r₁ left.val.1 right.val.1 := by
        by_contra h; exact hprod (by rw [ha _ _ h, zero_mul])
      have hr2 : r₂ right.val.2 left.val.2 := by
        by_contra h; exact hprod (by rw [hb _ _ h, mul_zero])
      let z0 : ↥(Z₂ r₁ r₂ R C) := ⟨(right.val.1, left.val.2), by
        simp only [Z₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨left.val.1, right.val.2, left.property, right.property, hr1, hr2⟩⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _)]
      · simp [matrixN₂, matrixL₂, z0, mul_comm]
      · intro z _ hne
        dsimp only [matrixN₂, matrixL₂, Matrix.of_apply]
        by_cases hi : right.val.1 = z.val.1
        · by_cases hj : z.val.2 = left.val.2
          · exact (hne (Subtype.ext (Prod.ext hi.symm hj))).elim
          · rw [ite_eq_right hj, mul_zero]
        · rw [ite_eq_right hi, zero_mul]
  have hAB : ∀ (right : ↥C) (left : ↥R),
      (matrixA₂ r₁ r₂ R C a * matrixB₂ r₁ r₂ R C b) right left =
        a left.val.1 right.val.1 * b right.val.2 left.val.2 := fun right left => by
    by_cases hprod : a left.val.1 right.val.1 * b right.val.2 left.val.2 = 0
    · rw [hprod, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun h _ => ?_
      dsimp only [matrixA₂, matrixB₂, Matrix.of_apply]
      by_cases hs : right.val.2 = h.val.2
      · by_cases hp : h.val.1 = left.val.1
        · rw [ite_eq_left hs, ite_eq_left hp, ← hs, hp]; exact hprod
        · rw [ite_eq_right hp, mul_zero]
      · rw [ite_eq_right hs, zero_mul]
    · have hr1 : r₁ left.val.1 right.val.1 := by
        by_contra h; exact hprod (by rw [ha _ _ h, zero_mul])
      have hr2 : r₂ right.val.2 left.val.2 := by
        by_contra h; exact hprod (by rw [hb _ _ h, mul_zero])
      let h0 : ↥(H₂ r₁ r₂ R C) := ⟨(left.val.1, right.val.2), by
        simp only [H₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨right.val.1, left.val.2, left.property, right.property, hr1, hr2⟩⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem h0 (Finset.mem_univ _)]
      · simp [matrixA₂, matrixB₂, h0]
      · intro h _ hne
        dsimp only [matrixA₂, matrixB₂, Matrix.of_apply]
        by_cases hs : right.val.2 = h.val.2
        · by_cases hp : h.val.1 = left.val.1
          · exact (hne (Subtype.ext (Prod.ext hp hs.symm))).elim
          · rw [ite_eq_right hp, mul_zero]
        · rw [ite_eq_right hs, zero_mul]
  exact ⟨by ext right left; rw [hNL, hAB], hNL⟩

/-- **`two_relation_self_conflict_adj_transpose` (Neon #2 `P-T6` Obstruction #1):**
    For `(r₁, r₂) = (A, Aᵀ)`, every arc `u → v` creates a diagonal self-conflict `(u, u) ↔ (v, v)`. -/
theorem two_relation_self_conflict_adj_transpose {n : ℕ} (D : OrientedDigraph n)
    {u v : Fin n} (huv : D.adj u v = true) :
    Conflict₂ (fun a b => D.adj a b = true) (fun a b => D.adj b a = true) (u, u) (v, v) :=
  ⟨huv, huv⟩

/-! ### Block D — Neon #3 All-`q` `L03` Tight-Balance, Mod-`q^(q+1)` Determinant,
          Normal `C_0` Nonsingularity, & `OAI × Π` Contraction (`3A.1`–`3A.4`, `3B.4(2)`) -/

/-- Tight `r`-regular cyclic interval digraph `C_{q r + 1}^{1..r}` for `q ≥ 2`. -/
def cycIntervalQ (q r : ℕ) (hq : 2 ≤ q) : OrientedDigraph (q * r + 1) where
  adj u v :=
    let N := q * r + 1
    let d := (v.val + N - u.val) % N
    decide (1 ≤ d ∧ d ≤ r)
  irrefl u := decide_eq_false (by
    have h0 : (u.val + (q * r + 1) - u.val) % (q * r + 1) = 0 := by
      rw [show u.val + (q * r + 1) - u.val = q * r + 1 by omega, Nat.mod_self]
    simp)
  antisymm u v huv := decide_eq_false (by
    obtain ⟨h1, h2⟩ := of_decide_eq_true huv
    rintro ⟨h3, h4⟩
    let N := q * r + 1
    have hu := u.isLt; have hv := v.isLt
    have h2r : 2 * r < N := by dsimp [N]; nlinarith
    have hsum : ((v.val + N - u.val) % N + (u.val + N - v.val) % N) % N = 0 := by
      rw [← Nat.add_mod, show v.val + N - u.val + (u.val + N - v.val) = 2 * N by omega,
        show 2 * N = N + N by ring, Nat.add_mod_right, Nat.mod_self]
    have hlt : (v.val + N - u.val) % N + (u.val + N - v.val) % N < N := by
      dsimp only [N]; have := Nat.add_le_add h2 h4; omega
    rw [Nat.mod_eq_of_lt hlt] at hsum
    dsimp only [N] at hsum; omega)

/-- **`l03_allQ_iff_unweighted_regular` (Neon #3 Theorem 3A.1):**
    Exact all-`q` (`q ≥ 3`) equivalence between weighted tight `QFree(q)` balance (`B_q p = 1, p > 0`)
    and unweighted `R`-out-regular `QFree(q)` digraphs on `q R + 1` vertices (both strong `L03`
    and weak `L03-weak`). -/
theorem l03_allQ_iff_unweighted_regular {q : ℕ} (hq : 3 ≤ q) :
    ((∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ p : Fin n → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
        (∀ i, p i + (q : ℝ) * ∑ j ∈ D.outNbrs i, p j = 1) →
        ∀ i, ∑ j ∈ D.inNbrs i, p j = ∑ j ∈ D.outNbrs i, p j) ↔
     (∀ (R : ℕ) (D : OrientedDigraph (q * R + 1)), ¬D.hasDirectedCycleLe q →
        D.Outregular R → ∀ i, D.inDeg i = R)) ∧
    ((∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ p : Fin n → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
        (∀ i, p i + (q : ℝ) * ∑ j ∈ D.outNbrs i, p j = 1) →
        ∃ i, ∑ j ∈ D.inNbrs i, p j = ∑ j ∈ D.outNbrs i, p j) ↔
     (∀ (R : ℕ) (D : OrientedDigraph (q * R + 1)), ¬D.hasDirectedCycleLe q →
        D.Outregular R → ∃ i, D.inDeg i = R)) := by
  have hcyc_free : ∀ r : ℕ, ¬(cycIntervalQ q r (by omega)).hasDirectedCycleLe q := fun r => by
    set N := q * r + 1
    let C := cycIntervalQ q r (by omega)
    have hwalk : ∀ (t : ℕ) (u v : Fin N), C.hasWalk t u v →
        ∃ s : ℕ, t ≤ s ∧ s ≤ t * r ∧ v.val = (u.val + s) % N := by
      intro t; induction t with
      | zero =>
          intro u v h; change u = v at h; subst h
          exact ⟨0, le_rfl, by simp, by simp [Nat.mod_eq_of_lt u.isLt]⟩
      | succ t ih =>
          intro u v ⟨w, huw, hwv⟩
          obtain ⟨hd1, hd2⟩ := of_decide_eq_true huw
          obtain ⟨s, hs1, hs2, hvw⟩ := ih w v hwv
          set d := (w.val + N - u.val) % N
          refine ⟨d + s, by omega, by rw [Nat.succ_mul]; omega, ?_⟩
          have hw_eq : w.val = (u.val + d) % N := by
            have hu := u.isLt; have hw := w.isLt
            have h1 : (u.val + d) % N = (u.val + (w.val + N - u.val)) % N := by
              dsimp only [d]; exact Nat.add_mod_mod _ _ _
            rw [h1, show u.val + (w.val + N - u.val) = w.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hw]
          rw [hvw, hw_eq, Nat.mod_add_mod, Nat.add_assoc]
    rintro ⟨t, ht1, htq, u, hu⟩
    obtain ⟨s, hs1, hs2, heq⟩ := hwalk t u u hu
    have hqr : s < N := by dsimp [N]; nlinarith
    have hu_lt := u.isLt
    have hs0 : s % N = 0 := by
      by_cases hc : u.val + s < N
      · rw [Nat.mod_eq_of_lt hc] at heq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
    rw [Nat.mod_eq_of_lt hqr] at hs0; omega
  have hcyc_deg : ∀ r (u : Fin (q * r + 1)),
      (cycIntervalQ q r (by omega)).outDeg u = r ∧ (cycIntervalQ q r (by omega)).inDeg u = r := by
    intro r u; let N := q * r + 1
    constructor
    · exact (Finset.card_bij (t := Finset.Icc 1 r) (fun v _ => (v.val + N - u.val) % N)
              (fun v hv => by
                have ha : decide (1 ≤ (v.val + N - u.val) % N ∧ (v.val + N - u.val) % N ≤ r) = true :=
                  (Finset.mem_filter.mp hv).2
                exact Finset.mem_Icc.mpr (of_decide_eq_true ha))
              (fun v1 _ v2 _ h => by
                have h1 := v1.isLt; have h2 := v2.isLt; have hu := u.isLt
                have hmod1 : v1.val = (u.val + (v1.val + N - u.val) % N) % N := by
                  rw [Nat.add_mod_mod, show u.val + (v1.val + N - u.val) = v1.val + N by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt h1]
                have hmod2 : v2.val = (u.val + (v2.val + N - u.val) % N) % N := by
                  rw [Nat.add_mod_mod, show u.val + (v2.val + N - u.val) = v2.val + N by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt h2]
                exact Fin.ext (by rw [hmod1, hmod2, h]))
              (fun d hd => by
                obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
                have hdN : d < N := by dsimp [N]; nlinarith
                let v : Fin N := ⟨(u.val + d) % N, Nat.mod_lt _ (by omega)⟩
                have hdv : (v.val + N - u.val) % N = d := by
                  have hu := u.isLt
                  by_cases hc : u.val + d < N
                  · have hv' : v.val = u.val + d := Nat.mod_eq_of_lt hc
                    rw [hv', show u.val + d + N - u.val = d + N by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hdN]
                  · have hv' : v.val = u.val + d - N := by
                      dsimp [v]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                    rw [hv', show u.val + d - N + N - u.val = d by omega, Nat.mod_eq_of_lt hdN]
                exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v,
                  by show decide (1 ≤ (v.val + N - u.val) % N ∧ (v.val + N - u.val) % N ≤ r) = true
                     rw [hdv]; exact decide_eq_true ⟨hd1, hd2⟩⟩, hdv⟩)).trans
        (by simp [Nat.card_Icc])
    · exact (Finset.card_bij (t := Finset.Icc 1 r) (fun v _ => (u.val + N - v.val) % N)
              (fun v hv => by
                have ha : decide (1 ≤ (u.val + N - v.val) % N ∧ (u.val + N - v.val) % N ≤ r) = true :=
                  (Finset.mem_filter.mp hv).2
                exact Finset.mem_Icc.mpr (of_decide_eq_true ha))
              (fun v1 _ v2 _ h => by
                have h1 := v1.isLt; have h2 := v2.isLt; have hu := u.isLt
                have hmod1 : v1.val = (u.val + N - (u.val + N - v1.val) % N) % N := by
                  by_cases hc : v1.val ≤ u.val
                  · rw [show u.val + N - v1.val = (u.val - v1.val) + N by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u.val - v1.val < N),
                      show u.val + N - (u.val - v1.val) = v1.val + N by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt h1]
                  · rw [Nat.mod_eq_of_lt (by omega : u.val + N - v1.val < N),
                      show u.val + N - (u.val + N - v1.val) = v1.val by omega,
                      Nat.mod_eq_of_lt h1]
                have hmod2 : v2.val = (u.val + N - (u.val + N - v2.val) % N) % N := by
                  by_cases hc : v2.val ≤ u.val
                  · rw [show u.val + N - v2.val = (u.val - v2.val) + N by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u.val - v2.val < N),
                      show u.val + N - (u.val - v2.val) = v2.val + N by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt h2]
                  · rw [Nat.mod_eq_of_lt (by omega : u.val + N - v2.val < N),
                      show u.val + N - (u.val + N - v2.val) = v2.val by omega,
                      Nat.mod_eq_of_lt h2]
                exact Fin.ext (by rw [hmod1, hmod2, h]))
              (fun d hd => by
                obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
                have hdN : d < N := by dsimp [N]; nlinarith
                let v : Fin N := ⟨(u.val + N - d) % N, Nat.mod_lt _ (by omega)⟩
                have hdv : (u.val + N - v.val) % N = d := by
                  have hu := u.isLt
                  by_cases hc : d ≤ u.val
                  · have hv' : v.val = u.val - d := by
                      dsimp [v]; rw [show u.val + N - d = (u.val - d) + N by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                    rw [hv', show u.val + N - (u.val - d) = d + N by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hdN]
                  · have hv' : v.val = u.val + N - d := Nat.mod_eq_of_lt (by omega)
                    rw [hv', show u.val + N - (u.val + N - d) = d by omega, Nat.mod_eq_of_lt hdN]
                exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v,
                  by show decide (1 ≤ (u.val + N - v.val) % N ∧ (u.val + N - v.val) % N ≤ r) = true
                     rw [hdv]; exact decide_eq_true ⟨hd1, hd2⟩⟩, hdv⟩)).trans
        (by simp [Nat.card_Icc])
  -- Key tight-blowup builder turning `(D, p)` into an `R`-out-regular `QFree(q)` digraph of order `q R + 1`.
  have hblow : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      ∀ p : Fin n → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
      (∀ i, p i + (q : ℝ) * ∑ j ∈ D.outNbrs i, p j = 1) →
      ∃ (R : ℕ) (M : ℕ) (_hM : M = q * R + 1) (Dhat : OrientedDigraph M)
        (r : Fin n → ℕ) (proj : Fin M → Fin n),
        ¬Dhat.hasDirectedCycleLe q ∧ Dhat.Outregular R ∧
        (∀ i : Fin n, ∃ u : Fin M, proj u = i) ∧
        (∀ u : Fin M, ((Dhat.inDeg u : ℝ) - (R : ℝ)) =
          (M : ℝ) * ((∑ j ∈ D.inNbrs (proj u), p j) - (∑ j ∈ D.outNbrs (proj u), p j))) := by
    intro n hn D hfree p hp_pos hp_sum hBp
    let AZ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if D.adj i j = true then 1 else 0
    let BZ : Matrix (Fin n) (Fin n) ℤ := 1 + (q : ℤ) • AZ
    have hdet_mod : BZ.det % (q : ℤ) = 1 := det_one_add_m_smul_int_mod_m (by omega) AZ
    have : NeZero q := ⟨by omega⟩
    let fZ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
    have hBZ_mod : fZ.mapMatrix BZ = 1 := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, BZ, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
      have hqz : fZ (q : ℤ) = 0 := by show ((q : ℤ) : ZMod q) = 0; simp
      rw [hqz, zero_mul, add_zero]; split_ifs <;> simp
    have hadj_mod : fZ.mapMatrix BZ.adjugate = 1 := by
      rw [fZ.map_adjugate BZ, hBZ_mod, Matrix.adjugate_one]
    let a0 : Fin n → ℤ := BZ.adjugate.mulVec (fun _ => 1)
    have ha0_mod : ∀ i : Fin n, a0 i % (q : ℤ) = 1 := fun i => by
      have hcast : ((a0 i : ℤ) : ZMod q) = 1 := by
        simp only [a0, Matrix.mulVec, dotProduct, mul_one, Int.cast_sum]
        have : ∑ j : Fin n, (BZ.adjugate i j : ZMod q) =
            ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) (ZMod q)) i j :=
          Finset.sum_congr rfl fun j _ => by simpa [fZ] using congrFun (congrFun hadj_mod i) j
        rw [this]; simp [Matrix.one_apply]
      have hdvd : (q : ℤ) ∣ a0 i - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hcast, sub_self]
      obtain ⟨k, hk⟩ := hdvd
      rw [show a0 i = 1 + (q : ℤ) * k by linarith, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by norm_num) (by omega)]
    have hcramer : ∀ i : Fin n, (BZ.det : ℝ) * p i = (a0 i : ℝ) := fun i => by
      let BR : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix BZ
      have hBR_p : BR.mulVec p = fun _ => 1 := funext fun u => by
        simp only [BR, BZ, AZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
          Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∑ j : Fin n, (if u = j then (1 : ℝ) else 0) * p j = p u := by simp
        have h2 : ∑ j : Fin n, ((q : ℝ) * (if D.adj u j = true then 1 else 0)) * p j =
            (q : ℝ) * ∑ j ∈ D.outNbrs u, p j := by
          rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have : ∑ j : Fin n, (((if u = j then (1 : ℤ) else 0) +
            (q : ℤ) * if D.adj u j = true then 1 else 0 : ℤ) : ℝ) * p j =
            p u + (q : ℝ) * ∑ j ∈ D.outNbrs u, p j := by
          have := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) fun j _ =>
            show (((if u = j then (1 : ℤ) else 0) + (q : ℤ) * if D.adj u j = true then 1 else 0 : ℤ) : ℝ) * p j =
              (if u = j then (1 : ℝ) else 0) * p j +
              ((q : ℝ) * (if D.adj u j = true then 1 else 0)) * p j by
              push_cast; split_ifs <;> ring
          rw [this, Finset.sum_add_distrib, h1, h2]
        have hcast_eq : ∑ j : Fin n,
            (Int.castRingHom ℝ) ((if u = j then (1 : ℤ) else 0) +
              (q : ℤ) * Matrix.of (fun i j => if D.adj i j = true then (1 : ℤ) else 0) u j) * p j =
            ∑ j : Fin n, (((if u = j then (1 : ℤ) else 0) +
              (q : ℤ) * if D.adj u j = true then 1 else 0 : ℤ) : ℝ) * p j := by
          simp only [Matrix.of_apply, eq_intCast]
        rw [hcast_eq, this]; exact hBp u
      have hmul := congrArg (fun v => BR.adjugate.mulVec v i) hBR_p
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      have hdet_eq : BR.det = (BZ.det : ℝ) := by
        simpa [BR] using ((Int.castRingHom ℝ).map_det BZ).symm
      have hadj_eq : BR.adjugate.mulVec (fun _ => 1) i = (a0 i : ℝ) := by
        have hm := (Int.castRingHom ℝ).map_adjugate BZ
        simp only [BR, a0, Matrix.mulVec, dotProduct, mul_one, Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by simpa using (congrFun (congrFun hm i) j).symm
      simpa [hdet_eq, hadj_eq, Pi.smul_apply, smul_eq_mul] using hmul
    have hdet_ne : BZ.det ≠ 0 := fun h0 => by rw [h0, Int.zero_emod] at hdet_mod; norm_num at hdet_mod
    have hpos_int : ∃ (Mint : ℤ) (aint : Fin n → ℤ), 0 < Mint ∧ Mint % (q : ℤ) = 1 ∧
        (∀ i, 0 < aint i) ∧ (∀ i, aint i % (q : ℤ) = 1) ∧
        (∀ i, (Mint : ℝ) * p i = (aint i : ℝ)) := by
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · refine ⟨((q : ℤ) - 1) * (-BZ.det), fun i => ((q : ℤ) - 1) * (-a0 i),
          by nlinarith, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
        · have h1 : ((q : ℤ) - 1) * (-BZ.det) = 1 + (q : ℤ) * (-BZ.det + BZ.det / (q : ℤ)) := by
            have := Int.emod_add_mul_ediv BZ.det (q : ℤ); rw [hdet_mod] at this; linarith
          rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by norm_num) (by omega)]
        · have hai : (a0 i : ℝ) < 0 := by rw [← hcramer i]; exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) (hp_pos i)
          have haiZ : a0 i < 0 := by exact_mod_cast hai
          nlinarith
        · have h1 : ((q : ℤ) - 1) * (-a0 i) = 1 + (q : ℤ) * (-a0 i + a0 i / (q : ℤ)) := by
            have := Int.emod_add_mul_ediv (a0 i) (q : ℤ); rw [ha0_mod i] at this; linarith
          dsimp only
          rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by norm_num) (by omega)]
        · dsimp only
          calc ((((q : ℤ) - 1) * (-BZ.det) : ℤ) : ℝ) * p i
              = (((q : ℤ) - 1 : ℤ) : ℝ) * -((BZ.det : ℝ) * p i) := by push_cast; ring
            _ = (((q : ℤ) - 1 : ℤ) : ℝ) * -(a0 i : ℝ) := by rw [hcramer i]
            _ = ((((q : ℤ) - 1) * (-a0 i) : ℤ) : ℝ) := by push_cast; ring
      · exact ⟨BZ.det, a0, hpos, hdet_mod, fun i => by
          have : (0 : ℝ) < (a0 i : ℝ) := by rw [← hcramer i]; exact mul_pos (by exact_mod_cast hpos) (hp_pos i)
          exact_mod_cast this, ha0_mod, hcramer⟩
    obtain ⟨Mint, aint, hMpos, hMmod, hapos, hamod, hMp⟩ := hpos_int
    let R : ℕ := (Mint / (q : ℤ)).toNat
    let r : Fin n → ℕ := fun i => (aint i / (q : ℤ)).toNat
    have hM_eq : (Mint : ℝ) = ((q * R + 1 : ℕ) : ℝ) := by
      have hd := Int.emod_add_mul_ediv Mint (q : ℤ); rw [hMmod] at hd
      have hnn : 0 ≤ Mint / (q : ℤ) := Int.ediv_nonneg (le_of_lt hMpos) (by omega)
      have hz : Mint = (q * R + 1 : ℕ) := by
        dsimp [R]; rw [Int.toNat_of_nonneg hnn]; linarith
      exact_mod_cast hz
    have ha_eq : ∀ i, (aint i : ℝ) = ((q * r i + 1 : ℕ) : ℝ) := fun i => by
      have hd := Int.emod_add_mul_ediv (aint i) (q : ℤ); rw [hamod i] at hd
      have hnn : 0 ≤ aint i / (q : ℤ) := Int.ediv_nonneg (le_of_lt (hapos i)) (by omega)
      have hz : aint i = (q * r i + 1 : ℕ) := by
        dsimp [r]; rw [Int.toNat_of_nonneg hnn]; linarith
      exact_mod_cast hz
    let M : ℕ := q * R + 1
    let B : (i : Fin n) → OrientedDigraph (q * r i + 1) := fun i => cycIntervalQ q (r i) (by omega)
    have hcard_eq : Fintype.card (Σ i : Fin n, Fin (q * r i + 1)) = M := by
      have hreal : ((Fintype.card (Σ i : Fin n, Fin (q * r i + 1)) : ℕ) : ℝ) = (M : ℝ) := by
        rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Nat.cast_sum]
        calc ∑ i : Fin n, ((q * r i + 1 : ℕ) : ℝ) = ∑ i : Fin n, (Mint : ℝ) * p i :=
              Finset.sum_congr rfl fun i _ => by rw [← ha_eq i, hMp i]
          _ = (Mint : ℝ) * ∑ i : Fin n, p i := (Finset.mul_sum _ _ _).symm
          _ = (M : ℝ) := by rw [hp_sum, mul_one, hM_eq]
      exact_mod_cast hreal
    let ec : Fin M ≃ Fin (Fintype.card (Σ i : Fin n, Fin (q * r i + 1))) := finCongr hcard_eq.symm
    let e := Fintype.equivFin (Σ i : Fin n, Fin (q * r i + 1))
    let Draw := lexSub D B
    let Dhat : OrientedDigraph M :=
      { adj := fun u v => Draw.adj (ec u) (ec v)
        irrefl := fun u => Draw.irrefl _
        antisymm := fun u v h => Draw.antisymm _ _ h }
    let proj : Fin M → Fin n := fun u => (e.symm (ec u)).1
    have hDhat_free : ¬Dhat.hasDirectedCycleLe q := by
      have hraw := lexSub_not_hasDirectedCycleLe D B hfree (fun i => hcyc_free (r i))
      have hwalk : ∀ (t : ℕ) (u v : Fin M), Dhat.hasWalk t u v → Draw.hasWalk t (ec u) (ec v) := by
        intro t; induction t with
        | zero => intro u v h; change u = v at h; subst h; rfl
        | succ t ih => intro u v ⟨w, h1, h2⟩; exact ⟨ec w, h1, ih w v h2⟩
      rintro ⟨t, ht1, htq, u, hu⟩; exact hraw ⟨t, ht1, htq, ec u, hwalk t u u hu⟩
    have hDhat_out : ∀ u : Fin M, Dhat.outDeg u = R := fun u => by
      set i := proj u; set a := (e.symm (ec u)).2
      have hdeg_raw : (Dhat.outDeg u : ℝ) = (r i : ℝ) + ∑ j ∈ D.outNbrs i, ((q * r j + 1 : ℕ) : ℝ) := by
        have hnat : Dhat.outDeg u = r i + ∑ j ∈ D.outNbrs i, (q * r j + 1) := by
          have hbij : Dhat.outDeg u =
              ((Finset.univ.filter fun s : Σ j : Fin n, Fin (q * r j + 1) =>
                Draw.adj (ec u) (e s) = true)).card :=
            Finset.card_bij (fun v _ => e.symm (ec v))
              (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [Dhat] using (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ _ _ h => ec.injective (e.symm.injective h))
              (fun s hs => ⟨ec.symm (e s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [Dhat] using (Finset.mem_filter.mp hs).2⟩, by simp⟩)
          rw [hbij, Finset.card_filter, Fintype.sum_sigma]
          have hsplit : ∀ j : Fin n,
              ∑ v : Fin (q * r j + 1), (if Draw.adj (ec u) (e ⟨j, v⟩) = true then 1 else 0) =
              if j = i then r i else if j ∈ D.outNbrs i then q * r j + 1 else 0 := fun j => by
            by_cases hji : j = i
            · subst j; simp only [↓reduceIte]
              have : ∀ v : Fin (q * r i + 1), Draw.adj (ec u) (e ⟨i, v⟩) = (B i).adj a v := fun v =>
                lexSub_adj_same D B _ _ i a v (Sigma.eta _).symm (Equiv.symm_apply_apply _ _)
              simp_rw [this]; rw [← Finset.card_filter]; exact (hcyc_deg (r i) a).1
            · simp only [hji, ↓reduceIte]
              have : ∀ v : Fin (q * r j + 1), Draw.adj (ec u) (e ⟨j, v⟩) = D.adj i j := fun v =>
                lexSub_adj_ne D B _ _ i j a v (Sigma.eta _).symm (Equiv.symm_apply_apply _ _) (Ne.symm hji)
              simp_rw [this]
              by_cases hD : D.adj i j = true
              · have hm : j ∈ D.outNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hD⟩
                simp [hD, hm]
              · simp [hD, show j ∉ D.outNbrs i from fun hm => hD (Finset.mem_filter.mp hm).2]
          simp_rw [hsplit]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]; congr 1
          calc ∑ j ∈ Finset.univ.erase i, (if j = i then r i else if j ∈ D.outNbrs i then q * r j + 1 else 0)
              = ∑ j ∈ Finset.univ.erase i, if j ∈ D.outNbrs i then q * r j + 1 else 0 :=
                Finset.sum_congr rfl fun j hj => by
                  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                  simp [hne]
            _ = ∑ j ∈ (Finset.univ.erase i).filter (· ∈ D.outNbrs i), (q * r j + 1) := by rw [← Finset.sum_filter]
            _ = ∑ j ∈ D.outNbrs i, (q * r j + 1) := by
                congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                  and_true, and_iff_right_iff_imp]
                intro hj heq; subst heq; have := (Finset.mem_filter.mp hj).2; rw [D.irrefl] at this; cases this
        exact_mod_cast hnat
      have hcalc : (q : ℝ) * (Dhat.outDeg u : ℝ) = (q : ℝ) * (R : ℝ) := by
        rw [hdeg_raw]
        have h1 : (q : ℝ) * (r i : ℝ) = (M : ℝ) * p i - 1 := by
          have := ha_eq i; rw [← hMp i, hM_eq] at this; push_cast [M] at this ⊢; linarith
        have h2 : ∑ j ∈ D.outNbrs i, ((q * r j + 1 : ℕ) : ℝ) = (M : ℝ) * ∑ j ∈ D.outNbrs i, p j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← ha_eq j, ← hMp j, hM_eq]
        have h3 := hBp i
        have hM3 := congrArg ((M : ℝ) * ·) h3
        rw [h2]; push_cast [M] at h1 hM3 ⊢; linarith
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      exact_mod_cast (mul_left_cancel₀ hq_ne hcalc)
    have hDhat_in : ∀ u : Fin M, ((Dhat.inDeg u : ℝ) - (R : ℝ)) =
        (M : ℝ) * ((∑ j ∈ D.inNbrs (proj u), p j) - (∑ j ∈ D.outNbrs (proj u), p j)) := fun u => by
      set i := proj u; set a := (e.symm (ec u)).2
      have hnat : Dhat.inDeg u = r i + ∑ j ∈ D.inNbrs i, (q * r j + 1) := by
        have hbij : Dhat.inDeg u =
            ((Finset.univ.filter fun s : Σ j : Fin n, Fin (q * r j + 1) =>
              Draw.adj (e s) (ec u) = true)).card :=
          Finset.card_bij (fun v _ => e.symm (ec v))
            (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Dhat] using (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ _ _ h => ec.injective (e.symm.injective h))
            (fun s hs => ⟨ec.symm (e s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [Dhat] using (Finset.mem_filter.mp hs).2⟩, by simp⟩)
        rw [hbij, Finset.card_filter, Fintype.sum_sigma]
        have hsplit : ∀ j : Fin n,
            ∑ v : Fin (q * r j + 1), (if Draw.adj (e ⟨j, v⟩) (ec u) = true then 1 else 0) =
            if j = i then r i else if j ∈ D.inNbrs i then q * r j + 1 else 0 := fun j => by
          by_cases hji : j = i
          · subst j; simp only [↓reduceIte]
            have : ∀ v : Fin (q * r i + 1), Draw.adj (e ⟨i, v⟩) (ec u) = (B i).adj v a := fun v =>
              lexSub_adj_same D B _ _ i v a (Equiv.symm_apply_apply _ _) (Sigma.eta _).symm
            simp_rw [this]; rw [← Finset.card_filter]; exact (hcyc_deg (r i) a).2
          · simp only [hji, ↓reduceIte]
            have : ∀ v : Fin (q * r j + 1), Draw.adj (e ⟨j, v⟩) (ec u) = D.adj j i := fun v =>
              lexSub_adj_ne D B _ _ j i v a (Equiv.symm_apply_apply _ _) (Sigma.eta _).symm hji
            simp_rw [this]
            by_cases hD : D.adj j i = true
            · have hm : j ∈ D.inNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hD⟩
              simp [hD, hm]
            · simp [hD, show j ∉ D.inNbrs i from fun hm => hD (Finset.mem_filter.mp hm).2]
        simp_rw [hsplit]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]; congr 1
        calc ∑ j ∈ Finset.univ.erase i, (if j = i then r i else if j ∈ D.inNbrs i then q * r j + 1 else 0)
            = ∑ j ∈ Finset.univ.erase i, if j ∈ D.inNbrs i then q * r j + 1 else 0 :=
              Finset.sum_congr rfl fun j hj => by
                have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                simp [hne]
          _ = ∑ j ∈ (Finset.univ.erase i).filter (· ∈ D.inNbrs i), (q * r j + 1) := by rw [← Finset.sum_filter]
          _ = ∑ j ∈ D.inNbrs i, (q * r j + 1) := by
              congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, and_iff_right_iff_imp]
              intro hj heq; subst heq; have := (Finset.mem_filter.mp hj).2; rw [D.irrefl] at this; cases this
      have hreal : (Dhat.inDeg u : ℝ) = (r i : ℝ) + ∑ j ∈ D.inNbrs i, ((q * r j + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have h1 : (q : ℝ) * (r i : ℝ) = (M : ℝ) * p i - 1 := by
        have := ha_eq i; rw [← hMp i, hM_eq] at this; push_cast [M] at this ⊢; linarith
      have h2 : ∑ j ∈ D.inNbrs i, ((q * r j + 1 : ℕ) : ℝ) = (M : ℝ) * ∑ j ∈ D.inNbrs i, p j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [← ha_eq j, ← hMp j, hM_eq]
      have h3 := hBp i
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hmul : (q : ℝ) * ((Dhat.inDeg u : ℝ) - (R : ℝ)) =
          (q : ℝ) * ((M : ℝ) * ((∑ j ∈ D.inNbrs i, p j) - (∑ j ∈ D.outNbrs i, p j))) := by
        rw [hreal, h2]
        have hM3 := congrArg ((M : ℝ) * ·) h3
        push_cast [M] at h1 hM3 ⊢; linarith
      exact mul_left_cancel₀ (ne_of_gt hq_pos) hmul
    refine ⟨R, M, rfl, Dhat, r, proj, hDhat_free, hDhat_out,
      fun i => ⟨ec.symm (e ⟨i, ⟨0, by omega⟩⟩), by simp [proj]⟩, hDhat_in⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hl03 R D hfree hreg i
    let M : ℕ := q * R + 1
    have hM_pos : 0 < M := by omega
    have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    let p : Fin M → ℝ := fun _ => 1 / (M : ℝ)
    have h := hl03 M hM_pos D hfree p (fun _ => by positivity) (by simp [p, ne_of_gt hM_r])
      (fun u => by
        have hdeg : (D.outNbrs u).card = R := hreg u
        simp only [p, Finset.sum_const, nsmul_eq_mul, hdeg]
        have hM_cast : (M : ℝ) = (q : ℝ) * (R : ℝ) + 1 := by exact_mod_cast (rfl : M = q * R + 1)
        field_simp [ne_of_gt hM_r]; linarith) i
    have hdeg_i : (D.outNbrs i).card = R := hreg i
    simp only [p, Finset.sum_const, nsmul_eq_mul, hdeg_i] at h
    have hreal : (D.inDeg i : ℝ) = (R : ℝ) := by
      unfold OrientedDigraph.inDeg
      exact mul_right_cancel₀ (one_div_ne_zero (ne_of_gt hM_r)) h
    exact_mod_cast hreal
  · intro hreg n hn D hfree p hp_pos hp_sum hBp i
    obtain ⟨R, M, rfl, Dhat, _, proj, hfree', hreg', hsurj, hin'⟩ := hblow n hn D hfree p hp_pos hp_sum hBp
    obtain ⟨u, hu⟩ := hsurj i
    have h := hin' u; rw [hu, hreg R Dhat hfree' hreg' u, sub_self] at h
    have hM_pos : (0 : ℝ) < ((q * R + 1 : ℕ) : ℝ) := by positivity
    linarith [mul_eq_zero.mp h.symm |>.resolve_left (ne_of_gt hM_pos)]
  · intro hl03w R D hfree hreg
    let M : ℕ := q * R + 1
    have hM_pos : 0 < M := by omega
    have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    let p : Fin M → ℝ := fun _ => 1 / (M : ℝ)
    obtain ⟨i, hi⟩ := hl03w M hM_pos D hfree p (fun _ => by positivity) (by simp [p, ne_of_gt hM_r])
      (fun u => by
        have hdeg : (D.outNbrs u).card = R := hreg u
        simp only [p, Finset.sum_const, nsmul_eq_mul, hdeg]
        have hM_cast : (M : ℝ) = (q : ℝ) * (R : ℝ) + 1 := by exact_mod_cast (rfl : M = q * R + 1)
        field_simp [ne_of_gt hM_r]; linarith)
    have hdeg_i : (D.outNbrs i).card = R := hreg i
    simp only [p, Finset.sum_const, nsmul_eq_mul, hdeg_i] at hi
    refine ⟨i, ?_⟩
    have hreal : (D.inDeg i : ℝ) = (R : ℝ) := by
      unfold OrientedDigraph.inDeg
      exact mul_right_cancel₀ (one_div_ne_zero (ne_of_gt hM_r)) hi
    exact_mod_cast hreal
  · intro hregw n hn D hfree p hp_pos hp_sum hBp
    obtain ⟨R, M, rfl, Dhat, _, proj, hfree', hreg', _, hin'⟩ := hblow n hn D hfree p hp_pos hp_sum hBp
    obtain ⟨u, hu⟩ := hregw R Dhat hfree' hreg'
    have h := hin' u; rw [hu, sub_self] at h
    have hM_pos : (0 : ℝ) < ((q * R + 1 : ℕ) : ℝ) := by positivity
    exact ⟨proj u, by linarith [mul_eq_zero.mp h.symm |>.resolve_left (ne_of_gt hM_pos)]⟩

/-- **`det_one_add_q_adj_mod_q_pow_succ` (Neon #3 Theorem 3A.2(2)):**
    For every `QFree(q)` digraph `D`, `det(I + q A) ≡ 1 (mod q^{q+1})`. -/
theorem det_one_add_q_adj_mod_q_pow_succ {n q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) :
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if D.adj a b = true then 1 else 0
    ((1 : Matrix (Fin n) (Fin n) ℤ) + (q : ℤ) • A).det ≡ 1 [ZMOD ((q : ℤ) ^ (q + 1))] := by
  intro A
  rw [Matrix.det_apply]
  have hterm_one : Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) •
      ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℤ) + (q : ℤ) • A) i i = 1 := by
    simp [A, D.irrefl]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
  simp only [Equiv.Perm.one_apply, hterm_one]
  refine (Int.modEq_iff_dvd).mpr ?_
  rw [sub_add_cancel_left]
  refine dvd_neg.mpr (Finset.dvd_sum fun σ hσ => ?_)
  have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
  let S : Finset (Fin n) := Finset.univ.filter fun i => σ i ≠ i
  have hS_ne : S.Nonempty := by
    by_contra hemp; apply hσ_ne; apply Equiv.ext; intro i
    by_contra hne; exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  have hprod : ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℤ) + (q : ℤ) • A) (σ i) i =
      (q : ℤ) ^ S.card * ∏ i ∈ S, A (σ i) i := by
    have hsplit : ∀ i : Fin n,
        ((1 : Matrix (Fin n) (Fin n) ℤ) + (q : ℤ) • A) (σ i) i =
        if i ∈ S then (q : ℤ) * A (σ i) i else 1 := fun i => by
      by_cases hi : σ i = i
      · rw [ite_eq_right (by simp [S, hi])]; simp [hi, A, D.irrefl]
      · rw [ite_eq_left (by simp [S, hi])]
        simp only [Matrix.add_apply, Matrix.one_apply_ne hi, Matrix.smul_apply, smul_eq_mul, zero_add]
    simp_rw [hsplit, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_mul_distrib, Finset.prod_const]
    have hf : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
    rw [hf]
  rw [hprod]
  by_cases hA0 : ∃ i ∈ S, A (σ i) i = 0
  · obtain ⟨i0, hi0, hzero⟩ := hA0
    rw [Finset.prod_eq_zero (f := fun i => A (σ i) i) hi0 hzero, mul_zero, smul_zero]; exact dvd_zero _
  · push Not at hA0
    have hA_adj : ∀ i ∈ S, D.adj (σ i) i = true := fun i hi => by
      have := hA0 i hi; dsimp [A, Matrix.of_apply] at this
      by_contra hf; rw [ite_eq_right hf] at this; exact this rfl
    obtain ⟨i0, hi0⟩ := hS_ne
    have hmem_iter : ∀ k : ℕ, (σ^[k] i0) ∈ S := fun k => by
      induction k with
      | zero => exact hi0
      | succ k ih =>
          rw [Function.iterate_succ_apply']
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => ?_⟩
          exact (Finset.mem_filter.mp ih).2 (σ.injective heq)
    have hex_ret : ∃ t : ℕ, 1 ≤ t ∧ σ^[t] i0 = i0 := by
      have hnot_inj : ¬Function.Injective (fun k : Fin (S.card + 1) => (⟨σ^[k.val] i0, hmem_iter k.val⟩ : ↥S)) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp [Fintype.card_coe] at this
      unfold Function.Injective at hnot_inj; push Not at hnot_inj
      obtain ⟨a, b, hab, hne⟩ := hnot_inj
      have heq : σ^[a.val] i0 = σ^[b.val] i0 := congrArg Subtype.val hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨b.val - a.val, by omega, ?_⟩
        have hcomp : σ^[a.val] (σ^[b.val - a.val] i0) = σ^[a.val] i0 := by
          rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega, heq]
        exact (σ.injective.iterate a.val) hcomp
      · refine ⟨a.val - b.val, by omega, ?_⟩
        have hcomp : σ^[b.val] (σ^[a.val - b.val] i0) = σ^[b.val] i0 := by
          rw [← Function.iterate_add_apply, show b.val + (a.val - b.val) = a.val by omega, heq.symm]
        exact (σ.injective.iterate b.val) hcomp
    let t := Nat.find hex_ret
    have ⟨ht1, hret⟩ := Nat.find_spec hex_ret
    have hcard_ge : t ≤ S.card := by
      have hinj : Set.InjOn (fun k : ℕ => σ^[k] i0) (Finset.range t : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        dsimp only at hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hret' : σ^[b - a] i0 = i0 := (σ.injective.iterate a) (by
            rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, hab])
          exact Nat.find_min hex_ret (by omega : b - a < t) ⟨by omega, hret'⟩
        · have hret' : σ^[a - b] i0 = i0 := (σ.injective.iterate b) (by
            rw [← Function.iterate_add_apply, show b + (a - b) = a by omega, hab.symm])
          exact Nat.find_min hex_ret (by omega : a - b < t) ⟨by omega, hret'⟩
      have hsub : (Finset.range t).image (fun k => σ^[k] i0) ⊆ S := by
        intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hmem_iter k
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this; exact this
    have hwalk : ∀ (d : ℕ) (x : Fin n), x ∈ S → D.hasWalk d (σ^[d] x) x := by
      intro d; induction d with
      | zero => intro x _; rfl
      | succ d ih =>
          intro x hx
          rw [Function.iterate_succ_apply']
          have hmem : σ^[d] x ∈ S := by
            clear ih; induction d with
            | zero => exact hx
            | succ d ihd =>
                rw [Function.iterate_succ_apply']
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq =>
                  (Finset.mem_filter.mp ihd).2 (σ.injective heq)⟩
          exact ⟨σ^[d] x, hA_adj _ hmem, ih x hx⟩
    have ht_gt : q < t := by
      by_contra hle
      have hw := hwalk t i0 hi0; rw [hret] at hw
      exact hfree ⟨t, ht1, by omega, i0, hw⟩
    have hdvd : (q : ℤ) ^ (q + 1) ∣ (q : ℤ) ^ S.card := pow_dvd_pow (q : ℤ) (by omega)
    rw [Units.smul_def, zsmul_eq_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd _) _

/-- **`adj_B_sub_J_mod_q_sq` (Neon #3 Theorem 3A.2(1)):**
    Exact mod-`q²` adjugate congruence for ALL digraphs (`q ≥ 2`, `n ≥ 2`), valid even when `q ∣ (n - 1)`. -/
theorem adj_B_sub_J_mod_q_sq {n q : ℕ} (_hq : 2 ≤ q) (hn : 2 ≤ n)
    (D : OrientedDigraph n) (i k : Fin n) :
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if D.adj a b = true then 1 else 0
    let J : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun _ _ => 1
    let K : Matrix (Fin n) (Fin n) ℤ := 1 - J + (q : ℤ) • A
    let C0 : Matrix (Fin n) (Fin n) ℤ := J - ((n : ℤ) - 1) • 1
    let C1 : Matrix (Fin n) (Fin n) ℤ :=
      (arcCount D : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) -
      Matrix.of (fun a _ => (D.outDeg a : ℤ)) -
      Matrix.of (fun _ b => (D.inDeg b : ℤ)) +
      ((n : ℤ) - 1) • A
    K.adjugate i k ≡ (C0 + (q : ℤ) • C1) i k [ZMOD ((q : ℤ) ^ 2)] := by
  intro A J K C0 C1
  have hJJ : J * J = (n : ℤ) • J := by ext a b; simp [J, Matrix.mul_apply]
  have hC0_mul : C0 * (1 - J) = (1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [C0]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, hJJ]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J,
      Matrix.of_apply]; ring
  have hC0_adj : ((1 : Matrix (Fin n) (Fin n) ℤ) - J).adjugate = C0 := by
    let U : Matrix (Fin n) (Fin 1) ℤ := Matrix.of fun _ _ => (-1 : ℤ)
    let V : Matrix (Fin 1) (Fin n) ℤ := Matrix.of fun _ _ => (1 : ℤ)
    have hdet : ((1 : Matrix (Fin n) (Fin n) ℤ) - J).det = 1 - (n : ℤ) := by
      have hUV : (1 : Matrix (Fin n) (Fin n) ℤ) - J = 1 + U * V := by
        ext a b; simp [U, V, J, Matrix.mul_apply, sub_eq_add_neg]
      rw [hUV, Matrix.det_one_add_mul_comm]
      simp [Matrix.det_unique, U, V, Matrix.mul_apply, sub_eq_add_neg]
    have h1 : (1 - J) * (1 - J).adjugate = (1 - (n : ℤ)) • 1 := by
      rw [Matrix.mul_adjugate, hdet]
    have h2 : (1 - (n : ℤ)) • (1 - J).adjugate = (1 - (n : ℤ)) • C0 := by
      calc (1 - (n : ℤ)) • (1 - J).adjugate
          = ((1 - (n : ℤ)) • 1) * (1 - J).adjugate := by rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (C0 * (1 - J)) * (1 - J).adjugate := by rw [← hC0_mul]
        _ = C0 * ((1 - J) * (1 - J).adjugate) := Matrix.mul_assoc _ _ _
        _ = (1 - (n : ℤ)) • C0 := by rw [h1, Matrix.mul_smul, Matrix.mul_one]
    ext a b
    have hab := congrFun (congrFun h2 a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at hab
    exact Int.eq_of_mul_eq_mul_left (by omega : (1 : ℤ) - (n : ℤ) ≠ 0) hab
  -- Work in `Polynomial ℤ` and extract `coeff 0, coeff 1` via `DualNumber ℤ`.
  let ι : ℤ →+* Polynomial ℤ := Polynomial.C
  let KP : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
    ι.mapMatrix (1 - J) + (Polynomial.X : Polynomial ℤ) • ι.mapMatrix A
  let QP : Matrix (Fin n) (Fin n) (Polynomial ℤ) := KP.adjugate
  let ιD : ℤ →+* DualNumber ℤ := TrivSqZeroExt.inlHom ℤ ℤ
  let ev : Polynomial ℤ →+* DualNumber ℤ :=
    Polynomial.eval₂RingHom ιD DualNumber.eps
  have hev_eq : ∀ f : Polynomial ℤ, ev f = (f.coeff 0, f.coeff 1) := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
        rw [map_add, hp, hq]
        exact TrivSqZeroExt.ext
          (by change p.coeff 0 + q.coeff 0 = (p + q).coeff 0; exact (Polynomial.coeff_add _ _ _).symm)
          (by change p.coeff 1 + q.coeff 1 = (p + q).coeff 1; exact (Polynomial.coeff_add _ _ _).symm)
    | monomial d c =>
        cases d with
        | zero =>
            rw [show ev (Polynomial.monomial 0 c) = ιD c by simp [ev]]
            exact TrivSqZeroExt.ext
              (by change c = (Polynomial.monomial 0 c).coeff 0; simp)
              (by change (0 : ℤ) = (Polynomial.monomial 0 c).coeff 1
                  rw [Polynomial.coeff_monomial, ite_eq_right (by decide)])
        | succ d =>
            cases d with
            | zero =>
                rw [show ev (Polynomial.monomial 1 c) = ιD c * DualNumber.eps by
                  simp [ev, Polynomial.eval₂_monomial]]
                exact TrivSqZeroExt.ext (by simp [ιD]) (by simp [ιD])
            | succ d =>
                have hpow : (DualNumber.eps : DualNumber ℤ) ^ (d + 2) = 0 := by
                  rw [pow_succ', pow_succ', ← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
                rw [show ev (Polynomial.monomial (d + 2) c) = ιD c * DualNumber.eps ^ (d + 2) by
                  simp [ev, Polynomial.eval₂_monomial], hpow, mul_zero]
                exact TrivSqZeroExt.ext
                  (by change (0 : ℤ) = (Polynomial.monomial (d + 2) c).coeff 0; simp [Polynomial.coeff_monomial])
                  (by change (0 : ℤ) = (Polynomial.monomial (d + 2) c).coeff 1; simp [Polynomial.coeff_monomial])
  have hdet_coeff : KP.det.coeff 0 = 1 - (n : ℤ) ∧ KP.det.coeff 1 = (arcCount D : ℤ) := by
    let KD : Matrix (Fin n) (Fin n) (DualNumber ℤ) := ev.mapMatrix KP
    let AD : Matrix (Fin n) (Fin n) (DualNumber ℤ) := ιD.mapMatrix A
    let JD : Matrix (Fin n) (Fin n) (DualNumber ℤ) := ιD.mapMatrix J
    have hKD_eq : KD = 1 - JD + (DualNumber.eps : DualNumber ℤ) • AD := by
      funext a b
      simp only [KD, KP, AD, JD, ev, ι, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      rw [map_sub]; split_ifs <;> simp [ιD]
    have hdet_L : ((1 : Matrix (Fin n) (Fin n) (DualNumber ℤ)) -
        (DualNumber.eps : DualNumber ℤ) • AD).det = 1 := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp [AD, A, D.irrefl]
      · intro σ _ hne
        have hne_ex : ∃ a : Fin n, σ a ≠ a := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
        obtain ⟨a1, ha1⟩ := hne_ex
        have ha2 : σ a1 ≠ a1 := ha1
        have hmem2 : σ a1 ∈ Finset.univ.erase a1 := Finset.mem_erase.mpr ⟨ha2, Finset.mem_univ _⟩
        have hfac : ∀ a : Fin n, σ a ≠ a →
            ∃ c : DualNumber ℤ,
              ((1 : Matrix (Fin n) (Fin n) (DualNumber ℤ)) -
                (DualNumber.eps : DualNumber ℤ) • AD) (σ a) a = DualNumber.eps * c :=
          fun a ha => ⟨-AD (σ a) a, by simp [ha]⟩
        obtain ⟨c1, hc1⟩ := hfac a1 ha1
        have hne2 : σ (σ a1) ≠ σ a1 := fun h => ha1 (σ.injective h)
        obtain ⟨c2, hc2⟩ := hfac (σ a1) hne2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a1),
          ← Finset.mul_prod_erase (Finset.univ.erase a1) _ hmem2, hc1, hc2]
        have h0 : DualNumber.eps * c1 * (DualNumber.eps * c2) = 0 := by
          have hcomm : DualNumber.eps * c1 * (DualNumber.eps * c2) =
              (DualNumber.eps * DualNumber.eps) * (c1 * c2) := by ring
          rw [hcomm, DualNumber.eps_mul_eps, zero_mul]
        rw [← mul_assoc, h0, zero_mul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprod_eq : ((1 : Matrix (Fin n) (Fin n) (DualNumber ℤ)) -
        (DualNumber.eps : DualNumber ℤ) • AD) * KD =
        1 - (1 - (DualNumber.eps : DualNumber ℤ) • AD) * JD := by
      rw [hKD_eq]
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_sub, smul_smul,
        DualNumber.eps_mul_eps, zero_smul, sub_zero]
      abel
    have hdet_prod : KD.det = (1 - (1 - (DualNumber.eps : DualNumber ℤ) • AD) * JD).det := by
      rw [← hprod_eq, Matrix.det_mul, hdet_L, one_mul]
    let U : Matrix (Fin n) (Fin 1) (DualNumber ℤ) :=
      Matrix.of fun a _ => -(1 - (DualNumber.eps : DualNumber ℤ) * (D.outDeg a : DualNumber ℤ))
    let V : Matrix (Fin 1) (Fin n) (DualNumber ℤ) := Matrix.of fun _ _ => 1
    have hUV : 1 - (1 - (DualNumber.eps : DualNumber ℤ) • AD) * JD = 1 + U * V := by
      funext a b
      have hrow : ∑ c : Fin n, AD a c = (D.outDeg a : DualNumber ℤ) := by
        rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        change ιD (if D.adj a c = true then 1 else 0) =
          ((if D.adj a c = true then 1 else 0 : ℕ) : DualNumber ℤ)
        split_ifs <;> simp [ιD]
      simp only [U, V, JD, J, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_one, mul_one,
        Finset.sum_const, Finset.card_fin, one_mul, sub_mul, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow]
      ring
    rw [hUV, Matrix.det_one_add_mul_comm U V] at hdet_prod
    have hdet1 : (1 + V * U : Matrix (Fin 1) (Fin 1) (DualNumber ℤ)).det = 1 + (V * U) 0 0 := by
      rw [Matrix.det_unique]; rfl
    rw [hdet1] at hdet_prod
    have hsum_nat : ∑ a : Fin n, D.outDeg a = arcCount D := by
      rw [arcCount_eq_sum_ite]
      exact Finset.sum_congr rfl fun a _ => by
        rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter]
    have hdet_ev : ev KP.det = KD.det := by simpa [KD] using ev.map_det KP
    rw [hev_eq] at hdet_ev
    have hcalc : (1 + (V * U) 0 0 : DualNumber ℤ) =
        ((1 - (n : ℤ) : ℤ), (arcCount D : ℤ)) := by
      have hVU : (V * U) 0 0 = -(n : DualNumber ℤ) +
          DualNumber.eps * (∑ a : Fin n, (D.outDeg a : DualNumber ℤ)) := by
        have hstep : ∀ a : Fin n,
            -(1 - (DualNumber.eps : DualNumber ℤ) * (D.outDeg a : DualNumber ℤ)) =
            (-1 : DualNumber ℤ) + DualNumber.eps * (D.outDeg a : DualNumber ℤ) := fun a => by ring
        simp only [V, U, Matrix.mul_apply, Matrix.of_apply, one_mul, hstep,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_neg, mul_one, ← Finset.mul_sum]
      rw [hVU, ← Nat.cast_sum, hsum_nat]
      exact TrivSqZeroExt.ext
        (by simp [TrivSqZeroExt.fst_mul, DualNumber.fst_eps, sub_eq_add_neg])
        (by simp [TrivSqZeroExt.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps])
    rw [← hdet_ev, hcalc] at hdet_prod
    exact ⟨congrArg TrivSqZeroExt.fst hdet_prod, congrArg TrivSqZeroExt.snd hdet_prod⟩
  let P0 : Matrix (Fin n) (Fin n) ℤ := QP.map (fun f => f.coeff 0)
  let P1 : Matrix (Fin n) (Fin n) ℤ := QP.map (fun f => f.coeff 1)
  have hKPQ : KP * QP = KP.det • (1 : Matrix (Fin n) (Fin n) (Polynomial ℤ)) :=
    Matrix.mul_adjugate KP
  have hcoeff0 : (1 - J) * P0 = (1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext a b
    have h1 := congrArg (fun f : Polynomial ℤ => f.coeff 0) (congrFun (congrFun hKPQ a) b)
    have hlhs : ((KP * QP) a b).coeff 0 = ((1 - J) * P0) a b := by
      simp only [Matrix.mul_apply, KP, P0, ι, RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.finsetSum_coeff,
        add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_X_mul_zero, add_zero]
    rw [hlhs] at h1
    have hrhs : ((KP.det • (1 : Matrix (Fin n) (Fin n) (Polynomial ℤ))) a b).coeff 0 =
        ((1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) a b := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simp [hdet_coeff.1]
      · simp
    exact h1.trans hrhs
  have hP0_eq : P0 = C0 := by
    have h2 : (1 - (n : ℤ)) • P0 = (1 - (n : ℤ)) • C0 := by
      calc (1 - (n : ℤ)) • P0
          = ((1 - (n : ℤ)) • 1) * P0 := by rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (C0 * (1 - J)) * P0 := by rw [← hC0_mul]
        _ = C0 * ((1 - J) * P0) := Matrix.mul_assoc _ _ _
        _ = (1 - (n : ℤ)) • C0 := by rw [hcoeff0, Matrix.mul_smul, Matrix.mul_one]
    ext a b
    have hab := congrFun (congrFun h2 a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at hab
    exact Int.eq_of_mul_eq_mul_left (by omega : (1 : ℤ) - (n : ℤ) ≠ 0) hab
  have hcoeff1 : (1 - J) * P1 + A * C0 = (arcCount D : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [← hP0_eq]; ext a b
    have h1 := congrArg (fun f : Polynomial ℤ => f.coeff 1) (congrFun (congrFun hKPQ a) b)
    have hlhs : ((KP * QP) a b).coeff 1 = ((1 - J) * P1 + A * P0) a b := by
      simp only [Matrix.mul_apply, Matrix.add_apply, KP, P0, P1, ι, RingHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.finsetSum_coeff,
        add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_X_mul, ← Finset.sum_add_distrib]
    rw [hlhs] at h1
    have hrhs : ((KP.det • (1 : Matrix (Fin n) (Fin n) (Polynomial ℤ))) a b).coeff 1 =
        ((arcCount D : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) a b := by
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simp [hdet_coeff.2]
      · simp
    exact h1.trans hrhs
  have hC0AC0 : C0 * A * C0 =
      (arcCount D : ℤ) • J - ((n : ℤ) - 1) • (Matrix.of (fun a _ => (D.outDeg a : ℤ)) +
        Matrix.of (fun _ b => (D.inDeg b : ℤ))) + ((n : ℤ) - 1) ^ 2 • A := by
    have hJA : ∀ a b, (J * A) a b = (D.inDeg b : ℤ) := fun a b => by
      rw [Matrix.mul_apply, OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => by dsimp [J, A, Matrix.of_apply]; split_ifs <;> norm_num
    have hAJ : ∀ a b, (A * J) a b = (D.outDeg a : ℤ) := fun a b => by
      rw [Matrix.mul_apply, OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => by dsimp [J, A, Matrix.of_apply]; split_ifs <;> norm_num
    have hJAJ : ∀ a b, (J * A * J) a b = (arcCount D : ℤ) := fun a b => by
      rw [Matrix.mul_apply]
      have : ∑ c : Fin n, (J * A) a c * J c b = ∑ c : Fin n, (D.inDeg c : ℤ) :=
        Finset.sum_congr rfl fun c _ => by simp [hJA a c, J]
      rw [this]
      have hs : ∑ c : Fin n, D.inDeg c = arcCount D := by
        rw [arcCount_eq_sum_ite]
        simp only [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter]
        exact Finset.sum_comm
      exact_mod_cast hs
    dsimp only [C0]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      J, hJA, hAJ, hJAJ]
    ring
  have hP1_eq : P1 = C1 := by
    have hmul : (1 - (n : ℤ)) • P1 = (1 - (n : ℤ)) • C1 := by
      have h1 := congrArg (C0 * ·) hcoeff1
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hC0_mul, Matrix.smul_mul, Matrix.one_mul,
        ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one] at h1
      have h2 : (1 - (n : ℤ)) • P1 = (arcCount D : ℤ) • C0 - C0 * A * C0 := by
        ext a b
        have hab := congrFun (congrFun h1 a) b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
        linarith
      rw [h2, hC0AC0]
      ext a b
      simp only [C0, C1, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      ring
    ext a b
    have hab := congrFun (congrFun hmul a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at hab
    exact Int.eq_of_mul_eq_mul_left (by omega : (1 : ℤ) - (n : ℤ) ≠ 0) hab
  -- Evaluate `QP i k` at `X = q` modulo `q²`.
  have heval_mod : ∀ f : Polynomial ℤ, f.eval (q : ℤ) ≡ f.coeff 0 + (q : ℤ) * f.coeff 1 [ZMOD (q : ℤ) ^ 2] := by
    intro f; induction f using Polynomial.induction_on' with
    | add p q hp hq =>
        simpa [Polynomial.eval_add, Polynomial.coeff_add, mul_add, add_add_add_comm] using hp.add hq
    | monomial d c =>
        cases d with
        | zero =>
            rw [Polynomial.eval_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
            simp
        | succ d =>
            cases d with
            | zero => simp [Polynomial.eval_monomial, mul_comm]
            | succ d =>
                rw [Polynomial.eval_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
                simp only [show d + 2 ≠ 0 by omega, show d + 2 ≠ 1 by omega, ↓reduceIte,
                  mul_zero, add_zero]
                rw [Int.modEq_iff_dvd, zero_sub, dvd_neg, show (q : ℤ) ^ (d + 2) = (q : ℤ) ^ 2 * (q : ℤ) ^ d by ring]
                exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hmap_K : (Polynomial.evalRingHom (q : ℤ)).mapMatrix KP = K := by
    ext a b
    simp only [KP, K, ι, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hmap_Q : ((Polynomial.evalRingHom (q : ℤ)).mapMatrix QP) i k = K.adjugate i k := by
    have := (Polynomial.evalRingHom (q : ℤ)).map_adjugate KP
    rw [hmap_K] at this; exact congrFun (congrFun this i) k
  rw [← hmap_Q]
  have h := heval_mod (QP i k)
  have h0 : (QP i k).coeff 0 = C0 i k := by rw [← hP0_eq]; rfl
  have h1 : (QP i k).coeff 1 = C1 i k := by rw [← hP1_eq]; rfl
  rw [h0, h1] at h
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Polynomial.coe_evalRingHom] using h

/-- **`skew_adjugate_congruence_mod_q_sq` (Neon #3 Eq. 3A.3):**
    Exact mod-`q²` upgrade of `skew_adjugate_congruence_mod_q` when `n = q * r + 1`. -/
theorem skew_adjugate_congruence_mod_q_sq {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (D : OrientedDigraph (q * r + 1)) (i k : Fin (q * r + 1)) :
    let n := q * r + 1
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if D.adj a b = true then 1 else 0
    let J : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun _ _ => 1
    let K : Matrix (Fin n) (Fin n) ℤ := 1 - J + (q : ℤ) • A
    let skewD : Fin n → ℤ := fun a => (D.inDeg a : ℤ) - (D.outDeg a : ℤ)
    let Ad_plus : ℤ := ∑ j : Fin n, (A.transpose - A) i j * (D.outDeg j : ℤ)
    ((A.transpose - A) * K.adjugate) i k ≡
      skewD i + (q : ℤ) * (((arcCount D : ℤ) - (r : ℤ)) * (A k i - A i k) -
        Ad_plus - skewD i * (D.inDeg k : ℤ)) [ZMOD ((q : ℤ) ^ 2)] := by
  intro n A J K skewD Ad_plus
  let C0 : Matrix (Fin n) (Fin n) ℤ := J - ((n : ℤ) - 1) • 1
  let C1 : Matrix (Fin n) (Fin n) ℤ :=
    (arcCount D : ℤ) • 1 - Matrix.of (fun a _ => (D.outDeg a : ℤ)) -
    Matrix.of (fun _ b => (D.inDeg b : ℤ)) + ((n : ℤ) - 1) • A
  have hmod : ((A.transpose - A) * K.adjugate) i k ≡
      ((A.transpose - A) * (C0 + (q : ℤ) • C1)) i k [ZMOD ((q : ℤ) ^ 2)] := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Int.ModEq.sum fun j _ =>
      Int.ModEq.mul_left _ (adj_B_sub_J_mod_q_sq hq (by nlinarith) D j k)
  have hin : ∑ j : Fin n, A j i = (D.inDeg i : ℤ) := by
    rw [OrientedDigraph.inDeg, OrientedDigraph.inNbrs, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by dsimp [A, Matrix.of_apply]; split_ifs <;> norm_num
  have hout : ∑ j : Fin n, A i j = (D.outDeg i : ℤ) := by
    rw [OrientedDigraph.outDeg, OrientedDigraph.outNbrs, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by dsimp [A, Matrix.of_apply]; split_ifs <;> norm_num
  have heval : ((A.transpose - A) * (C0 + (q : ℤ) • C1)) i k =
      skewD i + (q : ℤ) * (((arcCount D : ℤ) - (r : ℤ)) * (A k i - A i k) -
        Ad_plus - skewD i * (D.inDeg k : ℤ)) +
      (q : ℤ) ^ 2 * ((r : ℤ) * ((A.transpose - A) * A) i k) := by
    rw [Matrix.mul_add, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have h0 : ((A.transpose - A) * C0) i k = skewD i - (q : ℤ) * (r : ℤ) * (A k i - A i k) := by
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, C0, J,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hin, hout, skewD]
      push_cast [n]; ring
    have h1 : ((A.transpose - A) * C1) i k =
        (arcCount D : ℤ) * (A k i - A i k) - Ad_plus - skewD i * (D.inDeg k : ℤ) +
        (q : ℤ) * (r : ℤ) * ((A.transpose - A) * A) i k := by
      simp only [Matrix.mul_apply, C1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
        Matrix.transpose_apply, hin, hout, skewD, Ad_plus]
      have hterm : ∑ j : Fin n, (A j i - A i j) * (((n : ℤ) - 1) * A j k) =
          (q : ℤ) * (r : ℤ) * ∑ j : Fin n, (A j i - A i j) * A j k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast [n]; ring
      rw [hterm]; ring
    rw [h0, h1]; ring
  refine hmod.trans ?_
  rw [heval, Int.modEq_iff_dvd]
  refine ⟨-(r : ℤ) * ((A.transpose - A) * A) i k, ?_⟩
  ring

/-- **`strict_outdeg_excess_rigidity_allQ` (Neon #3 Theorem 3A.3(1)):**
    On `n = q r + 1` vertices (`q ≥ 2`), if `∃ x ∈ Δ_n, B_qᵀ x ≤ 1` and `δ⁺(H) ≥ r`,
    then `H` is `r`-out-regular, `B_qᵀ x = 1`, and `x > 0` strictly. -/
theorem strict_outdeg_excess_rigidity_allQ {q r : ℕ} (hq : 2 ≤ q)
    (H : OrientedDigraph (q * r + 1))
    (hδ : ∀ u : Fin (q * r + 1), r ≤ H.outDeg u)
    (x : Fin (q * r + 1) → ℝ) (hx_nn : ∀ u, 0 ≤ x u) (hx_sum : ∑ u, x u = 1)
    (hx_le : ∀ v, (((1 : Matrix (Fin (q * r + 1)) (Fin (q * r + 1)) ℝ) +
      (q : ℝ) • H.adjMat).transpose.mulVec x) v ≤ 1) :
    H.Outregular r ∧
    (∀ v, (((1 : Matrix (Fin (q * r + 1)) (Fin (q * r + 1)) ℝ) +
      (q : ℝ) • H.adjMat).transpose.mulVec x) v = 1) ∧
    (∀ v, 0 < x v) := by
  let n : ℕ := q * r + 1
  let B : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • H.adjMat
  let p : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : ∀ u : Fin n, 0 < p u := fun _ => by dsimp [p]; positivity
  have hp_sum : ∑ u : Fin n, p u = 1 := by simp [p, ne_of_gt hn_pos]
  have hBp_ge : ∀ u : Fin n, 1 ≤ (B.mulVec p) u := fun u => by
    rw [allQ_op_mulVec_apply]
    have hdeg : (r : ℝ) ≤ (H.outDeg u : ℝ) := by exact_mod_cast hδ u
    simp only [p, Finset.sum_const, nsmul_eq_mul, show (H.outNbrs u).card = H.outDeg u from rfl]
    push_cast [n]; rw [show 1 / ((q : ℝ) * (r : ℝ) + 1) +
        (q : ℝ) * ((H.outDeg u : ℝ) * (1 / ((q : ℝ) * (r : ℝ) + 1))) =
        (1 + (q : ℝ) * (H.outDeg u : ℝ)) / ((q : ℝ) * (r : ℝ) + 1) by ring,
      one_le_div (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hpair_ge : 1 ≤ dotProduct x (B.mulVec p) := by
    calc (1 : ℝ) = ∑ u, x u * 1 := by simp [hx_sum]
      _ ≤ ∑ u, x u * (B.mulVec p) u :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hBp_ge u) (hx_nn u)
  have hpair_le : dotProduct x (B.mulVec p) ≤ 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    calc ∑ v, p v * (B.transpose.mulVec x) v
        ≤ ∑ v, p v * 1 := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hx_le v) (le_of_lt (hp_pos v))
      _ = 1 := by simp [hp_sum]
  have hx_eq : ∀ v : Fin n, (B.transpose.mulVec x) v = 1 := fun v => by
    by_contra hne
    have hlt : (B.transpose.mulVec x) v < 1 := lt_of_le_of_ne (hx_le v) hne
    have hsum_lt : dotProduct p (B.transpose.mulVec x) < ∑ u, p u * 1 :=
      Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (hx_le u) (le_of_lt (hp_pos u)))
        ⟨v, Finset.mem_univ v, mul_lt_mul_of_pos_left hlt (hp_pos v)⟩
    rw [show ∑ u, p u * 1 = 1 by simp [hp_sum]] at hsum_lt
    have hswap : dotProduct x (B.mulVec p) = dotProduct p (B.transpose.mulVec x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    linarith
  have hx_pos : ∀ v : Fin n, 0 < x v := fun v => by
    let AZ : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if H.adj a b = true then 1 else 0
    let BTZ : Matrix (Fin n) (Fin n) ℤ := (1 + (q : ℤ) • AZ).transpose
    have hdet_mod : BTZ.det % (q : ℤ) = 1 := by
      rw [show BTZ.det = (1 + (q : ℤ) • AZ).det from Matrix.det_transpose _]
      exact det_one_add_m_smul_int_mod_m hq AZ
    have : NeZero q := ⟨by omega⟩
    let fZ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
    have hmap : fZ.mapMatrix BTZ = 1 := by
      ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, BTZ, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
      have hqz : fZ (q : ℤ) = 0 := by show ((q : ℤ) : ZMod q) = 0; simp
      rw [hqz, zero_mul, add_zero]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    have hadj_mod : fZ.mapMatrix BTZ.adjugate = 1 := by
      rw [fZ.map_adjugate BTZ, hmap, Matrix.adjugate_one]
    let c := (BTZ.adjugate.mulVec (fun _ => 1)) v
    have hc_mod : (c : ZMod q) = 1 := by
      simp only [c, Matrix.mulVec, dotProduct, mul_one, Int.cast_sum]
      have hsum_eq : ∑ j : Fin n, (BTZ.adjugate v j : ZMod q) =
          ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) (ZMod q)) v j :=
        Finset.sum_congr rfl fun j _ => by
          simpa [fZ] using congrFun (congrFun hadj_mod v) j
      rw [hsum_eq]; simp [Matrix.one_apply]
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0, Int.cast_zero] at hc_mod
      have hval : (1 : ℕ) % q = 0 := by
        have : Fact (1 < q) := ⟨by omega⟩
        have := congrArg ZMod.val hc_mod
        rw [ZMod.val_zero, ZMod.val_one] at this
        rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; exact this.symm
      rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hval; norm_num at hval
    have hcramer : (BTZ.det : ℝ) * x v = (c : ℝ) := by
      have hBT_eq : B.transpose = (Int.castRingHom ℝ).mapMatrix BTZ := by
        ext a b; simp only [B, BTZ, AZ, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          smul_eq_mul, OrientedDigraph.adjMat, Matrix.of_apply, map_add, map_mul]
        split_ifs <;> simp
      have hmul := congrArg (fun w => B.transpose.adjugate.mulVec w v) (funext hx_eq)
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      have hdet_eq : B.transpose.det = (BTZ.det : ℝ) := by
        rw [hBT_eq]; exact ((Int.castRingHom ℝ).map_det BTZ).symm
      have hadj_eq : B.transpose.adjugate.mulVec (fun _ => 1) v = (c : ℝ) := by
        rw [hBT_eq]; have hm := (Int.castRingHom ℝ).map_adjugate BTZ
        simp only [c, Matrix.mulVec, dotProduct, mul_one, Int.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by simpa using (congrFun (congrFun hm v) j).symm
      simpa [hdet_eq, hadj_eq, Pi.smul_apply, smul_eq_mul] using hmul
    have hx_ne : x v ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hcramer; exact hc_ne (Int.cast_eq_zero.mp hcramer.symm)
    exact lt_of_le_of_ne (hx_nn v) (Ne.symm hx_ne)
  have hreg : H.Outregular r := fun u => by
    have hBp_u : (B.mulVec p) u = 1 := by
      by_contra hne
      have hgt : 1 < (B.mulVec p) u := lt_of_le_of_ne (hBp_ge u) (Ne.symm hne)
      have hsum_gt : ∑ w, x w * 1 < dotProduct x (B.mulVec p) :=
        Finset.sum_lt_sum (fun w _ => mul_le_mul_of_nonneg_left (hBp_ge w) (hx_nn w))
          ⟨u, Finset.mem_univ u, mul_lt_mul_of_pos_left hgt (hx_pos u)⟩
      rw [show ∑ w, x w * 1 = 1 by simp [hx_sum]] at hsum_gt
      linarith
    rw [allQ_op_mulVec_apply] at hBp_u
    simp only [p, Finset.sum_const, nsmul_eq_mul, show (H.outNbrs u).card = H.outDeg u from rfl] at hBp_u
    have hreal : (H.outDeg u : ℝ) = (r : ℝ) := by
      have hmul := congrArg (· * (n : ℝ)) hBp_u
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hden : (q : ℝ) * (r : ℝ) + 1 ≠ 0 := by positivity
      have hn_r : (n : ℝ) = (q : ℝ) * (r : ℝ) + 1 := by exact_mod_cast (rfl : n = q * r + 1)
      rw [hn_r] at hmul
      field_simp [hden] at hmul
      exact mul_left_cancel₀ hq_ne (by linarith)
    exact_mod_cast hreal
  exact ⟨hreg, hx_eq, hx_pos⟩

/-- **`iterated_complement_minimality_indeg_ceiling_allQ` (Neon #3 Theorem 3A.3(2)):**
    Iterating `P27` (`complement_minimality_incoming_expansion_allQ`) `q - 2` times on
    `QFree(q)` (`q ≥ 3`) yields the universal all-`q` weighted in-degree ceiling:
    `l_v(x) + x_v + δ ≤ ((q - 1)/q)^(q - 1) (1 + δ) + ((q - 1)^(q - 2) / q^(q - 1)) x_v`. -/
theorem iterated_complement_minimality_indeg_ceiling_allQ {n q : ℕ} (hq : 3 ≤ q) (hn : 2 ≤ n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (x : Fin n → ℝ) (hx_pos : ∀ i, 0 < x i) (hx_sum : ∑ i, x i = 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (heq : ∀ i, x i + (q : ℝ) * (∑ j ∈ D.outNbrs i, x j) = 1 + δ)
    (hexp : ∀ T : Finset (Fin n), T.Nonempty → T ≠ Finset.univ →
      (1 + δ) / (q : ℝ) + (((q : ℝ) - 1) / (q : ℝ)) * (∑ i ∈ T, x i) ≤
        ∑ i ∈ T ∪ D.kOutImage T, x i)
    (v : Fin n) :
    (∑ j ∈ D.inNbrs v, x j) + x v + δ ≤
      (((q : ℝ) - 1) / (q : ℝ)) ^ (q - 1) * (1 + δ) +
      ((q : ℝ) - 1) ^ (q - 2) / (q : ℝ) ^ (q - 1) * x v := by
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hx_nn : ∀ i, 0 ≤ x i := fun i => le_of_lt (hx_pos i)
  have hxv_lt1 : x v < 1 := by
    have hother : ∃ w : Fin n, w ≠ v := by
      by_cases h : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun heq => by simp [Fin.ext_iff, h] at heq⟩
      · exact ⟨⟨0, by omega⟩, fun heq => h (by simp [Fin.ext_iff] at heq; exact heq.symm)⟩
    obtain ⟨w, hwv⟩ := hother
    have hsum_le : x v + x w ≤ 1 := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := ({v, w} : Finset (Fin n))) hx_nn
      rw [Finset.sum_pair hwv.symm, hx_sum] at this; exact this
    linarith [hx_pos w]
  have hd_pos : 0 < ∑ j ∈ D.outNbrs v, x j := by nlinarith [heq v]
  let S : ℕ → Finset (Fin n) := fun t => insert v (D.kInBall t v)
  have hS_sub : ∀ t : ℕ, t ≤ q - 1 → ∑ i ∈ S t, x i ≤ 1 - ∑ j ∈ D.outNbrs v, x j := fun t ht => by
    have hdisj : Disjoint (S t) (D.outNbrs v) :=
      Finset.disjoint_left.mpr fun w hwS hwO => by
        rcases Finset.mem_insert.mp hwS with rfl | hwB
        · have := (Finset.mem_filter.mp hwO).2; rw [D.irrefl] at this; cases this
        · obtain ⟨s, h1s, h2s, hws⟩ := (D.cumBall_eq_true_iff t w v).mp (Finset.mem_filter.mp hwB).2
          exact hfree ⟨1 + s, by omega, by omega, v, D.hasWalk_trans ⟨w, (Finset.mem_filter.mp hwO).2, rfl⟩ hws⟩
    have := Finset.sum_le_univ_sum_of_nonneg (s := S t ∪ D.outNbrs v) hx_nn
    rw [Finset.sum_union hdisj, hx_sum] at this; linarith
  have hS_step_sub : ∀ t : ℕ, S t ∪ D.kInImage (S t) ⊆ S (t + 1) := fun t w hw => by
    rcases Finset.mem_union.mp hw with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | hb
      · exact Finset.mem_insert_self _ _
      · obtain ⟨s, h1s, h2s, hws⟩ := (D.cumBall_eq_true_iff t w v).mp (Finset.mem_filter.mp hb).2
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, (D.cumBall_eq_true_iff (t + 1) w v).mpr ⟨s, h1s, by omega, hws⟩⟩)
    · obtain ⟨u, huS, hwu⟩ := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_insert.mp huS with rfl | hb
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, (D.cumBall_eq_true_iff (t + 1) w u).mpr ⟨1, le_rfl, by omega, ⟨u, hwu, rfl⟩⟩⟩)
      · obtain ⟨s, h1s, h2s, hus⟩ := (D.cumBall_eq_true_iff t u v).mp (Finset.mem_filter.mp hb).2
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, (D.cumBall_eq_true_iff (t + 1) w v).mpr
            ⟨1 + s, by omega, by omega, D.hasWalk_trans ⟨u, hwu, rfl⟩ hus⟩⟩)
  have hstep : ∀ t : ℕ, t + 1 ≤ q - 1 →
      ((q : ℝ) / ((q : ℝ) - 1)) * ((∑ i ∈ S t, x i) + δ) ≤ (∑ i ∈ S (t + 1), x i) + δ := by
    intro t ht
    have hP27 := complement_minimality_incoming_expansion_allQ hq D x hx_nn hx_sum δ hexp
      (S t) ⟨v, Finset.mem_insert_self _ _⟩
    have hmono : ∑ i ∈ S t ∪ D.kInImage (S t), x i ≤ ∑ i ∈ S (t + 1), x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (hS_step_sub t) fun i _ _ => hx_nn i
    have hlt1 : ∑ i ∈ S (t + 1), x i < 1 := lt_of_le_of_lt (hS_sub (t + 1) ht) (by linarith)
    have hmin_eq : min 1 (((q : ℝ) / ((q : ℝ) - 1)) * (∑ i ∈ S t, x i) + δ / ((q : ℝ) - 1)) =
        ((q : ℝ) / ((q : ℝ) - 1)) * (∑ i ∈ S t, x i) + δ / ((q : ℝ) - 1) := by
      refine min_eq_right ?_
      by_contra hgt; push Not at hgt
      have : (1 : ℝ) ≤ ∑ i ∈ S (t + 1), x i := by
        rw [min_eq_left (le_of_lt hgt)] at hP27; linarith
      linarith
    rw [hmin_eq] at hP27
    have hrew : ((q : ℝ) / ((q : ℝ) - 1)) * ((∑ i ∈ S t, x i) + δ) =
        ((q : ℝ) / ((q : ℝ) - 1)) * (∑ i ∈ S t, x i) + δ / ((q : ℝ) - 1) + δ := by
      field_simp [ne_of_gt hq1_pos]; ring
    linarith
  have hiter : ∀ k : ℕ, 1 + k ≤ q - 1 →
      ((q : ℝ) / ((q : ℝ) - 1)) ^ k * ((∑ i ∈ S 1, x i) + δ) ≤ (∑ i ∈ S (1 + k), x i) + δ := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [pow_succ', mul_assoc, show 1 + (k + 1) = (1 + k) + 1 by omega]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
          (hstep (1 + k) (by omega))
  have hbound := hiter (q - 2) (by omega)
  rw [show 1 + (q - 2) = q - 1 by omega] at hbound
  have hS1_eq : ∑ i ∈ S 1, x i = x v + ∑ j ∈ D.inNbrs v, x j := by
    have hI : D.kInBall 1 v = D.inNbrs v := by
      ext w
      simp only [OrientedDigraph.kInBall, OrientedDigraph.inNbrs, Finset.mem_filter,
        Finset.mem_univ, true_and, D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, h1, h2, hw⟩
        have ht : t = 1 := by omega
        subst ht; obtain ⟨z, hwz, hzv⟩ := hw; change z = v at hzv; subst z; exact hwz
      · intro h; exact ⟨1, le_rfl, le_rfl, ⟨v, h, rfl⟩⟩
    have hnot : v ∉ D.inNbrs v := fun h => by
      have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    dsimp [S]; rw [hI, Finset.sum_insert hnot]
  rw [hS1_eq] at hbound
  have hupper : (∑ i ∈ S (q - 1), x i) + δ ≤ ((q : ℝ) - 1) / (q : ℝ) * (1 + δ) + x v / (q : ℝ) := by
    have hs := hS_sub (q - 1) le_rfl
    have hdv : ∑ j ∈ D.outNbrs v, x j = (1 + δ - x v) / (q : ℝ) := by
      field_simp [ne_of_gt hq_pos]; linarith [heq v]
    rw [hdv] at hs
    have hsimp : 1 - (1 + δ - x v) / (q : ℝ) + δ = ((q : ℝ) - 1) / (q : ℝ) * (1 + δ) + x v / (q : ℝ) := by
      field_simp [ne_of_gt hq_pos]; ring
    linarith
  have hcomb := mul_le_mul_of_nonneg_left (hbound.trans hupper)
    (pow_nonneg (div_nonneg (le_of_lt hq1_pos) (le_of_lt hq_pos)) (q - 2))
  have hcancel : (((q : ℝ) - 1) / (q : ℝ)) ^ (q - 2) * (((q : ℝ) / ((q : ℝ) - 1)) ^ (q - 2)) = 1 := by
    rw [← mul_pow, show ((q : ℝ) - 1) / (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) = 1 by
      field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos], one_pow]
  rw [← mul_assoc, hcancel, one_mul] at hcomb
  have hrhs : (((q : ℝ) - 1) / (q : ℝ)) ^ (q - 2) *
      (((q : ℝ) - 1) / (q : ℝ) * (1 + δ) + x v / (q : ℝ)) =
      (((q : ℝ) - 1) / (q : ℝ)) ^ (q - 1) * (1 + δ) +
      ((q : ℝ) - 1) ^ (q - 2) / (q : ℝ) ^ (q - 1) * x v := by
    rw [mul_add, ← mul_assoc, ← pow_succ, show q - 2 + 1 = q - 1 by omega]
    congr 1
    rw [div_pow, show (q : ℝ) ^ (q - 1) = (q : ℝ) ^ (q - 2) * (q : ℝ) by
      rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp [hq_ne]
  rw [hrhs] at hcomb; linarith

/-- **`normal_digraph_C0_nonsingular` (Neon #3 Theorem 3A.4):**
    For every integer matrix `A` with `A * Aᵀ = Aᵀ * A` (in particular every normal /
    abelian Cayley digraph) and integers `a ≠ b` with `|a + b| ≥ 2`,
    `det(I + a A + b Aᵀ) ≠ 0`. -/
theorem normal_digraph_C0_nonsingular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hnorm : A * A.transpose = A.transpose * A) (a b : ℤ) (hab : a ≠ b) (habs : 2 ≤ |a + b|) :
    ((1 : Matrix (Fin n) (Fin n) ℤ) + a • A + b • A.transpose).det ≠ 0 := by
  intro hdet0
  let ι : ℤ →+* ℂ := Int.castRingHom ℂ
  let AC : Matrix (Fin n) (Fin n) ℂ := ι.mapMatrix A
  let MC : Matrix (Fin n) (Fin n) ℂ := ι.mapMatrix (1 + a • A + b • A.transpose)
  have hAC_ct : AC.conjTranspose = ι.mapMatrix A.transpose := by
    ext i j; simp [AC, Matrix.conjTranspose_apply, Matrix.transpose_apply, ι]
  have hMC_eq : MC = 1 + (a : ℂ) • AC + (b : ℂ) • AC.conjTranspose := by
    rw [hAC_ct]
    ext i j
    simp only [MC, AC, ι, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_intCast, Int.cast_add,
      Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]
  have hAC_norm : AC * AC.conjTranspose = AC.conjTranspose * AC := by
    rw [hAC_ct, ← map_mul, hnorm, map_mul]
  have hMC_det : MC.det = 0 := by
    have := ι.map_det (1 + a • A + b • A.transpose)
    rw [hdet0, map_zero] at this; exact this.symm
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMC_det
  let K : Submodule ℂ (Fin n → ℂ) := LinearMap.ker MC.toLin'
  have hcomm : MC * AC = AC * MC := by
    rw [hMC_eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hAC_norm]
  have hinv : ∀ w ∈ K, AC.toLin' w ∈ K := fun w hw => by
    change MC.mulVec (AC.mulVec w) = 0
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, show MC.mulVec w = 0 from hw,
      Matrix.mulVec_zero]
  let T : Module.End ℂ K := AC.toLin'.restrict hinv
  have : Nontrivial K := ⟨⟨⟨v, hv_ker⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw_mem, hw_ne⟩ := hα.exists_hasEigenvector
  have hAC_w : AC.mulVec w.1 = α • w.1 := by
    have := congrArg Subtype.val ((Module.End.mem_eigenspace_iff.mp hw_mem))
    exact this
  have hMC_w : MC.mulVec w.1 = 0 := w.2
  have hw1_ne : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
  -- Normality forces `ACᴴ w = star α • w`.
  have hAC_ct_w : AC.conjTranspose.mulVec w.1 = star α • w.1 := by
    let B : Matrix (Fin n) (Fin n) ℂ := AC - α • 1
    have hB_ct : B.conjTranspose = AC.conjTranspose - star α • 1 := by
      ext i j
      simp only [B, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, star_sub, star_mul']
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hB_norm : B * B.conjTranspose = B.conjTranspose * B := by
      rw [hB_ct]; simp only [B, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAC_norm, smul_sub, smul_smul,
        mul_comm α (star α)]
      abel
    have hBw : B.mulVec w.1 = 0 := by
      rw [show B = AC - α • 1 from rfl, Matrix.sub_mulVec, hAC_w, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_self]
    let u := B.conjTranspose.mulVec w.1
    have hdot0 : dotProduct (star u) u = 0 := by
      have h1 : dotProduct (star u) u = dotProduct (star w.1) ((B * B.conjTranspose).mulVec w.1) := by
        dsimp only [u]
        have hst : star (B.conjTranspose.mulVec w.1) = Matrix.vecMul (star w.1) B := by
          ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
            star_sum, mul_comm]
        rw [hst, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      rw [h1, hB_norm, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_zero, dotProduct_zero]
    have hu0 : u = 0 := by
      funext i
      have hre : (dotProduct (star u) u).re = ∑ j : Fin n, ((u j).re ^ 2 + (u j).im ^ 2) := by
        simp [dotProduct, Complex.mul_re, sq]
      rw [hdot0, Complex.zero_re] at hre
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp hre.symm i (Finset.mem_univ i)
      have hre0 : (u i).re = 0 := by nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]
      have him0 : (u i).im = 0 := by nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]
      exact Complex.ext hre0 him0
    have : (AC.conjTranspose.mulVec w.1) - star α • w.1 = 0 := by
      simpa [u, hB_ct, Matrix.sub_mulVec, Matrix.smul_mulVec] using hu0
    exact sub_eq_zero.mp this
  have hlin : (1 + (a : ℂ) * α + (b : ℂ) * star α) • w.1 = 0 := by
    rw [hMC_eq] at hMC_w
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAC_w, hAC_ct_w,
      smul_smul] at hMC_w
    simpa [add_smul, one_smul] using hMC_w
  have heig0 : 1 + (a : ℂ) * α + (b : ℂ) * star α = 0 := (smul_eq_zero.mp hlin).resolve_right hw1_ne
  have him : α.im = 0 := by
    have h := congrArg Complex.im heig0
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.zero_im] at h
    have : ((a - b : ℤ) : ℝ) * α.im = 0 := by push_cast; linarith
    have habR : ((a - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hab)
    exact (mul_eq_zero.mp this).resolve_left habR
  set m : ℤ := a + b
  have hm_ne : m ≠ 0 := fun h => by rw [h, abs_zero] at habs; norm_num at habs
  have hre : 1 + (m : ℝ) * α.re = 0 := by
    have h := congrArg Complex.re heig0
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h
    push_cast [m]; linarith
  have hα_rat : α = ((-1 : ℂ) / (m : ℂ)) := by
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_ne
    apply Complex.ext
    · have : (m : ℝ) * α.re = -1 := by linarith
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_ne
      simp [show α.re = -1 / (m : ℝ) by field_simp [hmR]; linarith]
    · simp [him]
  -- `α = -1 / m` is a root of the monic integer polynomial `A.charpoly`, impossible for `|m| ≥ 2`.
  have hroot : (A.charpoly.map ι).eval α = 0 := by
    have hcp : A.charpoly.map ι = AC.charpoly := (Matrix.charpoly_map A ι).symm
    rw [hcp, Matrix.eval_charpoly]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w.1, hw1_ne, by
      simp [Matrix.sub_mulVec, hAC_w]⟩
  rw [hα_rat] at hroot
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  set d := A.charpoly.natDegree
  have hQ0 : ∑ k ∈ Finset.range (d + 1),
      (A.charpoly.coeff k : ℤ) * (-1 : ℤ) ^ k * m ^ (d - k) = 0 := by
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_ne
    have hmul : (m : ℂ) ^ d * (A.charpoly.map ι).eval ((-1 : ℂ) / (m : ℂ)) = 0 := by
      rw [hroot, mul_zero]
    rw [Polynomial.eval_eq_sum_range, show (A.charpoly.map ι).natDegree = d by
      rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective)], Finset.mul_sum] at hmul
    have hcast : ((∑ k ∈ Finset.range (d + 1),
        A.charpoly.coeff k * (-1 : ℤ) ^ k * m ^ (d - k) : ℤ) : ℂ) = 0 := by
      rw [Int.cast_sum, ← hmul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow_split : (m : ℂ) ^ d = (m : ℂ) ^ k * (m : ℂ) ^ (d - k) := by
        rw [← pow_add, show k + (d - k) = d by omega]
      simp only [Polynomial.coeff_map, ι, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, div_pow]
      rw [hpow_split]; field_simp [hmC]
    exact Int.cast_eq_zero.mp hcast
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    show A.charpoly.coeff d = 1 from hmonic.coeff_natDegree, one_mul] at hQ0
  have hdvd : m ∣ (-1 : ℤ) ^ d := by
    have hsum_dvd : m ∣ ∑ k ∈ Finset.range d, A.charpoly.coeff k * (-1 : ℤ) ^ k * m ^ (d - k) :=
      Finset.dvd_sum fun k hk => by
        have hkd : 1 ≤ d - k := by have := Finset.mem_range.mp hk; omega
        exact dvd_mul_of_dvd_right (dvd_pow_self m (by omega)) _
    have heq : (-1 : ℤ) ^ d = -∑ k ∈ Finset.range d, A.charpoly.coeff k * (-1 : ℤ) ^ k * m ^ (d - k) := by
      linarith
    rw [heq]; exact dvd_neg.mpr hsum_dvd
  have hle1 : |m| ≤ 1 := by
    have hdvd1 : m ∣ (1 : ℤ) := by
      rcases neg_one_pow_eq_or ℤ d with h1 | h1 <;> rw [h1] at hdvd
      · exact hdvd
      · exact dvd_neg.mp hdvd
    rcases abs_choice m with h | h <;> rw [h]
    · exact Int.le_of_dvd (by norm_num) hdvd1
    · exact Int.le_of_dvd (by norm_num) (neg_dvd.mpr hdvd1)
  omega

/-- **`oai_dual_pi_skew_contraction` (Neon #3 Theorem 3B.4(2)):**
    On any minimal weighted `CH(q)` counterexample (`q ≥ 2`, `B PiMat = 1 pᵀ + δ I`, `PiMat B = x 1ᵀ + δ I`,
    `PiMat ≥ 0`, `B x = Bᵀ p = (1 + δ) 1`), any `OAI` dual vectors `y, z` satisfying
    `C_0ᵀ y = 1 - r` and `C_0 z = 1 - s` (`r, s ≥ 0`) obey entrywise:
    `yᵀ (Aᵀ - A) PiMat = -δ yᵀ - rᵀ PiMat ≤ -δ yᵀ` and `PiMat (Aᵀ - A) z = -δ z - PiMat s ≤ -δ z`,
    and summing yields `yᵀ (Aᵀ - A) x ≤ -δ` and `pᵀ (Aᵀ - A) z ≤ -δ`. -/
theorem oai_dual_pi_skew_contraction {n q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph n)
    (δ : ℝ) (p x : Fin n → ℝ) (PiMat : Matrix (Fin n) (Fin n) ℝ)
    (hPi_nn : ∀ i j, 0 ≤ PiMat i j)
    (hp_sum : ∑ i, p i = 1) (hx_sum : ∑ i, x i = 1)
    (hp_eq : (((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat).transpose.mulVec p) =
      fun _ => 1 + δ)
    (hx_eq : (((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat).mulVec x) =
      fun _ => 1 + δ)
    (hBPi : ((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat) * PiMat =
      Matrix.of (fun _ j => p j) + δ • 1)
    (hPiB : PiMat * ((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat) =
      Matrix.of (fun i _ => x i) + δ • 1)
    (y z r s : Fin n → ℝ)
    (hr_nn : ∀ i, 0 ≤ r i) (hs_nn : ∀ i, 0 ≤ s i)
    (hy_sum : ∑ i, y i = 1) (hz_sum : ∑ i, z i = 1)
    (hy_eq : (((1 : Matrix (Fin n) (Fin n) ℝ) + ((q : ℝ) - 1) • D.adjMat +
      D.adjMat.transpose).transpose.mulVec y) = (fun _ => 1) - r)
    (hz_eq : (((1 : Matrix (Fin n) (Fin n) ℝ) + ((q : ℝ) - 1) • D.adjMat +
      D.adjMat.transpose).mulVec z) = (fun _ => 1) - s) :
    let Urev := D.adjMat.transpose - D.adjMat
    (∀ j, (Urev * PiMat).vecMul y j = -δ * y j - PiMat.vecMul r j) ∧
    (∀ j, (Urev * PiMat).vecMul y j ≤ -δ * y j) ∧
    (∀ j, (PiMat * Urev).mulVec z j = -δ * z j - PiMat.mulVec s j) ∧
    (∀ j, (PiMat * Urev).mulVec z j ≤ -δ * z j) ∧
    dotProduct y (Urev.mulVec x) ≤ -δ ∧
    dotProduct p (Urev.mulVec z) ≤ -δ := by
  intro Urev
  let B : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat
  let C0 : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) + ((q : ℝ) - 1) • D.adjMat + D.adjMat.transpose
  have hC0_split : C0 = B + Urev := by
    ext i j; simp [C0, B, Urev]; ring
  have hB_det : IsUnit B.det := isUnit_iff_ne_zero.mpr (det_one_add_m_adjMat_ne_zero hq D)
  have hPi1 : PiMat.mulVec (fun _ => 1) = x := by
    have hmul : B.mulVec (PiMat.mulVec (fun _ => 1)) = B.mulVec x := by
      rw [Matrix.mulVec_mulVec, hBPi, hx_eq]
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
        Finset.sum_add_distrib, hp_sum]
    have := congrArg (B⁻¹.mulVec) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec] at this
    exact this
  have h1Pi : PiMat.vecMul (fun _ => 1) = p := by
    have hmul : Matrix.vecMul (PiMat.vecMul (fun _ => 1)) B = Matrix.vecMul p B := by
      rw [Matrix.vecMul_vecMul, hPiB]
      funext j
      have hpj : Matrix.vecMul p B j = 1 + δ := by
        have h1 : (B.transpose.mulVec p) j = 1 + δ := congrFun hp_eq j
        have h2 : Matrix.vecMul p B j = (B.transpose.mulVec p) j := by
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
        exact h2.trans h1
      rw [hpj]
      simp [Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
        Finset.sum_add_distrib, hx_sum]
    have := congrArg (fun v => Matrix.vecMul v B⁻¹) hmul
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hB_det, Matrix.vecMul_one,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hB_det, Matrix.vecMul_one] at this
    exact this
  have hrow_eq : ∀ j, (Urev * PiMat).vecMul y j = -δ * y j - PiMat.vecMul r j := fun j => by
    have hy_vec : Matrix.vecMul y C0 = (fun _ => 1) - r := by
      funext k
      have h1 : (C0.transpose.mulVec y) k = 1 - r k := congrFun hy_eq k
      have h2 : Matrix.vecMul y C0 k = (C0.transpose.mulVec y) k := by
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      exact h2.trans h1
    have h1 := congrFun (congrArg (fun v => Matrix.vecMul v PiMat) hy_vec) j
    have hL : Matrix.vecMul (Matrix.vecMul y C0) PiMat j = p j + δ * y j + (Urev * PiMat).vecMul y j := by
      have h1_part : Matrix.vecMul y (Matrix.of fun _ j => p j) j = p j := by
        simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hy_sum]
      have h2_part : Matrix.vecMul y (δ • (1 : Matrix (Fin n) (Fin n) ℝ)) j = δ * y j := by
        simp [Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]
      rw [Matrix.vecMul_vecMul, hC0_split, Matrix.add_mul, hBPi, Matrix.vecMul_add,
        Matrix.vecMul_add, Pi.add_apply, Pi.add_apply, h1_part, h2_part]
    have hR : Matrix.vecMul ((fun _ => 1) - r) PiMat j = p j - PiMat.vecMul r j := by
      rw [Matrix.sub_vecMul, Pi.sub_apply, h1Pi]
    rw [hL, hR] at h1; linarith
  have hcol_eq : ∀ j, (PiMat * Urev).mulVec z j = -δ * z j - PiMat.mulVec s j := fun j => by
    have h1 := congrFun (congrArg PiMat.mulVec hz_eq) j
    have hL : (PiMat.mulVec (C0.mulVec z)) j = x j + δ * z j + (PiMat * Urev).mulVec z j := by
      rw [Matrix.mulVec_mulVec, hC0_split, Matrix.mul_add, hPiB, Matrix.add_mulVec]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz_sum, mul_one, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hR : (PiMat.mulVec ((fun _ => 1) - s)) j = x j - PiMat.mulVec s j := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hPi1]
    rw [hL, hR] at h1; linarith
  have hrow_le : ∀ j, (Urev * PiMat).vecMul y j ≤ -δ * y j := fun j => by
    rw [hrow_eq j]
    have hnn : 0 ≤ PiMat.vecMul r j := by
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hr_nn i) (hPi_nn i j)
    linarith
  have hcol_le : ∀ j, (PiMat * Urev).mulVec z j ≤ -δ * z j := fun j => by
    rw [hcol_eq j]
    have hnn : 0 ≤ PiMat.mulVec s j := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hPi_nn j i) (hs_nn i)
    linarith
  have hsum_y : dotProduct y (Urev.mulVec x) ≤ -δ := by
    have hL : dotProduct y (Urev.mulVec x) = ∑ j, (Urev * PiMat).vecMul y j := by
      rw [← hPi1, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]; simp [dotProduct]
    rw [hL]; calc ∑ j, (Urev * PiMat).vecMul y j
        ≤ ∑ j, (-δ * y j) := Finset.sum_le_sum fun j _ => hrow_le j
      _ = -δ := by rw [← Finset.mul_sum, hy_sum, mul_one]
  have hsum_z : dotProduct p (Urev.mulVec z) ≤ -δ := by
    have hL : dotProduct p (Urev.mulVec z) = ∑ j, (PiMat * Urev).mulVec z j := by
      rw [← h1Pi, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]; simp [dotProduct]
    rw [hL]; calc ∑ j, (PiMat * Urev).mulVec z j
        ≤ ∑ j, (-δ * z j) := Finset.sum_le_sum fun j _ => hcol_le j
      _ = -δ := by rw [← Finset.mul_sum, hz_sum, mul_one]
  exact ⟨hrow_eq, hrow_le, hcol_eq, hcol_le, hsum_y, hsum_z⟩

end Section514


end DATG.Capstone
