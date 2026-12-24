/-
  LeanCH/DATG/AllQOAIAndL02.lean
  §5.13: All-k OAI(k) SubsetDeficit/StrictSubsetGrowth reduction (L16-T4), dyadic OAI-Pow, and all-q L02(q) theorems.
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.AllQTower

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.13. All-`k` `OAI(k)` `SubsetDeficit`/`StrictSubsetGrowth` Reduction
           (`L16-T4`), Dyadic `OAI-Pow` (`L16-T5`), Weighted `OAI-SSG`,
           All-`q` `L02(q)` Fenchel Equivalence / Mutual Information /
           Matrix-Packing Closure (`L02` Thms 1–4), All-`q` `L16` Structure
           (`L16-T1`–`T3`), & Complement-Minimality Law (`Carbon` Eq. 3.3)
    ========================================================================== -/

/-! ### Block A — All-`k` `OAI(k)` `SubsetDeficit(k)` & `StrictSubsetGrowth(k)` Reduction (`L16-T4`) -/

section Section513

/-- Exact `t`-step directed walk in an arbitrary binary relation `r`. -/
def HasWalkRel {V : Type*} (r : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | t + 1, u, v => ∃ w : V, r u w ∧ HasWalkRel r t w v

lemma HasWalkRel.trans {V : Type*} {r : V → V → Prop} :
    ∀ {t₁ t₂ : ℕ} {u v w : V},
      HasWalkRel r t₁ u v → HasWalkRel r t₂ v w → HasWalkRel r (t₁ + t₂) u w
  | 0, _, _, _, _, h1, h2 => by simpa [HasWalkRel] using (h1 ▸ h2)
  | t₁ + 1, t₂, u, v, w, ⟨z, huz, hzv⟩, h2 => by
      rw [Nat.succ_add]
      exact ⟨z, huz, hzv.trans h2⟩

lemma HasWalkRel.mono {V : Type*} {r s : V → V → Prop} (hsub : ∀ u v, r u v → s u v) :
    ∀ {t : ℕ} {u v : V}, HasWalkRel r t u v → HasWalkRel s t u v
  | 0, _, _, h => h
  | _ + 1, u, _, ⟨w, huw, hwv⟩ => ⟨w, hsub u w huw, hwv.mono hsub⟩

lemma HasWalkRel_adj_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (u v : Fin n), HasWalkRel (fun a b => D.adj a b = true) t u v ↔ D.hasWalk t u v
  | 0, u, v => Iff.rfl
  | t + 1, u, v => by
      constructor
      · rintro ⟨w, huw, hwv⟩; exact ⟨w, huw, (HasWalkRel_adj_iff D t w v).mp hwv⟩
      · rintro ⟨w, huw, hwv⟩; exact ⟨w, huw, (HasWalkRel_adj_iff D t w v).mpr hwv⟩

/-- `HasWalkLe D k u v`: existence of a directed walk of length `t ∈ [1, k]` from `u` to `v`. -/
def OrientedDigraph.hasWalkLe {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (u v : Fin n) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ D.hasWalk t u v

lemma OrientedDigraph.hasWalkLe_iff_cumBall {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (u v : Fin n) :
    D.hasWalkLe k u v ↔ D.cumBall k u v = true :=
  (D.cumBall_eq_true_iff k u v).symm

/-- Absence of directed closed walks of length in `[1, k]` for a general relation `r`. -/
def NoCycleLeRel {V : Type*} (r : V → V → Prop) (k : ℕ) : Prop :=
  ¬∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ ∃ v : V, HasWalkRel r t v v

lemma NoCycleLeRel.mono {V : Type*} {r s : V → V → Prop}
    (hsub : ∀ u v, s u v → r u v) {k : ℕ} (hr : NoCycleLeRel r k) : NoCycleLeRel s k :=
  fun ⟨t, h1, h2, v, hv⟩ => hr ⟨t, h1, h2, v, hv.mono hsub⟩

lemma NoCycleLeRel_adj_iff {n k : ℕ} (D : OrientedDigraph n) :
    NoCycleLeRel (fun a b => D.adj a b = true) k ↔ ¬D.hasDirectedCycleLe k := by
  unfold NoCycleLeRel OrientedDigraph.hasDirectedCycleLe
  simp_rw [HasWalkRel_adj_iff]

/-- One-step out-image of a vertex set `S` under relation `r`. -/
noncomputable def relImage {V : Type*} [Fintype V] (r : V → V → Prop) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ S, r u v

@[simp] lemma mem_relImage {V : Type*} [Fintype V] {r : V → V → Prop} {S : Finset V} {v : V} :
    v ∈ relImage r S ↔ ∃ u ∈ S, r u v := by
  classical
  simp [relImage]

/-- Exact `k`-step out-ball `{v | ∃ t ∈ [1, k], HasWalkRel r t u v}` from a single vertex `u`. -/
noncomputable def relBall {V : Type*} [Fintype V] (r : V → V → Prop) (k : ℕ) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ HasWalkRel r t u v

@[simp] lemma mem_relBall {V : Type*} [Fintype V] {r : V → V → Prop} {k : ℕ} {u v : V} :
    v ∈ relBall r k u ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ HasWalkRel r t u v := by
  classical
  simp [relBall]

/-- Exact `k`-step out-ball from a set `S`. -/
noncomputable def relBallSet {V : Type*} [Fintype V] (r : V → V → Prop) (k : ℕ) (S : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ S, ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ HasWalkRel r t u v

@[simp] lemma mem_relBallSet {V : Type*} [Fintype V] {r : V → V → Prop} {k : ℕ} {S : Finset V}
    {v : V} :
    v ∈ relBallSet r k S ↔ ∃ u ∈ S, ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ HasWalkRel r t u v := by
  classical
  simp [relBallSet]

/-- Multi-step shell union `⋃_{t=2}^k N^t(S)` under relation `r`. -/
noncomputable def relShellUnion {V : Type*} [Fintype V] (r : V → V → Prop) (k : ℕ) (S : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ S, ∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ HasWalkRel r t u v

@[simp] lemma mem_relShellUnion {V : Type*} [Fintype V] {r : V → V → Prop} {k : ℕ} {S : Finset V}
    {v : V} :
    v ∈ relShellUnion r k S ↔ ∃ u ∈ S, ∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ HasWalkRel r t u v := by
  classical
  simp [relShellUnion]

/-- Relation-level `SubsetDeficit(k)`. -/
def SubsetDeficitKRel {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (r : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    (relShellUnion r k S \ relImage r S).card < (k - 1) * (relImage r S \ S).card

/-- Relation-level `StrictSubsetGrowth(k)`. -/
def StrictSubsetGrowthKRel {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (r : V → V → Prop) :
    Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
    (k - 1) * U.card + (relShellUnion r k U).card < k * (relImage r U).card

/-- `k`-step forward ball `B_k^+(u)` of `D : OrientedDigraph n`. -/
def OrientedDigraph.kOutBall {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => D.cumBall k u v = true

/-- Strict `k`-step forward ball `B_k^+(u) \ {u}` of `D : OrientedDigraph n`. -/
def OrientedDigraph.kStrictBall {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (u : Fin n) :
    Finset (Fin n) :=
  (D.kOutBall k u).erase u

/-- `k`-step backward ball `B_k^-(u)` of `D : OrientedDigraph n`. -/
def OrientedDigraph.kInBall {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => D.cumBall k v u = true

/-- One-step out-image `N^+(S)` in `D : OrientedDigraph n`. -/
def OrientedDigraph.kOutImage {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ u ∈ S, D.adj u v = true

/-- One-step in-image `I(S) = N^-(S)` in `D : OrientedDigraph n`. -/
def OrientedDigraph.kInImage {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ u ∈ S, D.adj v u = true

/-- Shell union `⋃_{t=2}^k N^t(S)` in `D : OrientedDigraph n`. -/
noncomputable def OrientedDigraph.kOutShellUnion {n : ℕ} (D : OrientedDigraph n) (k : ℕ)
    (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => ∃ u ∈ S, ∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ D.hasWalk t u v

/-- Exact distance-`r` out-shell `D_r(i)` in `D : OrientedDigraph n`. -/
def OrientedDigraph.distOutShell {n : ℕ} (D : OrientedDigraph n) (r : ℕ) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => D.distStratum r i j = true

/-- Exact distance-`r` in-shell `D_r^{rev}(i)` in `D : OrientedDigraph n`. -/
def OrientedDigraph.distInShell {n : ℕ} (D : OrientedDigraph n) (r : ℕ) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => D.distStratum r j i = true

/-- `SubsetDeficitK k D` on `OrientedDigraph n`:
    `∀ ∅ ≠ S ⊂neq V, |(⋃_{r=2}^k N^r(S)) \ N^+(S)| < (k - 1) * |N^+(S) \ S|`. -/
def SubsetDeficitK {n : ℕ} (k : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    (D.kOutShellUnion k S \ D.kOutImage S).card < (k - 1) * (D.kOutImage S \ S).card

/-- `StrictSubsetGrowthK k D` on `OrientedDigraph n`:
    `∀ ∅ ≠ U ⊂neq V, (k - 1) * |U| + |⋃_{r=2}^k N^r(U)| < k * |N^+(U)|`. -/
def StrictSubsetGrowthK {n : ℕ} (k : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ →
    (k - 1) * U.card + (D.kOutShellUnion k U).card < k * (D.kOutImage U).card

lemma OrientedDigraph.kOutBall_eq_relBall {n : ℕ} (D : OrientedDigraph n) (k : ℕ) (u : Fin n) :
    D.kOutBall k u = relBall (fun a b => D.adj a b = true) k u := by
  ext v; simp [OrientedDigraph.kOutBall, D.cumBall_eq_true_iff, HasWalkRel_adj_iff]

lemma OrientedDigraph.kOutImage_eq_relImage {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    D.kOutImage S = relImage (fun a b => D.adj a b = true) S := by
  ext v; simp [OrientedDigraph.kOutImage]

lemma OrientedDigraph.kOutShellUnion_eq_relShellUnion {n : ℕ} (D : OrientedDigraph n) (k : ℕ)
    (S : Finset (Fin n)) :
    D.kOutShellUnion k S = relShellUnion (fun a b => D.adj a b = true) k S := by
  classical
  ext v; simp [OrientedDigraph.kOutShellUnion, HasWalkRel_adj_iff]

lemma OrientedDigraph.self_not_mem_kOutBall {n k : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe k) (u : Fin n) : u ∉ D.kOutBall k u := by
  intro hu
  obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k u u).mp (Finset.mem_filter.mp hu).2
  exact hfree ⟨t, h1, h2, u, hw⟩

lemma OrientedDigraph.kStrictBall_eq_kOutBall {n k : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe k) (u : Fin n) : D.kStrictBall k u = D.kOutBall k u :=
  Finset.erase_eq_of_notMem (D.self_not_mem_kOutBall hfree u)

lemma OrientedDigraph.self_not_mem_kInBall {n k : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe k) (u : Fin n) : u ∉ D.kInBall k u := by
  intro hu
  obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k u u).mp (Finset.mem_filter.mp hu).2
  exact hfree ⟨t, h1, h2, u, hw⟩

lemma OrientedDigraph.inNbrs_disjoint_kOutBall {n k : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe (k + 1)) (u : Fin n) :
    Disjoint (D.inNbrs u) (D.kOutBall k u) :=
  Finset.disjoint_left.mpr fun v hvI hvB => by
    have hvu : D.adj v u = true := (Finset.mem_filter.mp hvI).2
    obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k u v).mp (Finset.mem_filter.mp hvB).2
    have hcyc : D.hasWalk (t + 1) u u := D.hasWalk_trans hw ⟨u, hvu, rfl⟩
    exact hfree ⟨t + 1, by omega, by omega, u, hcyc⟩

lemma OrientedDigraph.outNbrs_disjoint_kInBall {n k : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe (k + 1)) (u : Fin n) :
    Disjoint (D.outNbrs u) (D.kInBall k u) :=
  Finset.disjoint_left.mpr fun v hvO hvB => by
    have huv : D.adj u v = true := (Finset.mem_filter.mp hvO).2
    obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k v u).mp (Finset.mem_filter.mp hvB).2
    have hcyc : D.hasWalk (1 + t) u u := D.hasWalk_trans ⟨v, huv, rfl⟩ hw
    exact hfree ⟨1 + t, by omega, by omega, u, hcyc⟩

lemma OrientedDigraph.not_hasDirectedCycleLe_of_le {n k₁ k₂ : ℕ} {D : OrientedDigraph n}
    (hle : k₁ ≤ k₂) (hfree : ¬D.hasDirectedCycleLe k₂) : ¬D.hasDirectedCycleLe k₁ :=
  fun ⟨t, h1, h2, v, hv⟩ => hfree ⟨t, h1, h2.trans hle, v, hv⟩

/-- **`oaiK_implies_weightedCH_k` (`L16-T4`):**
    Nonpositivity of `k A - H_k` on `QFree(k)` immediately implies unrestricted weighted `CH(k)`
    (and hence `LiteralAllQCH k` for every `k ≥ 1`). -/
theorem oaiK_implies_weightedCH_k {k : ℕ}
    (hoai : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, (k : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ ∑ j ∈ D.kStrictBall k i, x j) :
    (∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, x i + (k : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1) ∧
    LiteralAllQCH k := by
  have hw : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, x i + (k : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
    intro n hn D hfree x hx_nn hx_sum
    obtain ⟨i, hi⟩ := hoai n hn D hfree x hx_nn hx_sum
    have hnot : i ∉ D.kStrictBall k i := Finset.notMem_erase i _
    have hle : x i + ∑ j ∈ D.kStrictBall k i, x j ≤ 1 := by
      rw [← Finset.sum_insert hnot, ← hx_sum]
      exact Finset.sum_le_univ_sum_of_nonneg hx_nn
    exact ⟨i, by linarith⟩
  refine ⟨hw, fun n hn D hdeg => ?_⟩
  by_contra hfree
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
  obtain ⟨i, hi⟩ := hw n hn D hfree x (fun _ => by positivity) (by
    simp [x, ne_of_gt hn_pos])
  have hdeg_r : (n : ℝ) ≤ (k : ℝ) * (D.outDeg i : ℝ) := by exact_mod_cast hdeg i
  have hlhs : x i + (k : ℝ) * (∑ j ∈ D.outNbrs i, x j) =
      1 / (n : ℝ) + (k : ℝ) * (D.outDeg i : ℝ) / (n : ℝ) := by
    simp only [x, OrientedDigraph.outDeg, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hlhs] at hi
  have hge1 : 1 ≤ (k : ℝ) * (D.outDeg i : ℝ) / (n : ℝ) := by
    rw [one_le_div hn_pos]; exact hdeg_r
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  linarith

/-- **`oaiK_implies_weightedEulerianCH_succ` (`L16-T4`):**
    Nonpositivity of `k A - H_k` on `QFree(k)` immediately implies weighted-Eulerian `CH(k + 1)`. -/
theorem oaiK_implies_weightedEulerianCH_succ {k : ℕ}
    (hoai : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, (k : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ ∑ j ∈ D.kStrictBall k i, x j)
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe (k + 1))
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ∃ i : Fin n, x i + ((k : ℝ) + 1) * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  have hfree_k : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le (Nat.le_succ k) hfree
  obtain ⟨i, hi⟩ := hoai n hn D hfree_k x hx_nn hx_sum
  rw [D.kStrictBall_eq_kOutBall hfree_k] at hi
  have hdisj : Disjoint (D.inNbrs i) (D.kOutBall k i) := D.inNbrs_disjoint_kOutBall hfree i
  have hnot : i ∉ D.inNbrs i ∪ D.kOutBall k i := by
    intro hm
    rcases Finset.mem_union.mp hm with hI | hB
    · have := (Finset.mem_filter.mp hI).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
    · exact D.self_not_mem_kOutBall hfree_k i hB
  have hsum_le : ∑ j ∈ insert i (D.inNbrs i ∪ D.kOutBall k i), x j ≤ 1 := by
    rw [← hx_sum]; exact Finset.sum_le_univ_sum_of_nonneg hx_nn
  rw [Finset.sum_insert hnot, Finset.sum_union hdisj] at hsum_le
  exact ⟨i, by linarith [hi, heul i, hsum_le]⟩

/-- Generalized `strict_deficit_of_augmentation` with multiplicity `k`. -/
theorem strict_deficit_of_augmentation_mul {V : Type*} [DecidableEq V] (k : ℕ)
    (E : Finset V) (hE : E.Nonempty) (g : Finset V → ℕ) (hempty : g ∅ = 0)
    (step : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧ g (T ∪ Q) < g T + k * Q.card) :
    g E < k * E.card := by
  classical
  let feasible := E.powerset.filter fun T => T = ∅ ∨ g T < k * T.card
  have hfeasible : feasible.Nonempty := ⟨∅, by simp [feasible]⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image feasible Finset.card hfeasible
  have hTE : T ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hinvariant : T = ∅ ∨ g T < k * T.card := (Finset.mem_filter.mp hT).2
  have hgle : g T ≤ k * T.card := by
    rcases hinvariant with ht | ht
    · subst T; simp [hempty]
    · exact Nat.le_of_lt ht
  have heq : T = E := by
    by_contra hne
    obtain ⟨Q, hQne, hQ, hstep⟩ := step T hTE hne
    have hdisj : Disjoint T Q := Finset.disjoint_left.mpr fun v hvT hvQ =>
      (Finset.mem_sdiff.mp (hQ hvQ)).2 hvT
    have hcard : (T ∪ Q).card = T.card + Q.card := Finset.card_union_of_disjoint hdisj
    have hunion : T ∪ Q ⊆ E := fun v hv =>
      (Finset.mem_union.mp hv).elim (fun h => hTE h) (fun h => (Finset.mem_sdiff.mp (hQ h)).1)
    have hstrict : g (T ∪ Q) < k * (T ∪ Q).card := by
      rw [hcard, Nat.mul_add]; omega
    have hnew : T ∪ Q ∈ feasible :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hunion, Or.inr hstrict⟩
    have hmax' := hmax (T ∪ Q) hnew
    have hpos : 0 < Q.card := Finset.card_pos.mpr hQne
    omega
  rcases hinvariant with hempty' | hstrict
  · exact (hE.ne_empty (heq.symm.trans hempty')).elim
  · simpa only [heq] using hstrict

/-- Expansion set `W_k(T) = I₀ ∪ T ∪ B_{k-1}^+(T)` for the all-`k` `SubsetDeficit(k)` potential. -/
noncomputable def deficitSetK {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (k : ℕ) (S T : Finset V) : Finset V :=
  (relImage r S ∩ S) ∪ T ∪ relBallSet r (k - 1) T

/-- All-`k` subset-deficit potential `Φ_k(T) = |W_k(T) \ I₀|`. -/
noncomputable def deficitPotentialK {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (k : ℕ) (S T : Finset V) : ℕ :=
  (deficitSetK r k S T \ (relImage r S ∩ S)).card

lemma deficitPotentialK_empty {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (k : ℕ) (S : Finset V) : deficitPotentialK r k S ∅ = 0 := by
  have hb : relBallSet r (k - 1) ∅ = ∅ := by ext v; simp
  simp [deficitPotentialK, deficitSetK, hb]

private lemma deficitSetK_terminal {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) {k : ℕ} (hk : 2 ≤ k) (S : Finset V) :
    deficitSetK r k S (relImage r S \ S) = relImage r S ∪ relShellUnion r k S := by
  ext v
  simp only [deficitSetK, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
    mem_relBallSet, mem_relShellUnion]
  constructor
  · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨y, ⟨hyI, _⟩, t, ht1, htk, hwy⟩)
    · exact Or.inl h1
    · exact Or.inl h1
    · obtain ⟨s, hs, hsy⟩ := mem_relImage.mp hyI
      exact Or.inr ⟨s, hs, 1 + t, by omega, by omega, HasWalkRel.trans ⟨y, hsy, rfl⟩ hwy⟩
  · rintro (hI | ⟨s, hs, t, ht2, htk, hsw⟩)
    · by_cases hvS : v ∈ S
      · exact Or.inl (Or.inl ⟨hI, hvS⟩)
      · exact Or.inl (Or.inr ⟨hI, hvS⟩)
    · -- Induction on walk length to find the first exit from `S` (or stay in `S` until last step).
      have hex : ∀ (m : ℕ) (a b : V), 1 ≤ m → a ∈ S → HasWalkRel r m a b →
          b ∈ relImage r S ∨
          ∃ y ∈ relImage r S \ S, ∃ j : ℕ, 1 ≤ j ∧ j ≤ m - 1 ∧ HasWalkRel r j y b := by
        intro m
        induction m with
        | zero => intro _ _ hm; omega
        | succ m ih =>
            intro a b _ haS hab
            obtain ⟨z, haz, hzb⟩ := hab
            cases m with
            | zero =>
                change z = b at hzb; subst hzb
                exact Or.inl (mem_relImage.mpr ⟨a, haS, haz⟩)
            | succ m' =>
                by_cases hzS : z ∈ S
                · rcases ih z b (by omega) hzS hzb with hI | ⟨y, hyE, j, hj1, hjm, hyb⟩
                  · exact Or.inl hI
                  · exact Or.inr ⟨y, hyE, j, hj1, by omega, hyb⟩
                · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨mem_relImage.mpr ⟨a, haS, haz⟩, hzS⟩,
                    m' + 1, by omega, by omega, hzb⟩
      rcases hex t s v (by omega) hs hsw with hI | ⟨y, hyE, j, hj1, hjt, hyv⟩
      · by_cases hvS : v ∈ S
        · exact Or.inl (Or.inl ⟨hI, hvS⟩)
        · exact Or.inl (Or.inr ⟨hI, hvS⟩)
      · exact Or.inr ⟨y, Finset.mem_sdiff.mp hyE, j, hj1, by omega, hyv⟩

lemma deficitPotentialK_terminal {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) {k : ℕ} (hk : 2 ≤ k) (S : Finset V) :
    deficitPotentialK r k S (relImage r S \ S) =
      (relImage r S \ S).card + (relShellUnion r k S \ relImage r S).card := by
  unfold deficitPotentialK
  rw [deficitSetK_terminal r hk S]
  have hsplit : (relImage r S ∪ relShellUnion r k S) \ (relImage r S ∩ S) =
      (relImage r S \ S) ∪ (relShellUnion r k S \ relImage r S) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hdisj : Disjoint (relImage r S \ S) (relShellUnion r k S \ relImage r S) :=
    Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [hsplit, Finset.card_union_of_disjoint hdisj]

private lemma subsetDeficitKRel_of_arcMinimal {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) {r : V → V → Prop}
    (hr_irr : ∀ u, ¬r u u) (hfree : NoCycleLeRel r k)
    (hcounter : ∀ u : V, (relBall r k u).card < k * (relImage r {u}).card)
    (hmin : ∀ s : V → V → Prop, OAI.SeymourSecondNeighborhood.IsOriented s →
      NoCycleLeRel s k → (∀ u : V, (relBall s k u).card < k * (relImage s {u}).card) →
      (OAI.SeymourSecondNeighborhood.arcSet r).card ≤
      (OAI.SeymourSecondNeighborhood.arcSet s).card)
    (hr_asym : ∀ ⦃u v⦄, r u v → ¬r v u)
    (hbd : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (relImage r S \ S).Nonempty) :
    SubsetDeficitKRel k r := by
  classical
  intro S hS hSne
  have hE := hbd S hS hSne
  let I0 : Finset V := relImage r S ∩ S
  let E : Finset V := relImage r S \ S
  have hlt : deficitPotentialK r k S E < k * E.card := by
    refine strict_deficit_of_augmentation_mul k E hE (deficitPotentialK r k S)
      (deficitPotentialK_empty r k S) ?_
    intro T hTE hTne
    let s : V → V → Prop := fun x y => r x y ∧ ¬(x ∈ S ∧ y ∈ E \ T)
    have hs_ori : OAI.SeymourSecondNeighborhood.IsOriented s :=
      ⟨fun u hu => hr_irr u hu.1, fun h1 h2 => hr_asym h1.1 h2.1⟩
    have hs_free : NoCycleLeRel s k := hfree.mono fun _ _ h => h.1
    have hrem : (E \ T).Nonempty := by
      by_contra hempty
      apply hTne
      refine Finset.Subset.antisymm hTE fun y hy => ?_
      by_contra hyT
      exact hempty ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyT⟩⟩
    obtain ⟨b, hb⟩ := hrem
    obtain ⟨a, haS, hab⟩ := mem_relImage.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
    have harc_lt : (OAI.SeymourSecondNeighborhood.arcSet s).card <
        (OAI.SeymourSecondNeighborhood.arcSet r).card := by
      refine Finset.card_lt_card ⟨OAI.SeymourSecondNeighborhood.arcSet_mono fun _ _ h => h.1, ?_⟩
      intro hrev
      have hsab : s a b := OAI.SeymourSecondNeighborhood.mem_arcSet.mp
        (hrev (x := (a, b)) (OAI.SeymourSecondNeighborhood.mem_arcSet.mpr hab))
      exact hsab.2 ⟨haS, hb⟩
    have hgood : ∃ u : V, k * (relImage s {u}).card ≤ (relBall s k u).card := by
      by_contra hall; push Not at hall
      exact (Nat.not_le_of_lt harc_lt) (hmin s hs_ori hs_free hall)
    obtain ⟨u, hu_good⟩ := hgood
    have hlost : ∃ q : V, r u q ∧ ¬s u q := by
      by_contra hall; push Not at hall
      have h1 : relImage r {u} ⊆ relImage s {u} := fun q hq => by
        obtain ⟨x, hx, hxq⟩ := mem_relImage.mp hq
        rw [Finset.mem_singleton.mp hx] at hxq
        exact mem_relImage.mpr ⟨u, Finset.mem_singleton_self u, hall q hxq⟩
      have h2 : relBall s k u ⊆ relBall r k u := fun z hz => by
        obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
        exact mem_relBall.mpr ⟨t, ht1, htk, hw.mono fun _ _ h => h.1⟩
      have hc1 := Finset.card_le_card h1
      have hc2 := Finset.card_le_card h2
      have hbad := hcounter u
      have : k * (relImage r {u}).card ≤ k * (relImage s {u}).card := Nat.mul_le_mul_left k hc1
      omega
    obtain ⟨q, huq, hnsuq⟩ := hlost
    have hcut : u ∈ S ∧ q ∈ E \ T := by
      by_contra hn; exact hnsuq ⟨huq, hn⟩
    have huS : u ∈ S := hcut.1
    let Q : Finset V := relImage r {u} ∩ (E \ T)
    have hQne : Q.Nonempty := ⟨q, Finset.mem_inter.mpr
      ⟨mem_relImage.mpr ⟨u, Finset.mem_singleton_self u, huq⟩, hcut.2⟩⟩
    have hQsub : Q ⊆ E \ T := Finset.inter_subset_right
    have hQout : Q ⊆ relImage r {u} := Finset.inter_subset_left
    have hOut_eq : relImage s {u} = relImage r {u} \ Q := by
      ext x
      simp only [Finset.mem_sdiff, Q, Finset.mem_inter, mem_relImage, Finset.mem_singleton,
        exists_eq_left, s]
      constructor
      · rintro ⟨hrx, hnsx⟩; exact ⟨hrx, fun ⟨_, hxET⟩ => hnsx ⟨huS, hxET⟩⟩
      · rintro ⟨hrx, hnot⟩; exact ⟨hrx, fun ⟨_, hxET⟩ => hnot ⟨hrx, hxET⟩⟩
    have hOut_card : (relImage s {u}).card + Q.card = (relImage r {u}).card := by
      rw [hOut_eq]; exact Finset.card_sdiff_add_card_eq_card hQout
    -- Every vertex reachable from `S` in `t ∈ [1, k]` steps of `s` lies in `deficitSetK r k S T`.
    have hreach : ∀ (t : ℕ), 1 ≤ t → ∀ (a z : V), a ∈ S → HasWalkRel s t a z →
        z ∈ I0 ∪ T ∨ ∃ y ∈ T, ∃ m : ℕ, 1 ≤ m ∧ m ≤ t - 1 ∧ HasWalkRel r m y z := by
      intro t
      induction t with
      | zero => intro ht; omega
      | succ t ih =>
          intro _ a z haS haz
          cases t with
          | zero =>
              obtain ⟨w, haw, hwz⟩ := haz
              change w = z at hwz; subst w
              have hmem : z ∈ relImage r S := mem_relImage.mpr ⟨a, haS, haw.1⟩
              by_cases hzS : z ∈ S
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem, hzS⟩))
              · by_cases hzT : z ∈ T
                · exact Or.inl (Finset.mem_union_right _ hzT)
                · exact False.elim (haw.2 ⟨haS, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨hmem, hzS⟩, hzT⟩⟩)
          | succ t' =>
              -- Split off the last step of the walk `a ⇝_{t'+1} y →_s z`.
              have hsplit : ∃ y : V, HasWalkRel s (t' + 1) a y ∧ s y z := by
                clear ih
                suffices ∀ (m : ℕ) (x : V), HasWalkRel s (m + 1) x z →
                    ∃ y : V, HasWalkRel s m x y ∧ s y z from this (t' + 1) a haz
                intro m
                induction m with
                | zero =>
                    intro x ⟨w, hxw, hwz⟩
                    change w = z at hwz; subst hwz; exact ⟨x, rfl, hxw⟩
                | succ m ihm =>
                    intro x ⟨w, hxw, hwz⟩
                    obtain ⟨y, hwy, hyz⟩ := ihm w hwz
                    exact ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
              obtain ⟨y, hay, hyz⟩ := hsplit
              rcases ih (by omega) a y haS hay with hyIT | ⟨w, hwT, m, hm1, hmt, hwy⟩
              · rcases Finset.mem_union.mp hyIT with hyI | hyT
                · have hyS : y ∈ S := (Finset.mem_inter.mp hyI).2
                  have hmem : z ∈ relImage r S := mem_relImage.mpr ⟨y, hyS, hyz.1⟩
                  by_cases hzS : z ∈ S
                  · exact Or.inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmem, hzS⟩))
                  · by_cases hzT : z ∈ T
                    · exact Or.inl (Finset.mem_union_right _ hzT)
                    · exact False.elim (hyz.2 ⟨hyS, Finset.mem_sdiff.mpr
                        ⟨Finset.mem_sdiff.mpr ⟨hmem, hzS⟩, hzT⟩⟩)
                · exact Or.inr ⟨y, hyT, 1, le_rfl, by omega, ⟨z, hyz.1, rfl⟩⟩
              · exact Or.inr ⟨w, hwT, m + 1, by omega, by omega, hwy.trans ⟨z, hyz.1, rfl⟩⟩
    have hBall_s_sub_W : relBall s k u ⊆ deficitSetK r k S T := by
      intro z hz
      obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
      rcases hreach t ht1 u z huS hw with hIT | ⟨y, hyT, m, hm1, hmt, hyz⟩
      · exact Finset.mem_union_left _ hIT
      · exact Finset.mem_union_right _ (mem_relBallSet.mpr ⟨y, hyT, m, hm1, by omega, hyz⟩)
    have hBall_sub : relBall s k u ⊆ relBall r k u := fun z hz => by
      obtain ⟨t, ht1, htk, hw⟩ := mem_relBall.mp hz
      exact mem_relBall.mpr ⟨t, ht1, htk, hw.mono fun _ _ h => h.1⟩
    have hW_sub : deficitSetK r k S T ⊆ deficitSetK r k S (T ∪ Q) := by
      intro z hz
      simp only [deficitSetK, Finset.mem_union, mem_relBallSet] at hz ⊢
      rcases hz with (hI | hT) | ⟨y, hyT, m, hm1, hmk, hyz⟩
      · exact Or.inl (Or.inl hI)
      · exact Or.inl (Or.inr (Or.inl hT))
      · exact Or.inr ⟨y, Or.inl hyT, m, hm1, hmk, hyz⟩
    have hI0_sub_W : I0 ⊆ deficitSetK r k S T := fun z hz =>
      Finset.mem_union_left _ (Finset.mem_union_left _ hz)
    have hdiff_sub : deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T ⊆
        relBall r k u \ relBall s k u := by
      intro z hz
      obtain ⟨hzNew, hzOld⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_sdiff.mpr ⟨?_, fun hzs => hzOld (hBall_s_sub_W hzs)⟩
      simp only [deficitSetK, Finset.mem_union, mem_relBallSet] at hzNew hzOld
      push Not at hzOld
      rcases hzNew with (hI | (hT | hQ)) | ⟨y, hyTQ, m, hm1, hmk, hyz⟩
      · exact False.elim (hzOld.1.1 hI)
      · exact False.elim (hzOld.1.2 hT)
      · have hruq : r u z := by
          obtain ⟨x, hx, hxz⟩ := mem_relImage.mp (hQout hQ)
          rwa [Finset.mem_singleton.mp hx] at hxz
        exact mem_relBall.mpr ⟨1, le_rfl, by omega, ⟨z, hruq, rfl⟩⟩
      · rcases hyTQ with hyT | hyQ
        · exact False.elim (hzOld.2 y hyT m hm1 hmk hyz)
        · have hruy : r u y := by
            obtain ⟨x, hx, hxy⟩ := mem_relImage.mp (hQout hyQ)
            rwa [Finset.mem_singleton.mp hx] at hxy
          exact mem_relBall.mpr ⟨1 + m, by omega, by omega, HasWalkRel.trans ⟨y, hruy, rfl⟩ hyz⟩
    have hW_gain : deficitPotentialK r k S (T ∪ Q) =
        deficitPotentialK r k S T + (deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T).card := by
      unfold deficitPotentialK
      have hcard_old := Finset.card_sdiff_add_card_eq_card hI0_sub_W
      have hcard_new := Finset.card_sdiff_add_card_eq_card (hI0_sub_W.trans hW_sub)
      have hcard_W := Finset.card_sdiff_add_card_eq_card hW_sub
      change (deficitSetK r k S (T ∪ Q) \ I0).card =
        (deficitSetK r k S T \ I0).card + (deficitSetK r k S (T ∪ Q) \ deficitSetK r k S T).card
      omega
    have hball_gain : (relBall r k u \ relBall s k u).card + (relBall s k u).card =
        (relBall r k u).card := Finset.card_sdiff_add_card_eq_card hBall_sub
    have hdiff_le := Finset.card_le_card hdiff_sub
    have hbad := hcounter u
    have hmul_eq : k * (relImage s {u}).card + k * Q.card = k * (relImage r {u}).card := by
      rw [← Nat.mul_add, hOut_card]
    refine ⟨Q, hQne, hQsub, ?_⟩
    omega
  rw [deficitPotentialK_terminal r hk S] at hlt
  change (relImage r S \ S).card + (relShellUnion r k S \ relImage r S).card < k * E.card at hlt
  change (relShellUnion r k S \ relImage r S).card < (k - 1) * E.card
  have hkmul : (k - 1) * E.card + E.card = k * E.card := by
    have : (k - 1) + 1 = k := by omega
    calc (k - 1) * E.card + E.card = ((k - 1) + 1) * E.card := by ring
      _ = k * E.card := by rw [this]
  change E.card + (relShellUnion r k S \ relImage r S).card < k * E.card at hlt
  omega

/-- **`weighted_oaiK_ce_exists_unweighted_minimal_subsetDeficitK` (`L16-T4`):**
    If `k ≥ 2` and a finite `QFree(k)` digraph `D0` admits `x ∈ Δ_n` with `∀ i, x(B_k^+(i)) < k x(O_i)`,
    then there exists a finite strongly connected, positive-indegree, `QFree(k)` digraph `D`
    satisfying `SubsetDeficitK k D` (and `∀ u, |B_k^+(u)| < k d^+(u)`). -/
theorem weighted_oaiK_ce_exists_unweighted_minimal_subsetDeficitK {n k : ℕ} (hk : 2 ≤ k)
    (_hn : 0 < n) (D0 : OrientedDigraph n) (hfree0 : ¬D0.hasDirectedCycleLe k)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hce0 : ∀ i : Fin n, ∑ j ∈ D0.kStrictBall k i, x j < k * ∑ j ∈ D0.outNbrs i, x j) :
    ∃ (m : ℕ) (_hm : 2 ≤ m) (D : OrientedDigraph m),
      ¬D.hasDirectedCycleLe k ∧
      HasNoSinkCut D ∧
      (∀ u v : Fin m, u = v ∨ ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v) ∧
      (∀ v : Fin m, (D.inNbrs v).Nonempty) ∧
      (∀ u : Fin m, (D.kStrictBall k u).card < k * D.outDeg u) ∧
      SubsetDeficitK k D := by
  classical
  -- Step 1: Weighted → unweighted via integer floor blowup on `supp(x)`.
  have hsupp_ne : (Finset.univ.filter fun i : Fin n => 0 < x i).Nonempty := by
    by_contra hempty
    have hzero : ∀ i : Fin n, x i = 0 := fun i =>
      le_antisymm (not_lt.mp fun h => hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩)
        (hx_nn i)
    have : ∑ i : Fin n, x i = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith
  let supp := Finset.univ.filter fun i : Fin n => 0 < x i
  let eps (i : Fin n) : ℝ :=
    (k : ℝ) * (∑ j ∈ D0.outNbrs i, x j) - ∑ j ∈ D0.kStrictBall k i, x j
  have heps_pos : ∀ i : Fin n, 0 < eps i := fun i => sub_pos.mpr (hce0 i)
  obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image supp eps hsupp_ne
  obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image supp x hsupp_ne
  have he0 : 0 < eps i0 := heps_pos i0
  have hx0 : 0 < x j0 := (Finset.mem_filter.mp hj0_mem).2
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / x j0) (((k : ℝ) * (n : ℝ)) / eps i0))
  have hM_x : ∀ i ∈ supp, (1 : ℝ) ≤ (M : ℝ) * x i := fun i hi => by
    have h1 : 1 / x j0 < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have h2 : (1 : ℝ) < (M : ℝ) * x j0 := (div_lt_iff₀ hx0).mp h1
    have hle : x j0 ≤ x i := hj0_min i hi
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  have hM_eps : ∀ i ∈ supp, (k : ℝ) * (n : ℝ) < (M : ℝ) * eps i := fun i hi => by
    have h1 : ((k : ℝ) * (n : ℝ)) / eps i0 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
    have h2 : (k : ℝ) * (n : ℝ) < (M : ℝ) * eps i0 := (div_lt_iff₀ he0).mp h1
    have hle : eps i0 ≤ eps i := hi0_min i hi
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  let wt (i : Fin n) : ℕ := Nat.floor ((M : ℝ) * x i)
  have hwt_pos : ∀ i ∈ supp, 0 < wt i := fun i hi =>
    Nat.floor_pos.mpr (hM_x i hi)
  have hwt_zero : ∀ i : Fin n, i ∉ supp → wt i = 0 := fun i hi => by
    have hle0 : x i = 0 := le_antisymm
      (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (hx_nn i)
    simp [wt, hle0]
  have hsum_wt_pos : 0 < ∑ i : Fin n, wt i :=
    lt_of_lt_of_le (hwt_pos i0 hi0_mem)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
  let W := Σ i : Fin n, Fin (wt i)
  have hW_card_pos : 0 < Fintype.card W := by
    rw [Fintype.card_sigma]
    simpa using hsum_wt_pos
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let D_init : OrientedDigraph (Fintype.card W) :=
    { adj := fun a b => D0.adj (eW.symm a).1 (eW.symm b).1
      irrefl := fun a => D0.irrefl _
      antisymm := fun a b hab => D0.antisymm _ _ hab }
  have hD_init_free : ¬D_init.hasDirectedCycleLe k := by
    intro ⟨t, h1, h2, a, ha⟩
    have hproj : ∀ (s : ℕ) (u v : Fin (Fintype.card W)),
        D_init.hasWalk s u v → D0.hasWalk s (eW.symm u).1 (eW.symm v).1 := by
      intro s
      induction s with
      | zero => intro u v huv; change u = v at huv; subst huv; rfl
      | succ s ih => intro u v ⟨w, huw, hwv⟩; exact ⟨(eW.symm w).1, huw, ih w v hwv⟩
    exact hfree0 ⟨t, h1, h2, (eW.symm a).1, hproj t a a ha⟩
  have hD_init_ce : ∀ a : Fin (Fintype.card W),
      (D_init.kStrictBall k a).card < k * D_init.outDeg a := by
    intro a
    set u := (eW.symm a).1
    have hu_wt_pos : 0 < wt u := (eW.symm a).2.pos
    have hu_supp : u ∈ supp := by
      by_contra hn; have := hwt_zero u hn; omega
    have hO_card : D_init.outDeg a = ∑ j ∈ D0.outNbrs u, wt j := by
      unfold OrientedDigraph.outDeg
      have hbij : (D_init.outNbrs a).card =
          ((D0.outNbrs u).sigma fun j => (Finset.univ : Finset (Fin (wt j)))).card := by
        refine Finset.card_bij (fun b _ => eW.symm b)
          (fun b hb => Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
             Finset.mem_univ _⟩)
          (fun b1 _ b2 _ h => eW.symm.injective h)
          (fun p hp => ⟨eW p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            show D0.adj u (eW.symm (eW p)).1 = true
            simpa using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2⟩, by simp⟩)
      rw [hbij, Finset.card_sigma]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hproj : ∀ (s : ℕ) (p q : Fin (Fintype.card W)),
        D_init.hasWalk s p q → D0.hasWalk s (eW.symm p).1 (eW.symm q).1 := by
      intro s
      induction s with
      | zero => intro p q hpq; change p = q at hpq; subst hpq; rfl
      | succ s ih => intro p q ⟨w, hpw, hwq⟩; exact ⟨(eW.symm w).1, hpw, ih w q hwq⟩
    have hB_le : (D_init.kStrictBall k a).card ≤ ∑ j ∈ D0.kStrictBall k u, wt j := by
      have hcard_sig : ((D0.kStrictBall k u).sigma fun j => (Finset.univ : Finset (Fin (wt j)))).card =
          ∑ j ∈ D0.kStrictBall k u, wt j := by
        rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun j _ => by simp
      rw [← hcard_sig]
      refine Finset.card_le_card_of_injOn (fun b => eW.symm b) ?_ (fun _ _ _ _ h => eW.symm.injective h)
      intro b hb
      have hb_ball : b ∈ D_init.kOutBall k a := (Finset.mem_erase.mp hb).2
      obtain ⟨t, ht1, htk, hw⟩ := (D_init.cumBall_eq_true_iff k a b).mp (Finset.mem_filter.mp hb_ball).2
      have hw0 : D0.hasWalk t u (eW.symm b).1 := hproj t a b hw
      have hne0 : (eW.symm b).1 ≠ u := fun heq => hfree0 ⟨t, ht1, htk, u, heq ▸ hw0⟩
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_erase.mpr ⟨hne0, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (D0.cumBall_eq_true_iff k u _).mpr ⟨t, ht1, htk, hw0⟩⟩⟩,
         Finset.mem_univ _⟩
    have hreal_lt : (∑ j ∈ D0.kStrictBall k u, (wt j : ℝ)) <
        (k : ℝ) * ∑ j ∈ D0.outNbrs u, (wt j : ℝ) := by
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hub : ∑ j ∈ D0.kStrictBall k u, (wt j : ℝ) ≤
          (M : ℝ) * ∑ j ∈ D0.kStrictBall k u, x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => Nat.floor_le (mul_nonneg hM_nn (hx_nn j))
      have hlb : (M : ℝ) * (∑ j ∈ D0.outNbrs u, x j) - (n : ℝ) ≤
          ∑ j ∈ D0.outNbrs u, (wt j : ℝ) := by
        have hcard_le : ((D0.outNbrs u).card : ℝ) ≤ (n : ℝ) := by
          have := Finset.card_le_univ (D0.outNbrs u)
          rw [Fintype.card_fin] at this; exact_mod_cast this
        calc (M : ℝ) * (∑ j ∈ D0.outNbrs u, x j) - (n : ℝ)
            ≤ (M : ℝ) * (∑ j ∈ D0.outNbrs u, x j) - ((D0.outNbrs u).card : ℝ) := by linarith
          _ = ∑ j ∈ D0.outNbrs u, ((M : ℝ) * x j - 1) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
          _ ≤ ∑ j ∈ D0.outNbrs u, (wt j : ℝ) :=
                Finset.sum_le_sum fun j _ => le_of_lt (Nat.sub_one_lt_floor _)
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have he := hM_eps u hu_supp
      dsimp only [eps] at he
      nlinarith
    have hnat_lt : ∑ j ∈ D0.kStrictBall k u, wt j < k * ∑ j ∈ D0.outNbrs u, wt j := by
      rw [← Nat.cast_lt (α := ℝ)]
      simpa only [Nat.cast_sum, Nat.cast_mul] using hreal_lt
    calc (D_init.kStrictBall k a).card
        ≤ ∑ j ∈ D0.kStrictBall k u, wt j := hB_le
      _ < k * ∑ j ∈ D0.outNbrs u, wt j := hnat_lt
      _ = k * D_init.outDeg a := by rw [hO_card]
  -- Step 2: Vertex-minimal unweighted `QFree(k)` counterexample.
  let IsUnwCE (m : ℕ) (D : OrientedDigraph m) : Prop :=
    ¬D.hasDirectedCycleLe k ∧ ∀ u : Fin m, (D.kStrictBall k u).card < k * D.outDeg u
  have hex_v : ∃ m : ℕ, 0 < m ∧ ∃ D : OrientedDigraph m, IsUnwCE m D :=
    ⟨Fintype.card W, hW_card_pos, D_init, hD_init_free, hD_init_ce⟩
  let m : ℕ := Nat.find hex_v
  have hm_spec := Nat.find_spec hex_v
  have hm_pos : 0 < m := hm_spec.1
  -- Step 3: Arc-minimal on `Fin m`.
  have hex_a : ∃ c : ℕ, ∃ D : OrientedDigraph m, IsUnwCE m D ∧ arcCount D = c := by
    obtain ⟨D, hD⟩ := hm_spec.2
    exact ⟨arcCount D, D, hD, rfl⟩
  let c0 : ℕ := Nat.find hex_a
  obtain ⟨D, ⟨hD_free, hD_ce⟩, hD_arc⟩ := Nat.find_spec hex_a
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have h0 := hD_ce ⟨0, hm_pos⟩
    have hdeg0 : D.outDeg ⟨0, hm_pos⟩ = 0 := by
      unfold OrientedDigraph.outDeg OrientedDigraph.outNbrs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      have hj : j = ⟨0, hm_pos⟩ := Fin.ext (by omega)
      rw [hj, D.irrefl]; decide
    rw [hdeg0, Nat.mul_zero] at h0
    exact absurd h0 (Nat.not_lt_zero _)
  have hnoSink : HasNoSinkCut D := by
    intro S hS_ne hS_lt
    by_contra hall; push Not at hall
    have hclosed : ∀ u ∈ S, ∀ v : Fin m, D.adj u v = true → v ∈ S := fun u hu v huv => by
      by_contra hv; exact absurd huv (hall u hu v hv)
    have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
    let eS : Fin S.card ≃ {u : Fin m // u ∈ S} := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun a b => D.adj (eS a).1 (eS b).1
        irrefl := fun a => D.irrefl _
        antisymm := fun a b hab => D.antisymm _ _ hab }
    have hDS_free : ¬DS.hasDirectedCycleLe k := by
      intro ⟨t, h1, h2, a, ha⟩
      have hproj : ∀ (s : ℕ) (p q : Fin S.card),
          DS.hasWalk s p q → D.hasWalk s (eS p).1 (eS q).1 := by
        intro s
        induction s with
        | zero => intro p q hpq; change p = q at hpq; subst hpq; rfl
        | succ s ih => intro p q ⟨w, hpw, hwq⟩; exact ⟨(eS w).1, hpw, ih w q hwq⟩
      exact hD_free ⟨t, h1, h2, (eS a).1, hproj t a a ha⟩
    have hDS_ce : ∀ a : Fin S.card, (DS.kStrictBall k a).card < k * DS.outDeg a := by
      intro a
      set u := (eS a).1
      have hdeg_eq : DS.outDeg a = D.outDeg u := by
        unfold OrientedDigraph.outDeg
        refine Finset.card_bij (fun b _ => (eS b).1)
          (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
          (fun b1 _ b2 _ h => eS.injective (Subtype.ext h))
          (fun v hv => by
            have huv := (Finset.mem_filter.mp hv).2
            have hvS := hclosed u (eS a).2 v huv
            refine ⟨eS.symm ⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · show D.adj u (eS (eS.symm ⟨v, hvS⟩)).1 = true
              simpa using huv
            · simp)
      have hball_le : (DS.kStrictBall k a).card ≤ (D.kStrictBall k u).card := by
        have hproj : ∀ (s : ℕ) (p q : Fin S.card),
            DS.hasWalk s p q → D.hasWalk s (eS p).1 (eS q).1 := by
          intro s
          induction s with
          | zero => intro p q hpq; change p = q at hpq; subst hpq; rfl
          | succ s ih => intro p q ⟨w, hpw, hwq⟩; exact ⟨(eS w).1, hpw, ih w q hwq⟩
        refine Finset.card_le_card_of_injOn (fun b => (eS b).1) ?_
          (fun b1 _ b2 _ h => eS.injective (Subtype.ext h))
        intro b hb
        obtain ⟨hne, hb_mem⟩ := Finset.mem_erase.mp hb
        obtain ⟨t, ht1, htk, hw⟩ := (DS.cumBall_eq_true_iff k a b).mp (Finset.mem_filter.mp hb_mem).2
        refine Finset.mem_erase.mpr ⟨fun heq => hne (eS.injective (Subtype.ext heq)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff k u _).mpr ⟨t, ht1, htk, hproj t a b hw⟩⟩⟩
      have hmul_eq : k * DS.outDeg a = k * D.outDeg u := congrArg (k * ·) hdeg_eq
      have := hD_ce u; omega
    exact Nat.find_min hex_v hS_lt ⟨hS_pos, DS, hDS_free, hDS_ce⟩
  have hsc : ∀ u v : Fin m, u = v ∨ ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v := by
    intro u v
    let R : Finset (Fin m) := Finset.univ.filter fun w => u = w ∨ ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u w
    have huR : u ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl rfl⟩
    by_cases hlt : R.card < m
    · obtain ⟨a, haR, b, hbR, hab⟩ := hnoSink R ⟨u, huR⟩ hlt
      rcases (Finset.mem_filter.mp haR).2 with rfl | ⟨t, ht1, haw⟩
      · exact False.elim (hbR (Finset.mem_filter.mpr
          ⟨Finset.mem_univ b, Or.inr ⟨1, le_rfl, ⟨b, hab, rfl⟩⟩⟩))
      · exact False.elim (hbR (Finset.mem_filter.mpr
          ⟨Finset.mem_univ b, Or.inr ⟨t + 1, by omega, D.hasWalk_trans haw ⟨b, hab, rfl⟩⟩⟩))
    · have hcard : R.card = Fintype.card (Fin m) :=
        le_antisymm (Finset.card_le_univ R) (by rw [Fintype.card_fin]; omega)
      have huniv : R = Finset.univ := Finset.eq_univ_of_card R hcard
      have hvR : v ∈ R := by rw [huniv]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp hvR).2
  have hposIn : ∀ v : Fin m, (D.inNbrs v).Nonempty := by
    intro v
    have hScard : ({v}ᶜ : Finset (Fin m)).card = m - 1 := by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    have hSne : ({v}ᶜ : Finset (Fin m)).Nonempty := by
      rw [← Finset.card_pos, hScard]; omega
    obtain ⟨u, _, w, hw, huw⟩ := hnoSink ({v}ᶜ) hSne (by omega)
    have hwv : w = v := by simpa using hw
    subst hwv
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw⟩⟩
  -- Step 4: Apply `subsetDeficitKRel_of_arcMinimal` to `r u v := D.adj u v = true`.
  let r : Fin m → Fin m → Prop := fun u v => D.adj u v = true
  have hdefRel : SubsetDeficitKRel k r := by
    refine subsetDeficitKRel_of_arcMinimal hk
      (fun u hu => by dsimp only [r] at hu; rw [D.irrefl] at hu; cases hu)
      ((NoCycleLeRel_adj_iff D).mpr hD_free) ?_ ?_
      (fun _ _ h1 h2 => by dsimp only [r] at h1 h2; rw [D.antisymm _ _ h1] at h2; cases h2) ?_
    · intro u
      rw [← D.kOutBall_eq_relBall, ← D.kStrictBall_eq_kOutBall hD_free]
      have hO : relImage r {u} = D.outNbrs u := by
        ext v; simp [r, OrientedDigraph.outNbrs]
      rw [hO]; exact hD_ce u
    · intro s hs_ori hs_free hs_ce
      let Ds : OrientedDigraph m :=
        { adj := fun u v => decide (s u v)
          irrefl := fun u => decide_eq_false (hs_ori.loopless u)
          antisymm := fun u v huv => decide_eq_false (hs_ori.asymmetric (of_decide_eq_true huv)) }
      have hDs_r : (fun u v => Ds.adj u v = true) = s := by
        funext u v; simp [Ds]
      have hDs_free : ¬Ds.hasDirectedCycleLe k := by
        rw [← NoCycleLeRel_adj_iff, hDs_r]; exact hs_free
      have hDs_ce : ∀ u : Fin m, (Ds.kStrictBall k u).card < k * Ds.outDeg u := fun u => by
        rw [Ds.kStrictBall_eq_kOutBall hDs_free, Ds.kOutBall_eq_relBall, hDs_r]
        have hO : Ds.outNbrs u = relImage s {u} := by
          ext v; simp [OrientedDigraph.outNbrs, Ds]
        unfold OrientedDigraph.outDeg; rw [hO]; exact hs_ce u
      have harc_le : arcCount D ≤ arcCount Ds := by
        have := Nat.find_min' hex_a ⟨Ds, ⟨hDs_free, hDs_ce⟩, rfl⟩
        omega
      have hcard_eq : ∀ (E : OrientedDigraph m),
          (OAI.SeymourSecondNeighborhood.arcSet (fun u v => E.adj u v = true)).card = arcCount E :=
        fun E => by
          rw [arcCount_eq_sum_ite]
          unfold OAI.SeymourSecondNeighborhood.arcSet
          simp only [Finset.card_filter, Fintype.sum_prod_type]
      rw [hcard_eq D, ← hDs_r, hcard_eq Ds]; exact harc_le
    · intro S hSne hSuniv
      have hS_lt : S.card < m := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hSuniv⟩)
        simpa using this
      obtain ⟨u, huS, v, hvS, huv⟩ := hnoSink S hSne hS_lt
      exact ⟨v, Finset.mem_sdiff.mpr ⟨mem_relImage.mpr ⟨u, huS, huv⟩, hvS⟩⟩
  have hdef : SubsetDeficitK k D := fun S hSne hSuniv => by
    rw [D.kOutShellUnion_eq_relShellUnion, D.kOutImage_eq_relImage]
    exact hdefRel S hSne hSuniv
  exact ⟨m, hm_ge2, D, hD_free, hnoSink, hsc, hposIn, hD_ce, hdef⟩

/-- Transitive blowup `D ⊗ T_m` on `Fin (n * m)`. -/
def transitiveBlowup {n : ℕ} (D : OrientedDigraph n) (m : ℕ) : OrientedDigraph (n * m) where
  adj a b :=
    let p := finProdFinEquiv.symm a
    let q := finProdFinEquiv.symm b
    D.adj p.1 q.1 || (decide (p.1 = q.1) && decide (p.2 < q.2))
  irrefl a := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨D.irrefl _, Or.inr (lt_irrefl _)⟩
  antisymm a b hab := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases hab with h1 | ⟨heq, hlt⟩
    · refine ⟨D.antisymm _ _ h1, Or.inl fun heq => ?_⟩
      rw [heq, D.irrefl] at h1; cases h1
    · refine ⟨?_, Or.inr (not_lt_of_gt hlt)⟩
      rw [heq, D.irrefl]

/-- Walk-projection lemma for `OAI.SeymourSecondNeighborhood.blowup`:
    every positive-length walk either stays strictly increasing inside one fiber,
    or projects to a base walk of length `1 ≤ t' ≤ t`. -/
lemma blowup_hasWalk_proj {V : Type*} {r : V → V → Prop} {m : ℕ} :
    ∀ {t : ℕ} {p q : V × Fin m}, 1 ≤ t →
      HasWalkRel (OAI.SeymourSecondNeighborhood.blowup r m) t p q →
      (p.1 = q.1 ∧ p.2 < q.2) ∨ ∃ t' : ℕ, 1 ≤ t' ∧ t' ≤ t ∧ HasWalkRel r t' p.1 q.1
  | 0, _, _, ht, _ => by omega
  | 1, p, q, _, ⟨w, hpw, hwq⟩ => by
      change w = q at hwq; subst w
      rcases hpw with h1 | h2
      · exact Or.inr ⟨1, le_rfl, le_rfl, ⟨q.1, h1, rfl⟩⟩
      · exact Or.inl h2
  | t + 2, p, q, _, ⟨w, hpw, hwq⟩ => by
      rcases blowup_hasWalk_proj (t := t + 1) (by omega) hwq with ⟨hw1, hw2⟩ | ⟨t', ht1, htt, hrwq⟩
      · rcases hpw with h1 | ⟨hp1, hp2⟩
        · exact Or.inr ⟨1, le_rfl, by omega, ⟨q.1, by rwa [← hw1], rfl⟩⟩
        · exact Or.inl ⟨hp1.trans hw1, lt_trans hp2 hw2⟩
      · rcases hpw with h1 | ⟨hp1, _⟩
        · exact Or.inr ⟨1 + t', by omega, by omega, HasWalkRel.trans ⟨w.1, h1, rfl⟩ hrwq⟩
        · exact Or.inr ⟨t', ht1, by omega, hp1 ▸ hrwq⟩

private lemma blowup_mem_kOutImage_of_base {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} {m : ℕ} (U : Finset (V × Fin m)) {p : V × Fin m}
    (hp : p.1 ∈ relImage r (U.image Prod.fst)) :
    p ∈ relImage (OAI.SeymourSecondNeighborhood.blowup r m) U := by
  obtain ⟨v, hv, hvp⟩ := mem_relImage.mp hp
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hv
  exact mem_relImage.mpr ⟨q, hq, Or.inl (by simpa only [hqv] using hvp)⟩

/-- **`subsetDeficitK_implies_transitiveBlowup_strictSubsetGrowthK` (`L16-T4`):**
    For `k ≥ 2` and `m = (k - 1) * n + 1`, the transitive blowup `D ⊗ T_m` of any `QFree(k)`,
    positive-indegree `D` satisfying `SubsetDeficitK k D` is `QFree(k)`, has positive indegree,
    and satisfies `StrictSubsetGrowthK k`. -/
theorem subsetDeficitK_implies_transitiveBlowup_strictSubsetGrowthK {n k : ℕ} (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hpos : ∀ v : Fin n, (D.inNbrs v).Nonempty)
    (hdef : SubsetDeficitK k D) :
    let m : ℕ := (k - 1) * n + 1
    let g := transitiveBlowup D m
    ¬g.hasDirectedCycleLe k ∧
    (∀ v : Fin (n * m), (g.inNbrs v).Nonempty) ∧
    StrictSubsetGrowthK k g := by
  classical
  intro m g
  have hm_pos : 0 < m := by omega
  let r : Fin n → Fin n → Prop := fun a b => D.adj a b = true
  let br := OAI.SeymourSecondNeighborhood.blowup r m
  have hg_adj : ∀ a b : Fin (n * m),
      g.adj a b = true ↔ br (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := fun a b => by
    simp [g, transitiveBlowup, br, OAI.SeymourSecondNeighborhood.blowup, r,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hwalk_iff : ∀ (t : ℕ) (a b : Fin (n * m)),
      g.hasWalk t a b ↔ HasWalkRel br t (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := by
    intro t
    induction t with
    | zero =>
        intro a b
        constructor
        · intro h; change a = b at h; subst h; rfl
        · intro h; exact finProdFinEquiv.symm.injective h
    | succ t ih =>
        intro a b
        constructor
        · rintro ⟨w, haw, hwb⟩
          exact ⟨finProdFinEquiv.symm w, (hg_adj a w).mp haw, (ih w b).mp hwb⟩
        · rintro ⟨p, hap, hpb⟩
          exact ⟨finProdFinEquiv p, (hg_adj a _).mpr (by simpa using hap),
            (ih _ b).mpr (by simpa using hpb)⟩
  have hbr_free : ¬g.hasDirectedCycleLe k := by
    intro ⟨t, h1, h2, a, ha⟩
    have hb := (hwalk_iff t a a).mp ha
    rcases blowup_hasWalk_proj h1 hb with ⟨_, hlt⟩ | ⟨t', ht1, htt, hrw⟩
    · exact lt_irrefl _ hlt
    · exact hfree ⟨t', ht1, htt.trans h2, _, (HasWalkRel_adj_iff D t' _ _).mp hrw⟩
  have hbr_pos : ∀ v : Fin (n * m), (g.inNbrs v).Nonempty := fun v => by
    let p := finProdFinEquiv.symm v
    obtain ⟨u, hu⟩ := hpos p.1
    refine ⟨finProdFinEquiv (u, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (hg_adj _ v).mpr (Or.inl (by
      change D.adj (finProdFinEquiv.symm (finProdFinEquiv (u, p.2))).1 p.1 = true
      rw [Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hu).2))
  have hgrowth : StrictSubsetGrowthK k g := by
    intro U hU_ne hU_ne_univ
    let U' : Finset (Fin n × Fin m) := U.image finProdFinEquiv.symm
    let X' : Finset (Fin n × Fin m) := relImage br U'
    let Y' : Finset (Fin n × Fin m) := relShellUnion br k U'
    let S : Finset (Fin n) := U'.image Prod.fst
    have hU_card : U.card = U'.card := (Finset.card_image_of_injective U finProdFinEquiv.symm.injective).symm
    have hX_card : (g.kOutImage U).card = X'.card := by
      refine Finset.card_bij (fun b _ => finProdFinEquiv.symm b)
        (fun b hb => by
          obtain ⟨a, haU, hab⟩ := (Finset.mem_filter.mp hb).2
          exact mem_relImage.mpr ⟨finProdFinEquiv.symm a,
            Finset.mem_image.mpr ⟨a, haU, rfl⟩, (hg_adj a b).mp hab⟩)
        (fun _ _ _ _ h => finProdFinEquiv.symm.injective h)
        (fun q hq => by
          obtain ⟨p, hpU', hpq⟩ := mem_relImage.mp hq
          obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp hpU'
          exact ⟨finProdFinEquiv q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            a, haU, (hg_adj a _).mpr (by simpa using hpq)⟩, by simp⟩)
    have hY_card : (g.kOutShellUnion k U).card = Y'.card := by
      refine Finset.card_bij (fun b _ => finProdFinEquiv.symm b)
        (fun b hb => by
          obtain ⟨a, haU, t, ht2, htk, hab⟩ := (Finset.mem_filter.mp hb).2
          exact mem_relShellUnion.mpr ⟨finProdFinEquiv.symm a,
            Finset.mem_image.mpr ⟨a, haU, rfl⟩, t, ht2, htk, (hwalk_iff t a b).mp hab⟩)
        (fun _ _ _ _ h => finProdFinEquiv.symm.injective h)
        (fun q hq => by
          obtain ⟨p, hpU', t, ht2, htk, hpq⟩ := mem_relShellUnion.mp hq
          obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp hpU'
          exact ⟨finProdFinEquiv q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            a, haU, t, ht2, htk, (hwalk_iff t a _).mpr (by simpa using hpq)⟩, by simp⟩)
    rw [hU_card, hX_card, hY_card]
    have hU'_ne : U'.Nonempty := hU_ne.image _
    have hU'_ne_univ : U' ≠ Finset.univ := fun heq => by
      apply hU_ne_univ
      apply Finset.eq_univ_of_forall; intro a
      have : finProdFinEquiv.symm a ∈ U' := by rw [heq]; exact Finset.mem_univ _
      obtain ⟨b, hbU, hba⟩ := Finset.mem_image.mp this
      rwa [finProdFinEquiv.symm.injective hba] at hbU
    by_cases hS_univ : S = Finset.univ
    · have hX'_univ : X' = Finset.univ := by
        apply Finset.eq_univ_of_forall; intro p
        apply blowup_mem_kOutImage_of_base U'
        obtain ⟨u, hu⟩ := hpos p.1
        exact mem_relImage.mpr ⟨u, show u ∈ S by rw [hS_univ]; exact Finset.mem_univ u,
          (Finset.mem_filter.mp hu).2⟩
      have hUlt : U'.card < X'.card := by
        rw [hX'_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hU'_ne_univ⟩)
      have hYle : Y'.card ≤ X'.card := by
        rw [hX'_univ]; exact Finset.card_le_univ Y'
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul_lt : (k - 1) * U'.card < (k - 1) * X'.card := Nat.mul_lt_mul_of_pos_left hUlt hk1
      calc (k - 1) * U'.card + Y'.card < (k - 1) * X'.card + X'.card := by omega
        _ = k * X'.card := by
              have : (k - 1) + 1 = k := by omega
              rw [show (k - 1) * X'.card + X'.card = ((k - 1) + 1) * X'.card by ring, this]
    · have hS_ne : S.Nonempty := hU'_ne.image Prod.fst
      have hdefS : (relShellUnion r k S \ relImage r S).card < (k - 1) * (relImage r S \ S).card := by
        have h := hdef S hS_ne hS_univ
        rwa [D.kOutShellUnion_eq_relShellUnion, D.kOutImage_eq_relImage] at h
      have hloss_sub : (relImage r S \ S).product (Finset.univ : Finset (Fin m)) ⊆ X' \ U' := by
        intro p hp
        obtain ⟨hpA, hpS⟩ := Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1
        refine Finset.mem_sdiff.mpr ⟨blowup_mem_kOutImage_of_base U' hpA, fun hpU =>
          hpS (Finset.mem_image.mpr ⟨p, hpU, rfl⟩)⟩
      have hloss : (relImage r S \ S).card * m ≤ (X' \ U').card := by
        simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
          Fintype.card_fin] using Finset.card_le_card hloss_sub
      have hgain_sub : Y' \ X' ⊆
          (relShellUnion r k S \ relImage r S).product (Finset.univ : Finset (Fin m)) := by
        intro z hz
        obtain ⟨hzY, hzX⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨p, hpU', t, ht2, htk, hpz⟩ := mem_relShellUnion.mp hzY
        have hzA : z.1 ∉ relImage r S := fun hzA =>
          hzX (blowup_mem_kOutImage_of_base U' hzA)
        refine Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hzA⟩, Finset.mem_univ _⟩
        rcases blowup_hasWalk_proj (by omega) hpz with ⟨h1, h2⟩ | ⟨t', ht1, htt, hrw⟩
        · exact False.elim (hzX (mem_relImage.mpr ⟨p, hpU', Or.inr ⟨h1, h2⟩⟩))
        · by_cases ht1_eq : t' = 1
          · subst ht1_eq
            obtain ⟨w, hpw, hwz⟩ := hrw
            change w = z.1 at hwz; subst hwz
            exact False.elim (hzA (mem_relImage.mpr
              ⟨p.1, Finset.mem_image.mpr ⟨p, hpU', rfl⟩, hpw⟩))
          · exact mem_relShellUnion.mpr ⟨p.1, Finset.mem_image.mpr ⟨p, hpU', rfl⟩,
              t', by omega, htt.trans htk, hrw⟩
      have hgain : (Y' \ X').card ≤ (relShellUnion r k S \ relImage r S).card * m := by
        simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ,
          Fintype.card_fin] using Finset.card_le_card hgain_sub
      have hsrc : (U' \ X').card ≤ n := by
        have hinj : Set.InjOn Prod.fst (↑(U' \ X') : Set (Fin n × Fin m)) := by
          intro p hp q hq hpq
          apply Prod.ext hpq
          by_contra hij
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact (Finset.mem_sdiff.mp hq).2
              (mem_relImage.mpr ⟨p, (Finset.mem_sdiff.mp hp).1, Or.inr ⟨hpq, hlt⟩⟩)
          · exact (Finset.mem_sdiff.mp hp).2
              (mem_relImage.mpr ⟨q, (Finset.mem_sdiff.mp hq).1, Or.inr ⟨hpq.symm, hgt⟩⟩)
        have hc := Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) hinj
        simpa only [Finset.card_univ, Fintype.card_fin] using hc
      have hamp : (Y' \ X').card + m ≤ (k - 1) * (X' \ U').card := by
        have hstep : ((relShellUnion r k S \ relImage r S).card + 1) * m ≤
            ((k - 1) * (relImage r S \ S).card) * m :=
          Nat.mul_le_mul_right m (Nat.succ_le_of_lt hdefS)
        have h1 : (Y' \ X').card + m ≤ ((k - 1) * (relImage r S \ S).card) * m := by
          rw [Nat.add_mul, Nat.one_mul] at hstep; omega
        have h2 : ((k - 1) * (relImage r S \ S).card) * m ≤ (k - 1) * (X' \ U').card := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (k - 1) hloss
        exact h1.trans h2
      have hsrc_lt : (k - 1) * (U' \ X').card < m := by
        have := Nat.mul_le_mul_left (k - 1) hsrc; omega
      have hcomb : (k - 1) * (U' \ X').card + (Y' \ X').card < (k - 1) * (X' \ U').card := by omega
      have hUX := Finset.card_sdiff_add_card U' X'
      have hXU := Finset.card_sdiff_add_card X' U'
      rw [Finset.union_comm X' U'] at hXU
      have hY_le : Y'.card ≤ (Y' \ X').card + X'.card := Finset.card_le_card_sdiff_add_card
      have hU_eq : (k - 1) * U'.card = (k - 1) * (U' \ X').card + (k - 1) * (U' ∩ X').card := by
        rw [← Nat.mul_add, Finset.card_sdiff_add_card_inter]
      have hX_eq : (k - 1) * X'.card = (k - 1) * (X' \ U').card + (k - 1) * (U' ∩ X').card := by
        rw [Finset.inter_comm, ← Nat.mul_add, Finset.card_sdiff_add_card_inter]
      have hk_eq : k * X'.card = (k - 1) * X'.card + X'.card := by
        have : (k - 1) + 1 = k := by omega
        calc k * X'.card = ((k - 1) + 1) * X'.card := by rw [this]
          _ = (k - 1) * X'.card + X'.card := by ring
      omega
  exact ⟨hbr_free, hbr_pos, hgrowth⟩

/-- **`no_strictSubsetGrowthK_implies_literalAllQCH` (`L16-T4`):**
    For every `k ≥ 2`, ruling out `StrictSubsetGrowthK k` on finite positive-indegree `QFree(k)`
    digraphs immediately proves `LiteralAllQCH k` (and unrestricted weighted `CH(k)`). -/
theorem no_strictSubsetGrowthK_implies_literalAllQCH {k : ℕ} (hk : 2 ≤ k)
    (hno : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe k → (∀ v : Fin n, (D.inNbrs v).Nonempty) → ¬StrictSubsetGrowthK k D) :
    LiteralAllQCH k := by
  refine (oaiK_implies_weightedCH_k ?_).2
  intro n hn D0 hfree0 x hx_nn hx_sum
  by_contra hce; push Not at hce
  obtain ⟨m, hm2, D, hfree, _, _, hpos, _, hdef⟩ :=
    weighted_oaiK_ce_exists_unweighted_minimal_subsetDeficitK hk hn D0 hfree0 x hx_nn hx_sum hce
  obtain ⟨hg_free, hg_pos, hg_growth⟩ :=
    subsetDeficitK_implies_transitiveBlowup_strictSubsetGrowthK hk D hfree hpos hdef
  have hprod_pos : 0 < m * ((k - 1) * m + 1) := Nat.mul_pos (by omega) (by omega)
  exact hno _ hprod_pos (transitiveBlowup D ((k - 1) * m + 1)) hg_free hg_pos hg_growth

/-- **`no_strictSubsetGrowth3_implies_literalCH3` (`L16-T4`):**
    Ruling out `StrictSubsetGrowthK 3` on finite positive-indegree triangle-free digraphs
    proves unrestricted `LiteralCH3`. -/
theorem no_strictSubsetGrowth3_implies_literalCH3
    (hno : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe 3 → (∀ v : Fin n, (D.inNbrs v).Nonempty) → ¬StrictSubsetGrowthK 3 D) :
    LiteralCH3 := by
  intro n hn D hdeg
  have hcyc := no_strictSubsetGrowthK_implies_literalAllQCH (by norm_num) hno n hn D hdeg
  obtain ⟨t, ht1, ht3, u, hu⟩ := hcyc
  interval_cases t
  · obtain ⟨w, huw, hwu⟩ := hu; change w = u at hwu; subst hwu
    rw [D.irrefl] at huw; cases huw
  · obtain ⟨v, huv, w, hvw, hwu⟩ := hu; change w = u at hwu; subst w
    rw [D.antisymm u v huv] at hvw; cases hvw
  · obtain ⟨v, huv, w, hvw, z, hwz, hzu⟩ := hu; change z = u at hzu; subst z
    exact ⟨u, v, w, huv, hvw, hwz⟩

/-! ### Block B — Dyadic `OAI-Pow` Theorem & Weighted `OAI-SSG` (`L16-T5` + `L02-Thm 4(d)`) -/

/-- **`dyadic_oai_pow_bound` (`L16-T5`):**
    For every `r ≥ 1` and every `QFree(2r)` digraph `D`, `H_r(D)` is oriented and vendored `OAI`
    yields `∀ x ∈ Δ_n, ∃ i, 2 * x(B_r^+(i) \ {i}) ≤ x(B_{2r}^+(i) \ {i})`. -/
theorem dyadic_oai_pow_bound {n r : ℕ} (hr : 1 ≤ r) (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe (2 * r))
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    ∃ i : Fin n,
      2 * (∑ j ∈ D.kStrictBall r i, x j) ≤ ∑ j ∈ D.kStrictBall (2 * r) i, x j := by
  let Hr : OrientedDigraph n :=
    { adj := fun u v => D.cumBall r u v
      irrefl := fun u => Bool.eq_false_iff.mpr fun hu => by
        obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff r u u).mp hu
        exact hfree ⟨t, h1, by omega, u, hw⟩
      antisymm := fun u v huv => Bool.eq_false_iff.mpr fun hvu => by
        obtain ⟨t₁, h1, h2, hw1⟩ := (D.cumBall_eq_true_iff r u v).mp huv
        obtain ⟨t₂, h3, h4, hw2⟩ := (D.cumBall_eq_true_iff r v u).mp hvu
        exact hfree ⟨t₁ + t₂, by omega, by omega, u, D.hasWalk_trans hw1 hw2⟩ }
  obtain ⟨i, hi⟩ := weighted_seymour_second_neighborhood hn Hr x hx_nn hx_sum
  have hfree_r : ¬D.hasDirectedCycleLe r := D.not_hasDirectedCycleLe_of_le (by omega) hfree
  have hO_eq : Hr.outNbrs i = D.kStrictBall r i := by
    rw [D.kStrictBall_eq_kOutBall hfree_r]; rfl
  let S2 : Finset (Fin n) := Finset.univ.filter fun k : Fin n =>
    k ≠ i ∧ Hr.adj i k = false ∧ ∃ j : Fin n, Hr.adj i j = true ∧ Hr.adj j k = true
  have hdisj : Disjoint (D.kStrictBall r i) S2 :=
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      rw [← hO_eq] at hk1
      have h1 : Hr.adj i k = true := (Finset.mem_filter.mp hk1).2
      have h2 : Hr.adj i k = false := (Finset.mem_filter.mp hk2).2.2.1
      rw [h1] at h2; cases h2
  have hsub : D.kStrictBall r i ∪ S2 ⊆ D.kStrictBall (2 * r) i := by
    intro k hk
    rw [D.kStrictBall_eq_kOutBall hfree]
    rcases Finset.mem_union.mp hk with h1 | h2
    · rw [D.kStrictBall_eq_kOutBall hfree_r] at h1
      obtain ⟨t, ht1, ht2, hw⟩ := (D.cumBall_eq_true_iff r i k).mp (Finset.mem_filter.mp h1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        (D.cumBall_eq_true_iff (2 * r) i k).mpr ⟨t, ht1, by omega, hw⟩⟩
    · obtain ⟨_, _, j, hij, hjk⟩ := (Finset.mem_filter.mp h2).2
      obtain ⟨t₁, h1, h2', hw1⟩ := (D.cumBall_eq_true_iff r i j).mp hij
      obtain ⟨t₂, h3, h4, hw2⟩ := (D.cumBall_eq_true_iff r j k).mp hjk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        (D.cumBall_eq_true_iff (2 * r) i k).mpr ⟨t₁ + t₂, by omega, by omega, D.hasWalk_trans hw1 hw2⟩⟩
  have hsum_le : ∑ j ∈ D.kStrictBall r i, x j + ∑ j ∈ S2, x j ≤
      ∑ j ∈ D.kStrictBall (2 * r) i, x j := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hx_nn j
  rw [hO_eq] at hi
  exact ⟨i, by linarith⟩

/-- Helper: on any transitive-triple-free digraph with weighted out-degree `≡ d`,
    every vertex satisfies `2 * d ≤ x(B_2^+(i) \ {i})`. -/
private lemma ttFree_outRegular_kStrictBall2_ge {n : ℕ} (D : OrientedDigraph n)
    (hfree2 : ¬D.hasDirectedCycleLe 2)
    (httf : ∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (d : ℝ)
    (hreg : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = d) (i : Fin n) :
    2 * d ≤ ∑ j ∈ D.kStrictBall 2 i, x j := by
  by_cases hd0 : d ≤ 0
  · linarith [Finset.sum_nonneg fun j (_ : j ∈ D.kStrictBall 2 i) => hx_nn j]
  · push Not at hd0
    have hne : (D.outNbrs i).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hreg i; rw [h, Finset.sum_empty] at this; linarith
    obtain ⟨j, hj⟩ := hne
    have hij : D.adj i j = true := (Finset.mem_filter.mp hj).2
    have hdisj : Disjoint (D.outNbrs i) (D.outNbrs j) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 => by
        have h1 : D.adj i k = true := (Finset.mem_filter.mp hk1).2
        have h2 : D.adj j k = true := (Finset.mem_filter.mp hk2).2
        rw [httf i j k hij h2] at h1; cases h1
    have hsub : D.outNbrs i ∪ D.outNbrs j ⊆ D.kStrictBall 2 i := by
      intro k hk
      rw [D.kStrictBall_eq_kOutBall hfree2]
      rcases Finset.mem_union.mp hk with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          (D.cumBall_eq_true_iff 2 i k).mpr ⟨1, le_rfl, by omega, ⟨k, (Finset.mem_filter.mp h1).2, rfl⟩⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          (D.cumBall_eq_true_iff 2 i k).mpr
            ⟨2, by omega, le_rfl, ⟨j, hij, k, (Finset.mem_filter.mp h2).2, rfl⟩⟩⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hx_nn k
    rw [Finset.sum_union hdisj, hreg i, hreg j] at hle
    linarith

/-- **`ttFree_outRegular_weighted_CH4` (`L16-T5`):**
    Exact unconditional weighted out-regular TT-free `CH(4)` allowing arbitrary 3- and 4-step shortcuts! -/
theorem ttFree_outRegular_weighted_CH4 {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (httf : ∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) (d : ℝ)
    (hreg : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = d) :
    ∃ i : Fin n, x i + 4 * d ≤ 1 := by
  obtain ⟨i, hi⟩ := dyadic_oai_pow_bound (r := 2) (by omega) hn D (by simpa using hfree) x hx_nn hx_sum
  have h2 := ttFree_outRegular_kStrictBall2_ge D
    (D.not_hasDirectedCycleLe_of_le (by omega) hfree) httf x hx_nn d hreg i
  have hnot : i ∉ D.kStrictBall 4 i := Finset.notMem_erase i _
  have hle : x i + ∑ j ∈ D.kStrictBall 4 i, x j ≤ 1 := by
    rw [← Finset.sum_insert hnot, ← hx_sum]
    exact Finset.sum_le_univ_sum_of_nonneg hx_nn
  exact ⟨i, by linarith⟩

/-- **`ttFree_regular_weighted_CH5` (`L16-T5`):**
    Exact unconditional weighted Eulerian + out-regular TT-free `CH(5)` allowing arbitrary 3- and 4-step shortcuts! -/
theorem ttFree_regular_weighted_CH5 {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 5)
    (httf : ∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) (d : ℝ)
    (hreg : ∀ i : Fin n, (∑ j ∈ D.outNbrs i, x j = d) ∧ (∑ j ∈ D.inNbrs i, x j = d)) :
    ∃ i : Fin n, x i + 5 * d ≤ 1 := by
  have hfree4 : ¬D.hasDirectedCycleLe 4 := D.not_hasDirectedCycleLe_of_le (by omega) hfree
  obtain ⟨i, hi⟩ := dyadic_oai_pow_bound (r := 2) (by omega) hn D (by simpa using hfree4) x hx_nn hx_sum
  have h2 := ttFree_outRegular_kStrictBall2_ge D
    (D.not_hasDirectedCycleLe_of_le (by omega) hfree) httf x hx_nn d (fun j => (hreg j).1) i
  rw [D.kStrictBall_eq_kOutBall hfree4] at hi
  have hdisj : Disjoint (D.inNbrs i) (D.kOutBall 4 i) := D.inNbrs_disjoint_kOutBall hfree i
  have hnot : i ∉ D.inNbrs i ∪ D.kOutBall 4 i := by
    intro hm
    rcases Finset.mem_union.mp hm with hI | hB
    · have := (Finset.mem_filter.mp hI).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
    · exact D.self_not_mem_kOutBall hfree4 i hB
  have hle : ∑ j ∈ insert i (D.inNbrs i ∪ D.kOutBall 4 i), x j ≤ 1 := by
    rw [← hx_sum]; exact Finset.sum_le_univ_sum_of_nonneg hx_nn
  rw [Finset.sum_insert hnot, Finset.sum_union hdisj, (hreg i).2] at hle
  exact ⟨i, by linarith⟩

/-- **`nonpower_oneway_n2_oriented_oai` (`L16-T5`):**
    On any `QFree(3)` digraph `D`, `R_+ = A ∪ (N_2 \ N_2^T)` is oriented and obeys weighted `OAI`. -/
theorem nonpower_oneway_n2_oriented_oai {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (_hfree : ¬D.hasDirectedCycleLe 3)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) :
    let Rp : OrientedDigraph n :=
      { adj := fun u v => D.adj u v || (D.twoStepGap u v && !D.twoStepGap v u)
        irrefl := fun u => by simp [D.irrefl, OrientedDigraph.twoStepGap]
        antisymm := fun u v huv => by
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at huv
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false']
          rcases huv with h1 | ⟨h2, h3⟩
          · refine ⟨D.antisymm u v h1, Or.inl ?_⟩
            simp [OrientedDigraph.twoStepGap, OrientedDigraph.isGap, h1]
          · have hg : D.isGap u v = true := (Bool.and_eq_true _ _ |>.mp h2).1
            have hvu : D.adj v u = false := (D.isGap_eq_true_iff u v |>.mp hg).2.2
            exact ⟨hvu, Or.inl h3⟩ }
    ∃ i : Fin n,
      ∑ j ∈ Rp.outNbrs i, x j ≤
      ∑ k ∈ (Finset.univ.filter fun k : Fin n =>
        k ≠ i ∧ Rp.adj i k = false ∧ ∃ j : Fin n, Rp.adj i j = true ∧ Rp.adj j k = true), x k :=
  weighted_seymour_second_neighborhood hn _ x hx_nn hx_sum

/-- **`weighted_oai_strictSubsetGrowth_neg` (`L02-Thm 4(d)`):**
    10-line weighted `OAI-SSG` corollary of vendored `OAI`: for every finite oriented digraph
    with positive indegree and every `p ∈ Δ_n`, there exists `∅ ≠ S ⊂neq V` with
    `2 * p(O(S)) ≤ p(S) + p(O(O(S)))`. -/
theorem weighted_oai_strictSubsetGrowth_neg {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hpos : ∀ v : Fin n, (D.inNbrs v).Nonempty)
    (p : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      2 * (∑ i ∈ D.kOutImage S, p i) ≤
        (∑ i ∈ S, p i) + ∑ i ∈ D.kOutImage (D.kOutImage S), p i := by
  classical
  by_contra hno; push Not at hno
  let propSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty ∧ S ≠ Finset.univ
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    obtain ⟨u, hu⟩ := hpos ⟨0, by omega⟩
    have : u = ⟨0, by omega⟩ := Subsingleton.elim _ _
    subst this
    have := (Finset.mem_filter.mp hu).2; rw [D.irrefl] at this; cases this
  have hprop_ne : propSets.Nonempty := by
    refine ⟨{⟨0, hn⟩}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, ?_⟩⟩
    intro heq
    have hmem : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, hn⟩} : Finset (Fin n)) := by
      rw [heq]; exact Finset.mem_univ _
    have := Finset.mem_singleton.mp hmem
    simp [Fin.ext_iff] at this
  let gap (S : Finset (Fin n)) : ℝ :=
    2 * (∑ i ∈ D.kOutImage S, p i) - ((∑ i ∈ S, p i) + ∑ i ∈ D.kOutImage (D.kOutImage S), p i)
  have hgap_pos : ∀ S ∈ propSets, 0 < gap S := fun S hS => by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hS).2
    exact sub_pos.mpr (hno S h1 h2)
  obtain ⟨S0, hS0_mem, hS0_min⟩ := Finset.exists_min_image propSets gap hprop_ne
  have heps_pos : 0 < gap S0 := hgap_pos S0 hS0_mem
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * (n : ℝ)) / gap S0)
  have hM_eps : 2 * (n : ℝ) < (M : ℝ) * gap S0 := (div_lt_iff₀ heps_pos).mp hM
  let m (i : Fin n) : ℕ := Nat.floor ((M : ℝ) * p i) + 1
  have hm_pos : ∀ i : Fin n, 0 < m i := fun _ => Nat.succ_pos _
  have hm_lb : ∀ i : Fin n, (M : ℝ) * p i ≤ (m i : ℝ) := fun i => by
    dsimp only [m]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
  have hm_ub : ∀ i : Fin n, (m i : ℝ) ≤ (M : ℝ) * p i + 1 := fun i => by
    dsimp only [m]; push_cast
    have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hp_nn i))
    linarith
  have hm_strict : ∀ S ∈ propSets,
      (∑ i ∈ S, m i) + (∑ i ∈ D.kOutImage (D.kOutImage S), m i) <
      2 * (∑ i ∈ D.kOutImage S, m i) := fun S hS => by
    have hcard_le : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ (n : ℝ) := fun T => by
      have := Finset.card_le_univ T; rw [Fintype.card_fin] at this; exact_mod_cast this
    have hub : ∀ T : Finset (Fin n), (∑ i ∈ T, (m i : ℝ)) ≤ (M : ℝ) * (∑ i ∈ T, p i) + (n : ℝ) :=
      fun T => by
        calc ∑ i ∈ T, (m i : ℝ)
            ≤ ∑ i ∈ T, ((M : ℝ) * p i + 1) := Finset.sum_le_sum fun i _ => hm_ub i
          _ = (M : ℝ) * (∑ i ∈ T, p i) + (T.card : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
          _ ≤ (M : ℝ) * (∑ i ∈ T, p i) + (n : ℝ) := by linarith [hcard_le T]
    have hlb : (M : ℝ) * (∑ i ∈ D.kOutImage S, p i) ≤ ∑ i ∈ D.kOutImage S, (m i : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hm_lb i
    have hg := hS0_min S hS
    dsimp only [gap] at hg hM_eps
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hreal : (∑ i ∈ S, (m i : ℝ)) + (∑ i ∈ D.kOutImage (D.kOutImage S), (m i : ℝ)) <
        2 * (∑ i ∈ D.kOutImage S, (m i : ℝ)) := by
      nlinarith [hub S, hub (D.kOutImage (D.kOutImage S)), hlb]
    rw [← Nat.cast_lt (α := ℝ)]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using hreal
  let V := Σ i : Fin n, Fin (m i)
  let : Nonempty V := ⟨⟨⟨0, hn⟩, ⟨0, hm_pos _⟩⟩⟩
  let r : V → V → Prop := fun a b => D.adj a.1 b.1 = true
  have hori : OAI.SeymourSecondNeighborhood.IsOriented r :=
    ⟨(fun a ha => by dsimp only [r] at ha; rw [D.irrefl] at ha; cases ha),
     (fun h1 h2 => by dsimp only [r] at h1 h2; rw [D.antisymm _ _ h1] at h2; cases h2)⟩
  have hposV : OAI.SeymourSecondNeighborhood.PositiveIndegree r := fun a => by
    obtain ⟨u, hu⟩ := hpos a.1
    exact ⟨⟨u, ⟨0, hm_pos u⟩⟩, (Finset.mem_filter.mp hu).2⟩
  have hgrowth : OAI.SeymourSecondNeighborhood.StrictSubsetGrowth r := by
    intro U hU_ne hU_ne_univ
    let S : Finset (Fin n) := U.image Sigma.fst
    have hImg_eq : ∀ T : Finset (Fin n),
        OAI.SeymourSecondNeighborhood.image r (T.sigma fun i => (Finset.univ : Finset (Fin (m i)))) =
        (D.kOutImage T).sigma fun i => (Finset.univ : Finset (Fin (m i))) := fun T => by
      ext b
      constructor
      · intro hb
        obtain ⟨a, haT, hab⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hb
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          a.1, (Finset.mem_sigma.mp haT).1, hab⟩, Finset.mem_univ _⟩
      · intro hb
        obtain ⟨u, huT, hub⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
        exact OAI.SeymourSecondNeighborhood.mem_image.mpr
          ⟨⟨u, ⟨0, hm_pos u⟩⟩, Finset.mem_sigma.mpr ⟨huT, Finset.mem_univ _⟩, hub⟩
    have hImg_U : OAI.SeymourSecondNeighborhood.image r U =
        (D.kOutImage S).sigma fun i => (Finset.univ : Finset (Fin (m i))) := by
      ext b
      constructor
      · intro hb
        obtain ⟨a, haU, hab⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp hb
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          a.1, Finset.mem_image.mpr ⟨a, haU, rfl⟩, hab⟩, Finset.mem_univ _⟩
      · intro hb
        obtain ⟨u, huS, hub⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
        obtain ⟨a, haU, rfl⟩ := Finset.mem_image.mp huS
        exact OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨a, haU, hub⟩
    by_cases hS_univ : S = Finset.univ
    · have hX_univ : OAI.SeymourSecondNeighborhood.image r U = Finset.univ := by
        rw [hImg_U]; ext b
        simp only [Finset.mem_sigma, Finset.mem_univ, and_true, OrientedDigraph.kOutImage,
          Finset.mem_filter, true_and, hS_univ, iff_true]
        obtain ⟨u, hu⟩ := hpos b.1
        exact ⟨u, (Finset.mem_filter.mp hu).2⟩
      have hUlt : U.card < Fintype.card V := by
        have h := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hU_ne_univ⟩)
        simpa only [Finset.card_univ] using h
      have hYle : (OAI.SeymourSecondNeighborhood.image r
          (OAI.SeymourSecondNeighborhood.image r U)).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      have hX_card : (OAI.SeymourSecondNeighborhood.image r U).card = Fintype.card V := by
        rw [hX_univ, Finset.card_univ]
      omega
    · have hS_mem : S ∈ propSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_ne.image Sigma.fst, hS_univ⟩
      have hU_sub : U ⊆ S.sigma fun i => (Finset.univ : Finset (Fin (m i))) := fun a ha =>
        Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_univ _⟩
      have hsig_card : ∀ T : Finset (Fin n),
          (T.sigma fun i => (Finset.univ : Finset (Fin (m i)))).card = ∑ i ∈ T, m i := fun T => by
        rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun i _ => by simp
      have hU_le : U.card ≤ ∑ i ∈ S, m i := (Finset.card_le_card hU_sub).trans_eq (hsig_card S)
      have hX_eq : (OAI.SeymourSecondNeighborhood.image r U).card = ∑ i ∈ D.kOutImage S, m i := by
        rw [hImg_U, hsig_card]
      have hY_eq : (OAI.SeymourSecondNeighborhood.image r
          (OAI.SeymourSecondNeighborhood.image r U)).card =
          ∑ i ∈ D.kOutImage (D.kOutImage S), m i := by
        rw [hImg_U, hImg_eq, hsig_card]
      have := hm_strict S hS_mem
      omega
  exact OAI.SeymourSecondNeighborhood.Extremal.no_strictSubsetGrowth_of_pruning
    hori hposV (OAI.SeymourSecondNeighborhood.Pruning.pruning r) hgrowth

/-! ### Block C — All-`q` `L02(q)` Fenchel Equivalence, Mutual Information,
          Matrix-Packing Closure, & Structural Lemmas (`L02` Thms 1–4) -/

/-- Concave 1-homogeneous geometric-mean functional `F_q(l, g) = l^(1/(q-1)) (g/(q-2))^((q-2)/(q-1))`. -/
noncomputable def Fq (q : ℕ) (l g : ℝ) : ℝ :=
  l ^ (1 / ((q : ℝ) - 1)) * (g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))

/-- All-scaling linear-game matrix `M_q(t) = (q - 1) A - diag(t^(q-2)) A^T - diag(t⁻¹) G`. -/
noncomputable def l02ScalingMat {n : ℕ} (q : ℕ) (D : OrientedDigraph n) (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((q : ℝ) - 1) • D.adjMat -
    Matrix.diagonal (fun i => t i ^ (q - 2)) * D.adjMat.transpose -
    Matrix.diagonal (fun i => (t i)⁻¹) * D.gapMat

private lemma l02ScalingMat_mulVec_apply {n : ℕ} (q : ℕ) (D : OrientedDigraph n)
    (t p : Fin n → ℝ) (i : Fin n) :
    (l02ScalingMat q D t).mulVec p i =
      ((q : ℝ) - 1) * (∑ j ∈ D.outNbrs i, p j) -
        t i ^ (q - 2) * (∑ j ∈ D.inNbrs i, p j) -
        (t i)⁻¹ * (∑ j ∈ D.gapNbrs i, p j) := by
  have h1 : (D.adjMat.mulVec p) i = ∑ j ∈ D.outNbrs i, p j := by
    simp only [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply,
      OrientedDigraph.outNbrs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have h2 : (D.adjMat.transpose.mulVec p) i = ∑ j ∈ D.inNbrs i, p j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, OrientedDigraph.adjMat,
      Matrix.of_apply, OrientedDigraph.inNbrs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have h3 : (D.gapMat.mulVec p) i = ∑ j ∈ D.gapNbrs i, p j := by
    simp only [Matrix.mulVec, dotProduct, OrientedDigraph.gapMat, Matrix.of_apply,
      OrientedDigraph.isGap_iff_mem_gapNbrs]
    have hsum : ∑ j : Fin n, (if j ∈ D.gapNbrs i then (1 : ℝ) else 0) * p j =
        ∑ j : Fin n, if j ∈ D.gapNbrs i then p j else 0 :=
      Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ D.gapNbrs i <;> simp [hj]
    rw [hsum, ← Finset.sum_filter]; simp
  simp only [l02ScalingMat, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, h1, h2, h3]

private lemma l02_Fq_le_scaling_amgm {q : ℕ} (hq : 3 ≤ q) {l g t : ℝ}
    (hl : 0 ≤ l) (hg : 0 ≤ g) (ht : 0 < t) :
    Fq q l g ≤ (t ^ (q - 2) * l + t⁻¹ * g) / ((q : ℝ) - 1) := by
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  let w : Fin 2 → ℝ := ![1 / ((q : ℝ) - 1), ((q : ℝ) - 2) / ((q : ℝ) - 1)]
  let z : Fin 2 → ℝ := ![t ^ (q - 2) * l, t⁻¹ * g / ((q : ℝ) - 2)]
  have hw_nn : ∀ s ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w s := fun s _ => by
    fin_cases s
    · change 0 ≤ 1 / ((q : ℝ) - 1); positivity
    · change 0 ≤ ((q : ℝ) - 2) / ((q : ℝ) - 1); positivity
  have hw_sum : ∑ s ∈ (Finset.univ : Finset (Fin 2)), w s = 1 := by
    simp [Fin.sum_univ_two, w]; field_simp [ne_of_gt hq1_pos]; ring
  have hz_nn : ∀ s ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z s := fun s _ => by
    fin_cases s
    · change 0 ≤ t ^ (q - 2) * l; positivity
    · change 0 ≤ t⁻¹ * g / ((q : ℝ) - 2); positivity
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, w, z, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hgm
  have hlhs : (t ^ (q - 2) * l) ^ (1 / ((q : ℝ) - 1)) *
      (t⁻¹ * g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) = Fq q l g := by
    unfold Fq
    have heq2 : t⁻¹ * g / ((q : ℝ) - 2) = t⁻¹ * (g / ((q : ℝ) - 2)) := by ring
    rw [heq2, Real.mul_rpow (pow_nonneg (le_of_lt ht) _) hl,
      Real.mul_rpow (inv_nonneg.mpr (le_of_lt ht)) (div_nonneg hg (le_of_lt hq2_pos))]
    have ht_cancel : (t ^ (q - 2)) ^ (1 / ((q : ℝ) - 1)) *
        (t⁻¹) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_natCast t (q - 2), ← Real.rpow_mul (le_of_lt ht),
        Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat,
        Real.inv_rpow (le_of_lt ht),
        show ((q : ℝ) - 2) * (1 / ((q : ℝ) - 1)) = ((q : ℝ) - 2) / ((q : ℝ) - 1) by ring]
      exact mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos ht _))
    calc (t ^ (q - 2)) ^ (1 / ((q : ℝ) - 1)) * l ^ (1 / ((q : ℝ) - 1)) *
          ((t⁻¹) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) *
            (g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)))
        = ((t ^ (q - 2)) ^ (1 / ((q : ℝ) - 1)) * (t⁻¹) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) *
          (l ^ (1 / ((q : ℝ) - 1)) * (g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) := by ring
      _ = l ^ (1 / ((q : ℝ) - 1)) * (g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by
            rw [ht_cancel, one_mul]
  have hrhs : 1 / ((q : ℝ) - 1) * (t ^ (q - 2) * l) +
      ((q : ℝ) - 2) / ((q : ℝ) - 1) * (t⁻¹ * g / ((q : ℝ) - 2)) =
      (t ^ (q - 2) * l + t⁻¹ * g) / ((q : ℝ) - 1) := by
    field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]
  rw [hlhs, hrhs] at hgm; exact hgm

private lemma l02_Fq_pow_iff {q : ℕ} (hq : 3 ≤ q) {d l g : ℝ}
    (hd : 0 ≤ d) (hl : 0 ≤ l) (hg : 0 ≤ g) :
    ((q : ℝ) - 2) ^ (q - 2) * d ^ (q - 1) ≤ l * g ^ (q - 2) ↔ d ≤ Fq q l g := by
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hFq_pow : Fq q l g ^ (q - 1) = l * g ^ (q - 2) / ((q : ℝ) - 2) ^ (q - 2) := by
    unfold Fq
    rw [mul_pow, ← Real.rpow_natCast _ (q - 1), ← Real.rpow_natCast _ (q - 1),
      ← Real.rpow_mul hl, ← Real.rpow_mul (div_nonneg hg (le_of_lt hq2_pos)),
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
      one_div_mul_cancel (ne_of_gt hq1_pos), div_mul_cancel₀ _ (ne_of_gt hq1_pos),
      Real.rpow_one,
      show (q : ℝ) - 2 = ((q - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num,
      Real.rpow_natCast, div_pow]; ring
  have hFq_nn : 0 ≤ Fq q l g := mul_nonneg (Real.rpow_nonneg hl _)
    (Real.rpow_nonneg (div_nonneg hg (le_of_lt hq2_pos)) _)
  have hdiv : ((q : ℝ) - 2) ^ (q - 2) * d ^ (q - 1) ≤ l * g ^ (q - 2) ↔
      d ^ (q - 1) ≤ Fq q l g ^ (q - 1) := by
    rw [hFq_pow, le_div_iff₀ (pow_pos hq2_pos _), mul_comm]
  rw [hdiv]
  constructor
  · intro h; by_contra hlt; push Not at hlt
    exact (not_lt_of_ge h) (pow_lt_pow_left₀ hlt hFq_nn (by omega))
  · intro h; exact pow_le_pow_left₀ hd h (q - 1)

/-- **`l02_allQ_iff_all_scaling_matrix_game` (`L02-Thm 1`):**
    Exact Fenchel / linear-game equivalence between `L02(q)` and `∀ t > 0, v(M_q(t)) ≤ 0`. -/
theorem l02_allQ_iff_all_scaling_matrix_game {n q : ℕ} (hq : 3 ≤ q) (hn : 0 < n)
    (D : OrientedDigraph n) :
    (∀ p : Fin n → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
      ∃ i : Fin n,
        ((q : ℝ) - 2) ^ (q - 2) * (∑ j ∈ D.outNbrs i, p j) ^ (q - 1) ≤
          (∑ j ∈ D.inNbrs i, p j) * (∑ j ∈ D.gapNbrs i, p j) ^ (q - 2)) ↔
    (∀ t : Fin n → ℝ, (∀ i, 0 < t i) →
      ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        ∃ i : Fin n, (l02ScalingMat q D t).mulVec p i ≤ 0) := by
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro hl02 t ht p hp_nn hp_sum
    let pm (m : ℕ) (j : Fin n) : ℝ :=
      (p j + 1 / (((m + 1 : ℕ) : ℝ) * (n : ℝ))) / (1 + 1 / ((m + 1 : ℕ) : ℝ))
    have hex : ∀ m : ℕ, ∃ i : Fin n, (l02ScalingMat q D t).mulVec (pm m) i ≤ 0 := fun m => by
      have hden_pos : 0 < 1 + 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      have hpm_pos : ∀ j : Fin n, 0 < pm m j := fun j =>
        div_pos (add_pos_of_nonneg_of_pos (hp_nn j) (by positivity)) hden_pos
      have hpm_sum : ∑ j : Fin n, pm m j = 1 := by
        simp only [pm, ← Finset.sum_div, Finset.sum_add_distrib, hp_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hnum' : (1 : ℝ) + (n : ℝ) * 1 / (((m + 1 : ℕ) : ℝ) * (n : ℝ)) =
            1 + 1 / ((m + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hn_pos]
        rw [hnum', div_self (ne_of_gt hden_pos)]
      obtain ⟨i, hi⟩ := hl02 (pm m) hpm_pos hpm_sum
      have hd_nn : 0 ≤ ∑ j ∈ D.outNbrs i, pm m j :=
        Finset.sum_nonneg fun j _ => le_of_lt (hpm_pos j)
      have hl_nn : 0 ≤ ∑ j ∈ D.inNbrs i, pm m j :=
        Finset.sum_nonneg fun j _ => le_of_lt (hpm_pos j)
      have hg_nn : 0 ≤ ∑ j ∈ D.gapNbrs i, pm m j :=
        Finset.sum_nonneg fun j _ => le_of_lt (hpm_pos j)
      have hFq := (l02_Fq_pow_iff hq hd_nn hl_nn hg_nn).mp hi
      have hamgm := l02_Fq_le_scaling_amgm hq hl_nn hg_nn (ht i)
      refine ⟨i, ?_⟩
      rw [l02ScalingMat_mulVec_apply]
      have : ((q : ℝ) - 1) * (∑ j ∈ D.outNbrs i, pm m j) ≤
          t i ^ (q - 2) * (∑ j ∈ D.inNbrs i, pm m j) + (t i)⁻¹ * (∑ j ∈ D.gapNbrs i, pm m j) := by
        have hcomb := hFq.trans hamgm
        rwa [le_div_iff₀ hq1_pos, mul_comm] at hcomb
      linarith
    choose f hf using hex
    obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber f
    refine ⟨i, ?_⟩
    by_contra hpos; push Not at hpos
    have hcont : Filter.Tendsto (fun m : ℕ => (l02ScalingMat q D t).mulVec (pm m) i)
        Filter.atTop (nhds ((l02ScalingMat q D t).mulVec p i)) := by
      have hpm_tend : ∀ j : Fin n, Filter.Tendsto (fun m : ℕ => pm m j) Filter.atTop (nhds (p j)) :=
        fun j => by
          have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ))
              Filter.atTop (nhds 0) := by
            simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (n : ℝ)))
              Filter.atTop (nhds 0) := by
            have heq : (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (n : ℝ))) =
                fun m : ℕ => (1 / ((m + 1 : ℕ) : ℝ)) * (1 / (n : ℝ)) := by
              funext m; ring
            rw [heq]; simpa using h1.mul_const (1 / (n : ℝ))
          have hnum : Filter.Tendsto (fun m : ℕ => p j + 1 / (((m + 1 : ℕ) : ℝ) * (n : ℝ)))
              Filter.atTop (nhds (p j)) := by simpa using tendsto_const_nhds.add h2
          have hden : Filter.Tendsto (fun m : ℕ => 1 + 1 / ((m + 1 : ℕ) : ℝ))
              Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.add h1
          simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero
      simp_rw [l02ScalingMat_mulVec_apply]
      exact (((tendsto_finsetSum _ fun j _ => hpm_tend j).const_mul _).sub
        ((tendsto_finsetSum _ fun j _ => hpm_tend j).const_mul _)).sub
        ((tendsto_finsetSum _ fun j _ => hpm_tend j).const_mul _)
    have hev := (hcont.eventually (Ioi_mem_nhds hpos))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    obtain ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.mp hi_inf).exists_gt M
    have hle0 := hf m; rw [hm_mem] at hle0
    linarith [hM m (le_of_lt hm_gt)]
  · intro hgame p hp_pos hp_sum
    have hex : ∀ m : ℕ, ∃ i : Fin n,
        ∑ j ∈ D.outNbrs i, p j ≤
          Fq q (∑ j ∈ D.inNbrs i, p j) (∑ j ∈ D.gapNbrs i, p j) + 1 / ((m + 1 : ℕ) : ℝ) := by
      intro m
      set ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      have hε_pos : 0 < ε := by positivity
      let t (i : Fin n) : ℝ :=
        let l := ∑ j ∈ D.inNbrs i, p j
        let g := ∑ j ∈ D.gapNbrs i, p j
        if 0 < l ∧ 0 < g then (g / (((q : ℝ) - 2) * l)) ^ (1 / ((q : ℝ) - 1))
        else if l = 0 then g / (((q : ℝ) - 1) * ε) + 1
        else min 1 (((q : ℝ) - 1) * ε / (l + 1))
      have ht_pos : ∀ i : Fin n, 0 < t i := fun i => by
        dsimp only [t]
        have hl_nn : 0 ≤ ∑ j ∈ D.inNbrs i, p j := Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j)
        have hg_nn : 0 ≤ ∑ j ∈ D.gapNbrs i, p j := Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j)
        split_ifs with h1 h2
        · exact Real.rpow_pos_of_pos (div_pos h1.2 (mul_pos hq2_pos h1.1)) _
        · positivity
        · exact lt_min one_pos (div_pos (mul_pos hq1_pos hε_pos) (by linarith))
      obtain ⟨i, hi⟩ := hgame t ht_pos p (fun j => le_of_lt (hp_pos j)) hp_sum
      refine ⟨i, ?_⟩
      rw [l02ScalingMat_mulVec_apply] at hi
      set l := ∑ j ∈ D.inNbrs i, p j
      set g := ∑ j ∈ D.gapNbrs i, p j
      have hl_nn : 0 ≤ l := Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j)
      have hg_nn : 0 ≤ g := Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j)
      have hbd : (t i ^ (q - 2) * l + (t i)⁻¹ * g) / ((q : ℝ) - 1) ≤ Fq q l g + ε := by
        dsimp only [t]
        by_cases h1 : 0 < l ∧ 0 < g
        · rw [ite_eq_left h1]
          set c := g / ((q : ℝ) - 2)
          have hc_pos : 0 < c := div_pos h1.2 hq2_pos
          set u := (c / l) ^ (1 / ((q : ℝ) - 1))
          have harg_eq : g / (((q : ℝ) - 2) * l) = c / l := by
            dsimp only [c]; field_simp [ne_of_gt hq2_pos, ne_of_gt h1.1]
          rw [harg_eq]
          have hterm1 : u ^ (q - 2) * l = Fq q l g := by
            unfold Fq
            change u ^ (q - 2) * l = l ^ (1 / ((q : ℝ) - 1)) * c ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))
            rw [← Real.rpow_natCast u (q - 2), ← Real.rpow_mul (div_nonneg (le_of_lt hc_pos) (le_of_lt h1.1)),
              Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat,
              show 1 / ((q : ℝ) - 1) * ((q : ℝ) - 2) = ((q : ℝ) - 2) / ((q : ℝ) - 1) by ring,
              Real.div_rpow (le_of_lt hc_pos) (le_of_lt h1.1)]
            have hl_eq : l / l ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) = l ^ (1 / ((q : ℝ) - 1)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one l]
              rw [← Real.rpow_sub h1.1]; congr 1; field_simp [ne_of_gt hq1_pos]; ring
            calc c ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) / l ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) * l
                = (l / l ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) * c ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by ring
              _ = l ^ (1 / ((q : ℝ) - 1)) * c ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by rw [hl_eq]
          have hterm2 : u⁻¹ * g = ((q : ℝ) - 2) * Fq q l g := by
            unfold Fq
            change u⁻¹ * g = ((q : ℝ) - 2) * (l ^ (1 / ((q : ℝ) - 1)) * c ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)))
            rw [show u⁻¹ = (c / l) ^ (-(1 / ((q : ℝ) - 1))) by
              dsimp only [u]; rw [Real.rpow_neg (div_nonneg (le_of_lt hc_pos) (le_of_lt h1.1))],
              Real.rpow_neg (div_nonneg (le_of_lt hc_pos) (le_of_lt h1.1)),
              Real.div_rpow (le_of_lt hc_pos) (le_of_lt h1.1), inv_div]
            have hg_c : g = ((q : ℝ) - 2) * c := by dsimp only [c]; field_simp [ne_of_gt hq2_pos]
            have hc_eq : c / c ^ (1 / ((q : ℝ) - 1)) = c ^ (((q : ℝ) - 2) / ((q : ℝ) - 1)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one c]
              rw [← Real.rpow_sub hc_pos]; congr 1; field_simp [ne_of_gt hq1_pos]; ring
            calc l ^ (1 / ((q : ℝ) - 1)) / c ^ (1 / ((q : ℝ) - 1)) * g
                = ((q : ℝ) - 2) * (l ^ (1 / ((q : ℝ) - 1)) * (c / c ^ (1 / ((q : ℝ) - 1)))) := by
                    rw [hg_c]; ring
              _ = ((q : ℝ) - 2) * (l ^ (1 / ((q : ℝ) - 1)) * c ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) := by
                    rw [hc_eq]
          rw [hterm1, hterm2]
          have : (Fq q l g + ((q : ℝ) - 2) * Fq q l g) / ((q : ℝ) - 1) = Fq q l g := by
            field_simp [ne_of_gt hq1_pos]; ring
          linarith
        · rw [ite_eq_right h1]
          by_cases h2 : l = 0
          · rw [ite_eq_left h2, h2, mul_zero, zero_add]
            have hFq0 : 0 ≤ Fq q 0 g := mul_nonneg (Real.rpow_nonneg le_rfl _)
              (Real.rpow_nonneg (div_nonneg hg_nn (le_of_lt hq2_pos)) _)
            have ht_p : 0 < g / (((q : ℝ) - 1) * ε) + 1 := by positivity
            have hdiv_le : (g / (((q : ℝ) - 1) * ε) + 1)⁻¹ * g / ((q : ℝ) - 1) ≤ ε := by
              rw [div_le_iff₀ hq1_pos, inv_mul_eq_div, div_le_iff₀ ht_p]
              have hcancel : g / (((q : ℝ) - 1) * ε) * (((q : ℝ) - 1) * ε) = g :=
                div_mul_cancel₀ g (ne_of_gt (mul_pos hq1_pos hε_pos))
              have hpos_prod : 0 < ε * ((q : ℝ) - 1) := mul_pos hε_pos hq1_pos
              nlinarith
            linarith
          · rw [ite_eq_right h2]
            have hg0 : g = 0 := by
              by_contra hgnz
              exact h1 ⟨lt_of_le_of_ne hl_nn (Ne.symm h2), lt_of_le_of_ne hg_nn (Ne.symm hgnz)⟩
            rw [hg0, mul_zero, add_zero]
            have hFq0 : 0 ≤ Fq q l 0 := mul_nonneg (Real.rpow_nonneg hl_nn _)
              (Real.rpow_nonneg (by simp) _)
            set u := min 1 (((q : ℝ) - 1) * ε / (l + 1))
            have hu_pos : 0 < u := lt_min one_pos (div_pos (mul_pos hq1_pos hε_pos) (by linarith))
            have hu_le1 : u ≤ 1 := min_le_left _ _
            have hpow_le : u ^ (q - 2) ≤ u :=
              pow_le_of_le_one (le_of_lt hu_pos) hu_le1 (by omega)
            have hu_bound : u * l ≤ ((q : ℝ) - 1) * ε := by
              have hle : u ≤ ((q : ℝ) - 1) * ε / (l + 1) := min_le_right _ _
              calc u * l ≤ (((q : ℝ) - 1) * ε / (l + 1)) * l :=
                    mul_le_mul_of_nonneg_right hle hl_nn
                _ ≤ (((q : ℝ) - 1) * ε / (l + 1)) * (l + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = ((q : ℝ) - 1) * ε := div_mul_cancel₀ _ (by linarith)
            have hdiv_le : u ^ (q - 2) * l / ((q : ℝ) - 1) ≤ ε := by
              rw [div_le_iff₀ hq1_pos]
              have := mul_le_mul_of_nonneg_right hpow_le hl_nn
              linarith
            linarith
      have hd_le : ∑ j ∈ D.outNbrs i, p j ≤ (t i ^ (q - 2) * l + (t i)⁻¹ * g) / ((q : ℝ) - 1) := by
        rw [le_div_iff₀ hq1_pos]; linarith
      exact hd_le.trans hbd
    choose f hf using hex
    obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber f
    refine ⟨i, (l02_Fq_pow_iff hq
      (Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j))
      (Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j))
      (Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j))).mpr ?_⟩
    by_contra hlt; push Not at hlt
    set δ := (∑ j ∈ D.outNbrs i, p j) - Fq q (∑ j ∈ D.inNbrs i, p j) (∑ j ∈ D.gapNbrs i, p j)
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    obtain ⟨m, hm_mem, hm_gt⟩ := (Set.infinite_coe_iff.mp hi_inf).exists_gt M
    have hle := hf m; rw [hm_mem] at hle
    have hε_lt : 1 / ((m + 1 : ℕ) : ℝ) < δ := by
      have h1 : (M : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M < m + 1)
      have h2 : 1 / δ < ((m + 1 : ℕ) : ℝ) := hM.trans h1
      rw [div_lt_iff₀ hδ_pos] at h2
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]; linarith
    dsimp only [δ] at hε_lt; linarith

/-- **`l02_scaling_game_at_one_eq_weightedCH` (`L02-Thm 1`, Eq. 1.2):**
    At `t ≡ 1`, `M_q(1) = B_q - J = q A + I - J` identically. -/
theorem l02_scaling_game_at_one_eq_weightedCH {n : ℕ} (q : ℕ) (D : OrientedDigraph n) :
    l02ScalingMat q D (fun _ => 1) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat) - Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  simp only [l02ScalingMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_mul, one_pow, inv_one, one_mul, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, D.gapMat_eq i j]
  by_cases h : i = j
  · subst h; simp [D.adjMat_diag]
  · simp [h]; ring

/-- Shannon entropy `-∑ f_j log f_j` on `Fin n` (with Lean's `Real.log 0 = 0`). -/
noncomputable def shannonH {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  -∑ j : Fin n, f j * Real.log (f j)

/-- **`l02_allQ_mutual_information_identity` (`L02-Thm 2`, Eqs. 2.1–2.2):**
    Exact Gibbs channel-entropy identity for all `q ≥ 3`, `p > 0` (`d, l, g > 0`), and `ν`,
    together with its KKT marginal-matching mutual-information corollary. -/
theorem l02_allQ_mutual_information_identity {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hd_pos : ∀ i, 0 < ∑ j ∈ D.outNbrs i, p j)
    (hl_pos : ∀ i, 0 < ∑ j ∈ D.inNbrs i, p j)
    (hg_pos : ∀ i, 0 < ∑ j ∈ D.gapNbrs i, p j)
    (ν : Fin n → ℝ) :
    let d (i : Fin n) := ∑ j ∈ D.outNbrs i, p j
    let l (i : Fin n) := ∑ j ∈ D.inNbrs i, p j
    let g (i : Fin n) := ∑ j ∈ D.gapNbrs i, p j
    let P (i j : Fin n) := D.adjMat i j * p j / d i
    let R (i j : Fin n) := D.adjMat j i * p j / l i
    let Q (i j : Fin n) := D.gapMat i j * p j / g i
    let M (i j : Fin n) := (1 / ((q : ℝ) - 1)) * R i j + (((q : ℝ) - 2) / ((q : ℝ) - 1)) * Q i j
    let r (i : Fin n) := l i * g i ^ (q - 2) / (((q : ℝ) - 2) ^ (q - 2) * d i ^ (q - 1))
    (1 / ((q : ℝ) - 1)) * (∑ i, ν i * Real.log (r i)) =
      (∑ j, (∑ i, ν i * (M i j - P i j)) * Real.log (p j)) +
        ((∑ i, ν i * shannonH (M i)) - (∑ i, ν i * shannonH (P i)) -
          (∑ i, ν i) * Real.log ((q : ℝ) - 1)) ∧
    ((∑ i, ν i = 1) → (∀ j, ∑ i, ν i * (M i j - P i j) = 0) →
      let μ (j : Fin n) := ∑ i, ν i * P i j
      (∀ j, ∑ i, ν i * M i j = μ j) ∧
      (1 / ((q : ℝ) - 1)) * (∑ i, ν i * Real.log (r i)) =
        (∑ i, ν i * shannonH (M i)) - (∑ i, ν i * shannonH (P i)) - Real.log ((q : ℝ) - 1) ∧
      (1 / ((q : ℝ) - 1)) * (∑ i, ν i * Real.log (r i)) =
        (shannonH μ - ∑ i, ν i * shannonH (P i)) -
        (shannonH μ - ∑ i, ν i * shannonH (M i)) - Real.log ((q : ℝ) - 1)) := by
  intro d l g P R Q M r
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  -- General Gibbs entropy lemma: for any `0/1` indicator set `S` with sum `s > 0`,
  -- `shannonH (j ↦ if j ∈ S then p j / s else 0) = log s - ∑ j, (if j ∈ S then p j / s else 0) * log (p j)`.
  have hgibbs : ∀ (S : Finset (Fin n)), 0 < ∑ j ∈ S, p j →
      shannonH (fun j => if j ∈ S then p j / (∑ k ∈ S, p k) else 0) =
        Real.log (∑ k ∈ S, p k) -
          ∑ j : Fin n, (if j ∈ S then p j / (∑ k ∈ S, p k) else 0) * Real.log (p j) := by
    intro S hs_pos
    set s := ∑ k ∈ S, p k
    unfold shannonH
    have hpt : ∀ j : Fin n,
        (if j ∈ S then p j / s else 0) * Real.log (if j ∈ S then p j / s else 0) =
        (if j ∈ S then p j / s else 0) * Real.log (p j) -
        (if j ∈ S then p j / s else 0) * Real.log s := fun j => by
      split_ifs with hj
      · rw [Real.log_div (ne_of_gt (hp_pos j)) (ne_of_gt hs_pos)]; ring
      · simp
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum1 : ∑ j : Fin n, (if j ∈ S then p j / s else 0) = 1 := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
      rw [hf, ← Finset.sum_div, div_self (ne_of_gt hs_pos)]
    rw [hsum1, one_mul]; ring
  have hP_eq : ∀ i j : Fin n, P i j = if j ∈ D.outNbrs i then p j / d i else 0 := fun i j => by
    simp only [P, OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.outNbrs,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> ring
  have hR_eq : ∀ i j : Fin n, R i j = if j ∈ D.inNbrs i then p j / l i else 0 := fun i j => by
    simp only [R, OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.inNbrs,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> ring
  have hQ_eq : ∀ i j : Fin n, Q i j = if j ∈ D.gapNbrs i then p j / g i else 0 := fun i j => by
    simp only [Q, OrientedDigraph.gapMat, Matrix.of_apply, OrientedDigraph.isGap_iff_mem_gapNbrs]
    split_ifs <;> ring
  have hHP : ∀ i : Fin n, shannonH (P i) = Real.log (d i) - ∑ j, P i j * Real.log (p j) := fun i => by
    have h := hgibbs (D.outNbrs i) (hd_pos i)
    have hfun : (fun j => if j ∈ D.outNbrs i then p j / ∑ k ∈ D.outNbrs i, p k else 0) = P i :=
      funext fun j => (hP_eq i j).symm
    have hsum : ∑ j : Fin n,
        (if j ∈ D.outNbrs i then p j / ∑ k ∈ D.outNbrs i, p k else 0) * Real.log (p j) =
        ∑ j : Fin n, P i j * Real.log (p j) :=
      Finset.sum_congr rfl fun j _ => by rw [hP_eq i j]
    rw [hfun, hsum] at h; exact h
  have hHR : ∀ i : Fin n, shannonH (R i) = Real.log (l i) - ∑ j, R i j * Real.log (p j) := fun i => by
    have h := hgibbs (D.inNbrs i) (hl_pos i)
    have hfun : (fun j => if j ∈ D.inNbrs i then p j / ∑ k ∈ D.inNbrs i, p k else 0) = R i :=
      funext fun j => (hR_eq i j).symm
    have hsum : ∑ j : Fin n,
        (if j ∈ D.inNbrs i then p j / ∑ k ∈ D.inNbrs i, p k else 0) * Real.log (p j) =
        ∑ j : Fin n, R i j * Real.log (p j) :=
      Finset.sum_congr rfl fun j _ => by rw [hR_eq i j]
    rw [hfun, hsum] at h; exact h
  have hHQ : ∀ i : Fin n, shannonH (Q i) = Real.log (g i) - ∑ j, Q i j * Real.log (p j) := fun i => by
    have h := hgibbs (D.gapNbrs i) (hg_pos i)
    have hfun : (fun j => if j ∈ D.gapNbrs i then p j / ∑ k ∈ D.gapNbrs i, p k else 0) = Q i :=
      funext fun j => (hQ_eq i j).symm
    have hsum : ∑ j : Fin n,
        (if j ∈ D.gapNbrs i then p j / ∑ k ∈ D.gapNbrs i, p k else 0) * Real.log (p j) =
        ∑ j : Fin n, Q i j * Real.log (p j) :=
      Finset.sum_congr rfl fun j _ => by rw [hQ_eq i j]
    rw [hfun, hsum] at h; exact h
  have hsum_R : ∀ i : Fin n, ∑ j : Fin n, R i j = 1 := fun i => by
    simp_rw [hR_eq i]; rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j => j ∈ D.inNbrs i) = D.inNbrs i := by ext j; simp
    rw [hf, ← Finset.sum_div, div_self (ne_of_gt (hl_pos i))]
  have hsum_Q : ∀ i : Fin n, ∑ j : Fin n, Q i j = 1 := fun i => by
    simp_rw [hQ_eq i]; rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun j => j ∈ D.gapNbrs i) = D.gapNbrs i := by ext j; simp
    rw [hf, ← Finset.sum_div, div_self (ne_of_gt (hg_pos i))]
  -- Mixture entropy chain rule using disjointness of `I_i` and `G_i`.
  have hHM : ∀ i : Fin n, shannonH (M i) =
      Real.log ((q : ℝ) - 1) - (((q : ℝ) - 2) / ((q : ℝ) - 1)) * Real.log ((q : ℝ) - 2) +
      (1 / ((q : ℝ) - 1)) * shannonH (R i) + (((q : ℝ) - 2) / ((q : ℝ) - 1)) * shannonH (Q i) := by
    intro i
    have hdisj_pt : ∀ j : Fin n,
        M i j * Real.log (M i j) =
        (1 / ((q : ℝ) - 1)) * (R i j * Real.log (R i j) - R i j * Real.log ((q : ℝ) - 1)) +
        (((q : ℝ) - 2) / ((q : ℝ) - 1)) *
          (Q i j * Real.log (Q i j) + Q i j * Real.log ((q : ℝ) - 2) -
            Q i j * Real.log ((q : ℝ) - 1)) := fun j => by
      dsimp only [M]; rw [hR_eq i j, hQ_eq i j]
      by_cases hI : j ∈ D.inNbrs i
      · have hG : j ∉ D.gapNbrs i := fun hg => by
          have h1 := (Finset.mem_filter.mp hI).2
          have h2 := (Finset.mem_filter.mp hg).2.2.2
          rw [h1] at h2; cases h2
        simp only [hI, hG, ↓reduceIte, mul_zero, add_zero, zero_mul, sub_zero]
        rw [Real.log_mul (by positivity) (ne_of_gt (div_pos (hp_pos j) (hl_pos i))),
          Real.log_div one_ne_zero (ne_of_gt hq1_pos), Real.log_one]; ring
      · by_cases hG : j ∈ D.gapNbrs i
        · simp only [hI, hG, ↓reduceIte, mul_zero, zero_add, zero_mul, sub_zero]
          rw [Real.log_mul (by positivity) (ne_of_gt (div_pos (hp_pos j) (hg_pos i))),
            Real.log_div (ne_of_gt hq2_pos) (ne_of_gt hq1_pos)]; ring
        · simp [hI, hG]
    unfold shannonH
    simp_rw [hdisj_pt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, hsum_R i, hsum_Q i, one_mul]
    field_simp [ne_of_gt hq1_pos]; ring
  have hpt_id : ∀ i : Fin n,
      (1 / ((q : ℝ) - 1)) * Real.log (r i) =
      (∑ j, (M i j - P i j) * Real.log (p j)) +
        (shannonH (M i) - shannonH (P i) - Real.log ((q : ℝ) - 1)) := by
    intro i
    have hlog_r : Real.log (r i) =
        Real.log (l i) + ((q : ℝ) - 2) * Real.log (g i) -
        ((q : ℝ) - 2) * Real.log ((q : ℝ) - 2) - ((q : ℝ) - 1) * Real.log (d i) := by
      dsimp only [r]
      rw [Real.log_div (ne_of_gt (mul_pos (hl_pos i) (pow_pos (hg_pos i) _)))
          (ne_of_gt (mul_pos (pow_pos hq2_pos _) (pow_pos (hd_pos i) _))),
        Real.log_mul (ne_of_gt (hl_pos i)) (ne_of_gt (pow_pos (hg_pos i) _)),
        Real.log_mul (ne_of_gt (pow_pos hq2_pos _)) (ne_of_gt (pow_pos (hd_pos i) _)),
        Real.log_pow, Real.log_pow, Real.log_pow,
        Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast; ring
    have hsum_MP : ∑ j, (M i j - P i j) * Real.log (p j) =
        (1 / ((q : ℝ) - 1)) * (∑ j, R i j * Real.log (p j)) +
        (((q : ℝ) - 2) / ((q : ℝ) - 1)) * (∑ j, Q i j * Real.log (p j)) -
        (∑ j, P i j * Real.log (p j)) := by
      simp only [M, sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlog_r, hsum_MP, hHM i, hHR i, hHQ i, hHP i]
    field_simp [ne_of_gt hq1_pos]; ring
  have hmain : (1 / ((q : ℝ) - 1)) * (∑ i, ν i * Real.log (r i)) =
      (∑ j, (∑ i, ν i * (M i j - P i j)) * Real.log (p j)) +
        ((∑ i, ν i * shannonH (M i)) - (∑ i, ν i * shannonH (P i)) -
          (∑ i, ν i) * Real.log ((q : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    have h1 : ∑ i : Fin n, 1 / ((q : ℝ) - 1) * (ν i * Real.log (r i)) =
        ∑ i : Fin n, ν i * ((1 / ((q : ℝ) - 1)) * Real.log (r i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    simp_rw [hpt_id, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  refine ⟨hmain, fun hν_sum hkkt => ?_⟩
  intro μ
  have hμ_eq : ∀ j : Fin n, ∑ i, ν i * M i j = μ j := fun j => by
    have h := hkkt j
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h
    dsimp only [μ]; linarith
  have hkkt_zero : ∑ j, (∑ i, ν i * (M i j - P i j)) * Real.log (p j) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hkkt j, zero_mul]
  rw [hkkt_zero, hν_sum, zero_add, one_mul] at hmain
  exact ⟨hμ_eq, hmain, by linarith⟩

/-- **`l02_allQ_matrix_packing_closure` (`L02-Thm 3`):**
    If row-stochastic `T0` and nonnegative `W` (`W 1 = (q - 2) 1`) satisfy `T0 * A ≤ A^T`
    and `W * A ≤ G`, then any stationary distribution `ν` of `(T0 + W) / (q - 1)` obeys
    `∑ ν_i log r_i^(q)(p) ≥ 0` for all `p > 0` with `d > 0`, closing `L02(q)` on `supp(ν)`. -/
theorem l02_allQ_matrix_packing_closure {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (T0 W : Matrix (Fin n) (Fin n) ℝ)
    (hT0_nn : ∀ i j, 0 ≤ T0 i j) (hT0_row : ∀ i, ∑ j, T0 i j = 1)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW_row : ∀ i, ∑ j, W i j = (q : ℝ) - 2)
    (hT0_pack : ∀ i j, (T0 * D.adjMat) i j ≤ D.adjMat.transpose i j)
    (hW_pack : ∀ i j, (W * D.adjMat) i j ≤ D.gapMat i j)
    (ν : Fin n → ℝ) (hν_nn : ∀ i, 0 ≤ ν i)
    (hstat : ∀ j, ∑ i, ν i * ((T0 i j + W i j) / ((q : ℝ) - 1)) = ν j)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hd_pos : ∀ i, 0 < ∑ j ∈ D.outNbrs i, p j) :
    let d (i : Fin n) := ∑ j ∈ D.outNbrs i, p j
    let l (i : Fin n) := ∑ j ∈ D.inNbrs i, p j
    let g (i : Fin n) := ∑ j ∈ D.gapNbrs i, p j
    let r (i : Fin n) := l i * g i ^ (q - 2) / (((q : ℝ) - 2) ^ (q - 2) * d i ^ (q - 1))
    0 ≤ ∑ i, ν i * Real.log (r i) ∧
    (∑ i, ν i = 1 → ∃ i : Fin n, 0 < ν i ∧
      ((q : ℝ) - 2) ^ (q - 2) * d i ^ (q - 1) ≤ l i * g i ^ (q - 2)) := by
  intro d l g r
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  -- Elementary Jensen for `log`: for weights `a_j ≥ 0` summing to `1` and `y_j > 0`,
  -- `∑ a_j log y_j ≤ log (∑ a_j y_j)`.
  have hjensen : ∀ (a y : Fin n → ℝ), (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → (∀ j, 0 < y j) →
      ∑ j, a j * Real.log (y j) ≤ Real.log (∑ j, a j * y j) := by
    intro a y ha_nn ha_sum hy_pos
    have hmean_pos : 0 < ∑ j, a j * y j := by
      by_contra hle; push Not at hle
      have hz : ∀ j : Fin n, a j * y j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (ha_nn k) (le_of_lt (hy_pos k)))).mp
          (le_antisymm hle (Finset.sum_nonneg fun k _ => mul_nonneg (ha_nn k) (le_of_lt (hy_pos k))))
          j (Finset.mem_univ j)
      have ha0 : ∀ j : Fin n, a j = 0 := fun j =>
        (mul_eq_zero.mp (hz j)).resolve_right (ne_of_gt (hy_pos j))
      have : ∑ j, a j = 0 := Finset.sum_eq_zero fun j _ => ha0 j
      linarith
    set c := ∑ j, a j * y j
    have hpt : ∀ j : Fin n, a j * (Real.log (y j) - Real.log c) ≤ a j * (y j / c - 1) := fun j => by
      rw [← Real.log_div (ne_of_gt (hy_pos j)) (ne_of_gt hmean_pos)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hy_pos j) hmean_pos)) (ha_nn j)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt j
    have hlhs : ∑ j : Fin n, a j * (Real.log (y j) - Real.log c) =
        (∑ j : Fin n, a j * Real.log (y j)) - Real.log c := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha_sum, one_mul]
    have hrhs : ∑ j : Fin n, a j * (y j / c - 1) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, ha_sum]
      have hdiv : ∑ j : Fin n, a j * (y j / c) = (∑ j : Fin n, a j * y j) / c := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiv, div_self (ne_of_gt hmean_pos), sub_self]
    linarith [hsum, hlhs, hrhs]
  have hd_eq : ∀ j : Fin n, ∑ k, D.adjMat j k * p k = d j := fun j => by
    simp only [d, OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.outNbrs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  have hl_eq : ∀ i : Fin n, ∑ k, D.adjMat.transpose i k * p k = l i := fun i => by
    simp only [l, Matrix.transpose_apply, OrientedDigraph.adjMat, Matrix.of_apply,
      OrientedDigraph.inNbrs, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  have hg_eq : ∀ i : Fin n, ∑ k, D.gapMat i k * p k = g i := fun i => by
    simp only [g, OrientedDigraph.gapMat, Matrix.of_apply, OrientedDigraph.isGap_iff_mem_gapNbrs]
    have h1 : ∑ k, (if k ∈ D.gapNbrs i then (1 : ℝ) else 0) * p k =
        ∑ k, if k ∈ D.gapNbrs i then p k else 0 :=
      Finset.sum_congr rfl fun k _ => by by_cases hk : k ∈ D.gapNbrs i <;> simp [hk]
    rw [h1, ← Finset.sum_filter]; simp
  have hTd_le_l : ∀ i : Fin n, ∑ j, T0 i j * d j ≤ l i := fun i => by
    calc ∑ j, T0 i j * d j
        = ∑ j, ∑ k, T0 i j * D.adjMat j k * p k :=
            Finset.sum_congr rfl (fun j _ => by
              rw [← hd_eq j, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring)
      _ = ∑ k, (T0 * D.adjMat) i k * p k := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by
              rw [Matrix.mul_apply, Finset.sum_mul]
      _ ≤ ∑ k, D.adjMat.transpose i k * p k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hT0_pack i k) (le_of_lt (hp_pos k))
      _ = l i := hl_eq i
  have hWd_le_g : ∀ i : Fin n, ∑ j, W i j * d j ≤ g i := fun i => by
    calc ∑ j, W i j * d j
        = ∑ j, ∑ k, W i j * D.adjMat j k * p k :=
            Finset.sum_congr rfl (fun j _ => by
              rw [← hd_eq j, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring)
      _ = ∑ k, (W * D.adjMat) i k * p k := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by
              rw [Matrix.mul_apply, Finset.sum_mul]
      _ ≤ ∑ k, D.gapMat i k * p k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hW_pack i k) (le_of_lt (hp_pos k))
      _ = g i := hg_eq i
  have hTd_pos : ∀ i : Fin n, 0 < ∑ j, T0 i j * d j := fun i => by
    by_contra hle; push Not at hle
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hT0_nn i j) (le_of_lt (hd_pos j)))).mp
      (le_antisymm hle (Finset.sum_nonneg fun j _ => mul_nonneg (hT0_nn i j) (le_of_lt (hd_pos j))))
    have h0 : ∑ j, T0 i j = 0 := Finset.sum_eq_zero fun j _ =>
      (mul_eq_zero.mp (hz j (Finset.mem_univ j))).resolve_right (ne_of_gt (hd_pos j))
    linarith [hT0_row i]
  have hWd_pos : ∀ i : Fin n, 0 < ∑ j, W i j * d j := fun i => by
    by_contra hle; push Not at hle
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hW_nn i j) (le_of_lt (hd_pos j)))).mp
      (le_antisymm hle (Finset.sum_nonneg fun j _ => mul_nonneg (hW_nn i j) (le_of_lt (hd_pos j))))
    have h0 : ∑ j, W i j = 0 := Finset.sum_eq_zero fun j _ =>
      (mul_eq_zero.mp (hz j (Finset.mem_univ j))).resolve_right (ne_of_gt (hd_pos j))
    linarith [hW_row i]
  have hl_pos : ∀ i : Fin n, 0 < l i := fun i => lt_of_lt_of_le (hTd_pos i) (hTd_le_l i)
  have hg_pos : ∀ i : Fin n, 0 < g i := fun i => lt_of_lt_of_le (hWd_pos i) (hWd_le_g i)
  have hpt : ∀ i : Fin n,
      ∑ j, (T0 i j + W i j) * Real.log (d j) - ((q : ℝ) - 1) * Real.log (d i) ≤ Real.log (r i) := by
    intro i
    have h1 : ∑ j, T0 i j * Real.log (d j) ≤ Real.log (l i) :=
      (hjensen (T0 i) d (hT0_nn i) (hT0_row i) hd_pos).trans
        (Real.log_le_log (hTd_pos i) (hTd_le_l i))
    have h2' : ∑ j, (W i j / ((q : ℝ) - 2)) * Real.log (d j) ≤
        Real.log (∑ j, (W i j / ((q : ℝ) - 2)) * d j) :=
      hjensen (fun j => W i j / ((q : ℝ) - 2)) d
        (fun j => div_nonneg (hW_nn i j) (le_of_lt hq2_pos))
        (by rw [← Finset.sum_div, hW_row i, div_self (ne_of_gt hq2_pos)]) hd_pos
    have h2_le : ∑ j, (W i j / ((q : ℝ) - 2)) * d j ≤ g i / ((q : ℝ) - 2) := by
      rw [show ∑ j, (W i j / ((q : ℝ) - 2)) * d j = (∑ j, W i j * d j) / ((q : ℝ) - 2) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring]
      exact div_le_div_of_nonneg_right (hWd_le_g i) (le_of_lt hq2_pos)
    have h2_mean_pos : 0 < ∑ j, (W i j / ((q : ℝ) - 2)) * d j := by
      rw [show ∑ j, (W i j / ((q : ℝ) - 2)) * d j = (∑ j, W i j * d j) / ((q : ℝ) - 2) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring]
      exact div_pos (hWd_pos i) hq2_pos
    have h2 : ∑ j, W i j * Real.log (d j) ≤
        ((q : ℝ) - 2) * (Real.log (g i) - Real.log ((q : ℝ) - 2)) := by
      have hm := mul_le_mul_of_nonneg_left
        (h2'.trans (Real.log_le_log h2_mean_pos h2_le)) (le_of_lt hq2_pos)
      rw [Finset.mul_sum, Real.log_div (ne_of_gt (hg_pos i)) (ne_of_gt hq2_pos)] at hm
      have hsimp : ∑ j, ((q : ℝ) - 2) * (W i j / ((q : ℝ) - 2) * Real.log (d j)) =
          ∑ j, W i j * Real.log (d j) :=
        Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt hq2_pos]
      rwa [hsimp] at hm
    have hlog_r : Real.log (r i) =
        Real.log (l i) + ((q : ℝ) - 2) * (Real.log (g i) - Real.log ((q : ℝ) - 2)) -
        ((q : ℝ) - 1) * Real.log (d i) := by
      dsimp only [r]
      rw [Real.log_div (ne_of_gt (mul_pos (hl_pos i) (pow_pos (hg_pos i) _)))
          (ne_of_gt (mul_pos (pow_pos hq2_pos _) (pow_pos (hd_pos i) _))),
        Real.log_mul (ne_of_gt (hl_pos i)) (ne_of_gt (pow_pos (hg_pos i) _)),
        Real.log_mul (ne_of_gt (pow_pos hq2_pos _)) (ne_of_gt (pow_pos (hd_pos i) _)),
        Real.log_pow, Real.log_pow, Real.log_pow,
        Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast; ring
    have hsplit : ∑ j, (T0 i j + W i j) * Real.log (d j) =
        (∑ j, T0 i j * Real.log (d j)) + ∑ j, W i j * Real.log (d j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    linarith
  have hsum_nn : 0 ≤ ∑ i, ν i * Real.log (r i) := by
    have hstat' : ∀ j : Fin n, ∑ i, ν i * (T0 i j + W i j) = ((q : ℝ) - 1) * ν j := fun j => by
      have h : ((q : ℝ) - 1) * (∑ i, ν i * ((T0 i j + W i j) / ((q : ℝ) - 1))) =
          ((q : ℝ) - 1) * ν j := congrArg (((q : ℝ) - 1) * ·) (hstat j)
      rw [Finset.mul_sum] at h
      have hsimp : ∑ i, ((q : ℝ) - 1) * (ν i * ((T0 i j + W i j) / ((q : ℝ) - 1))) =
          ∑ i, ν i * (T0 i j + W i j) :=
        Finset.sum_congr rfl fun i _ => by field_simp [ne_of_gt hq1_pos]
      rwa [hsimp] at h
    have hlow : ∑ i, ν i * (∑ j, (T0 i j + W i j) * Real.log (d j) - ((q : ℝ) - 1) * Real.log (d i)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      have hA : ∑ j, ∑ i, ν i * (T0 i j + W i j) * Real.log (d j) =
          ∑ j, ((q : ℝ) - 1) * ν j * Real.log (d j) :=
        Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hstat' j]
      have hB : ∑ i, ν i * ((q : ℝ) - 1) * Real.log (d i) =
          ∑ i, ((q : ℝ) - 1) * ν i * Real.log (d i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hA, hB, sub_self]
    rw [← hlow]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hν_nn i)
  refine ⟨hsum_nn, fun hν_sum => ?_⟩
  have hex : ∃ i : Fin n, 0 < ν i ∧ 0 ≤ Real.log (r i) := by
    by_contra hall; push Not at hall
    have hlt : ∑ i, ν i * Real.log (r i) < 0 := by
      have hpos_ex : ∃ i0 : Fin n, 0 < ν i0 := by
        by_contra h0; push Not at h0
        have := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => le_antisymm (h0 i) (hν_nn i)
        linarith
      obtain ⟨i0, hi0⟩ := hpos_ex
      calc ∑ i : Fin n, ν i * Real.log (r i)
          < ∑ _i : Fin n, (0 : ℝ) := Finset.sum_lt_sum (fun i _ => by
              by_cases h : 0 < ν i
              · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h) (le_of_lt (hall i h))
              · have : ν i = 0 := le_antisymm (not_lt.mp h) (hν_nn i); simp [this])
              ⟨i0, Finset.mem_univ i0, mul_neg_of_pos_of_neg hi0 (hall i0 hi0)⟩
        _ = 0 := by simp
    linarith
  obtain ⟨i, hi_pos, hi_log⟩ := hex
  have hr_pos : 0 < r i := div_pos (mul_pos (hl_pos i) (pow_pos (hg_pos i) _))
    (mul_pos (pow_pos hq2_pos _) (pow_pos (hd_pos i) _))
  have hr_ge1 : 1 ≤ r i := by
    have := Real.exp_le_exp.mpr hi_log
    rwa [Real.exp_zero, Real.exp_log hr_pos] at this
  exact ⟨i, hi_pos, (one_le_div (mul_pos (pow_pos hq2_pos _) (pow_pos (hd_pos i) _))).mp hr_ge1⟩

/-- **`subkernel_kl_nonneg` (`L02-Thm 4(a)`):**
    For any nonnegative subkernel `0 ≤ W ≤ A` with `d^W = W p > 0`, `l = A^T p > 0`,
    and stationary distribution `π` of `P^W_{ij} = W_{ij} p_j / d^W_i`,
    `0 ≤ ∑ π_i log(l_i / d^W_i)`. -/
theorem subkernel_kl_nonneg {n : ℕ} (D : OrientedDigraph n)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hW_le : ∀ i j, W i j ≤ D.adjMat i j)
    (p : Fin n → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hdW_pos : ∀ i, 0 < ∑ j, W i j * p j)
    (hl_pos : ∀ i, 0 < ∑ j ∈ D.inNbrs i, p j)
    (π : Fin n → ℝ) (hπ_nn : ∀ i, 0 ≤ π i)
    (hstat : ∀ j, ∑ i, π i * (W i j * p j / (∑ k, W i k * p k)) = π j) :
    0 ≤ ∑ i, π i * Real.log ((∑ j ∈ D.inNbrs i, p j) / (∑ j, W i j * p j)) := by
  let dW (i : Fin n) : ℝ := ∑ j, W i j * p j
  let l (i : Fin n) : ℝ := ∑ j ∈ D.inNbrs i, p j
  let mf (i j : Fin n) : ℝ := π i * (W i j * p j / dW i)
  let mb (i j : Fin n) : ℝ := π j * (D.adjMat i j * p i / l j)
  have hsum_mf_row : ∀ i : Fin n, ∑ j, mf i j = π i := fun i => by
    dsimp only [mf, dW]
    rw [← Finset.mul_sum, ← Finset.sum_div, div_self (ne_of_gt (hdW_pos i)), mul_one]
  have hsum_mf_col : ∀ j : Fin n, ∑ i, mf i j = π j := hstat
  have hsum_mb_col : ∀ j : Fin n, ∑ i, mb i j = π j := fun j => by
    dsimp only [mb, l]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have hnum : ∑ i, D.adjMat i j * p i = ∑ i ∈ D.inNbrs j, p i := by
      simp only [OrientedDigraph.adjMat, Matrix.of_apply, OrientedDigraph.inNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hnum, div_self (ne_of_gt (hl_pos j)), mul_one]
  have hmf_nn : ∀ i j, 0 ≤ mf i j := fun i j =>
    mul_nonneg (hπ_nn i) (div_nonneg (mul_nonneg (hW_nn i j) (le_of_lt (hp_pos j)))
      (le_of_lt (hdW_pos i)))
  have hmb_nn : ∀ i j, 0 ≤ mb i j := fun i j =>
    mul_nonneg (hπ_nn j) (div_nonneg (mul_nonneg (D.adjMat_nonneg i j) (le_of_lt (hp_pos i)))
      (le_of_lt (hl_pos j)))
  have hpt : ∀ i j : Fin n,
      mf i j - mb i j ≤ mf i j * (Real.log (π i / p i) - Real.log (dW i) +
        (Real.log (l j) - Real.log (π j / p j))) := by
    intro i j
    by_cases h0 : mf i j = 0
    · rw [h0, zero_sub, zero_mul]; linarith [hmb_nn i j]
    · have hmf_pos : 0 < mf i j := lt_of_le_of_ne (hmf_nn i j) (Ne.symm h0)
      have hπi_pos : 0 < π i := by
        by_contra hle; push Not at hle
        have : π i = 0 := le_antisymm hle (hπ_nn i)
        simp [mf, this] at h0
      have hWij_pos : 0 < W i j := by
        by_contra hle; push Not at hle
        have : W i j = 0 := le_antisymm hle (hW_nn i j)
        simp [mf, this] at h0
      have hA_pos : 0 < D.adjMat i j := lt_of_lt_of_le hWij_pos (hW_le i j)
      have hA_eq1 : D.adjMat i j = 1 := by
        dsimp only [OrientedDigraph.adjMat, Matrix.of_apply] at hA_pos ⊢
        split_ifs with h
        · rfl
        · rw [ite_eq_right h] at hA_pos; linarith
      have hW_le1 : W i j ≤ 1 := (hW_le i j).trans_eq hA_eq1
      have hπj_pos : 0 < π j := by
        rw [← hstat j]
        exact lt_of_lt_of_le hmf_pos (Finset.single_le_sum (fun k _ => hmf_nn k j) (Finset.mem_univ i))
      have hmb_pos : 0 < mb i j := by
        dsimp only [mb]; rw [hA_eq1, one_mul]
        exact mul_pos hπj_pos (div_pos (hp_pos i) (hl_pos j))
      have hkl : mf i j - mb i j ≤ mf i j * Real.log (mf i j / mb i j) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmb_pos hmf_pos)
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hmf_pos)
        have hinv : Real.log (mb i j / mf i j) = -Real.log (mf i j / mb i j) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv] at hm
        have hs : mf i j * (mb i j / mf i j - 1) = mb i j - mf i j := by
          field_simp [ne_of_gt hmf_pos]
        linarith
      have hratio : mf i j / mb i j = W i j * (((π i / p i) / dW i) * (l j / (π j / p j))) := by
        dsimp only [mf, mb]; rw [hA_eq1, one_mul]
        field_simp [ne_of_gt (hp_pos i), ne_of_gt (hp_pos j),
          ne_of_gt hπj_pos, ne_of_gt (hdW_pos i), ne_of_gt (hl_pos j)]
      have hlog_eq : Real.log (mf i j / mb i j) = Real.log (W i j) +
          (Real.log (π i / p i) - Real.log (dW i) + (Real.log (l j) - Real.log (π j / p j))) := by
        rw [hratio, Real.log_mul (ne_of_gt hWij_pos)
            (ne_of_gt (mul_pos (div_pos (div_pos hπi_pos (hp_pos i)) (hdW_pos i))
              (div_pos (hl_pos j) (div_pos hπj_pos (hp_pos j))))),
          Real.log_mul (ne_of_gt (div_pos (div_pos hπi_pos (hp_pos i)) (hdW_pos i)))
            (ne_of_gt (div_pos (hl_pos j) (div_pos hπj_pos (hp_pos j)))),
          Real.log_div (ne_of_gt (div_pos hπi_pos (hp_pos i))) (ne_of_gt (hdW_pos i)),
          Real.log_div (ne_of_gt (hl_pos j)) (ne_of_gt (div_pos hπj_pos (hp_pos j)))]
      have hlogW_np : Real.log (W i j) ≤ 0 := Real.log_nonpos (le_of_lt hWij_pos) hW_le1
      have hmulW : mf i j * Real.log (W i j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmf_pos) hlogW_np
      rw [hlog_eq, mul_add] at hkl
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  have hlhs : ∑ i, ∑ j, (mf i j - mb i j) = 0 := by
    simp_rw [Finset.sum_sub_distrib, hsum_mf_row]
    rw [Finset.sum_comm (f := mb)]
    simp_rw [hsum_mb_col, sub_self]
  have hrhs : ∑ i, ∑ j, mf i j * (Real.log (π i / p i) - Real.log (dW i) +
      (Real.log (l j) - Real.log (π j / p j))) =
      ∑ i, π i * Real.log (l i / dW i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_mf_row]
    rw [Finset.sum_comm (f := fun i j => mf i j * (Real.log (l j) - Real.log (π j / p j)))]
    simp_rw [← Finset.sum_mul, hsum_mf_col]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Real.log_div (ne_of_gt (hl_pos i)) (ne_of_gt (hdW_pos i))]; ring
  rw [hlhs, hrhs] at hsum; exact hsum

/-- Weighted `L02(q)` counterexample predicate. -/
def L02CE (q n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  0 < n ∧ ¬D.hasDirectedCycleLe q ∧ (∀ i : Fin n, 0 < p i) ∧
  (∀ i : Fin n, Fq q (∑ j ∈ D.inNbrs i, p j) (∑ j ∈ D.gapNbrs i, p j) <
    ∑ j ∈ D.outNbrs i, p j)

/-- Vertex-minimal weighted `L02(q)` counterexample. -/
def MinimalL02CE (q n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  L02CE q n D p ∧
  ∀ (m : ℕ), m < n → ∀ (D' : OrientedDigraph m) (p' : Fin m → ℝ), ¬L02CE q m D' p'

/-- **`minimal_l02_ce_exists_inNbr_witness` (`L02-Thm 4(b)`):**
    On any vertex-minimal `L02(q)` counterexample (`q ≥ 3`), every vertex `v` admits an
    in-neighbor `u ∈ I_v` satisfying `0 < d_u - F_q(l_u, g_u) ≤ p_v`. -/
theorem minimal_l02_ce_exists_inNbr_witness {n q : ℕ} (hq : 3 ≤ q)
    {D : OrientedDigraph n} {p : Fin n → ℝ} (hMin : MinimalL02CE q n D p) (v : Fin n) :
    ∃ u ∈ D.inNbrs v,
      0 < (∑ j ∈ D.outNbrs u, p j) - Fq q (∑ j ∈ D.inNbrs u, p j) (∑ j ∈ D.gapNbrs u, p j) ∧
      (∑ j ∈ D.outNbrs u, p j) - Fq q (∑ j ∈ D.inNbrs u, p j) (∑ j ∈ D.gapNbrs u, p j) ≤ p v := by
  classical
  obtain ⟨hn, hfree, hp_pos, hce⟩ := hMin.1
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hn_ge2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have h0 := hce ⟨0, by omega⟩
    have hO : D.outNbrs ⟨0, by omega⟩ = ∅ := by
      ext j; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have : j = ⟨0, by omega⟩ := Subsingleton.elim _ _; subst this; rw [D.irrefl]; decide
    have hI : D.inNbrs ⟨0, by omega⟩ = ∅ := by
      ext j; simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have : j = ⟨0, by omega⟩ := Subsingleton.elim _ _; subst this; rw [D.irrefl]; decide
    have hG : D.gapNbrs ⟨0, by omega⟩ = ∅ := by
      ext j; simp only [OrientedDigraph.gapNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have : j = ⟨0, by omega⟩ := Subsingleton.elim _ _; subst this; simp
    simp only [hO, hI, hG, Finset.sum_empty] at h0
    simp only [Fq, zero_div, Real.zero_rpow (ne_of_gt (div_pos one_pos hq1_pos)), zero_mul] at h0
    linarith
  let S : Finset (Fin n) := Finset.univ.erase v
  have hS_card : S.card = n - 1 := by simp [S]
  let e : Fin (n - 1) ≃ {u : Fin n // u ∈ S} :=
    (finCongr hS_card.symm).trans S.equivFin.symm
  let D' : OrientedDigraph (n - 1) :=
    { adj := fun a b => D.adj (e a).1 (e b).1
      irrefl := fun a => D.irrefl _
      antisymm := fun a b hab => D.antisymm _ _ hab }
  let p' : Fin (n - 1) → ℝ := fun a => p (e a).1
  have hD'_free : ¬D'.hasDirectedCycleLe q := by
    intro ⟨t, h1, h2, a, ha⟩
    have hproj : ∀ (s : ℕ) (x y : Fin (n - 1)), D'.hasWalk s x y → D.hasWalk s (e x).1 (e y).1 := by
      intro s; induction s with
      | zero => intro x y h; change x = y at h; subst h; rfl
      | succ s ih => intro x y ⟨w, hxw, hwy⟩; exact ⟨(e w).1, hxw, ih w y hwy⟩
    exact hfree ⟨t, h1, h2, (e a).1, hproj t a a ha⟩
  have hnot : ¬L02CE q (n - 1) D' p' := hMin.2 (n - 1) (by omega) D' p'
  have hex : ∃ a : Fin (n - 1),
      ∑ b ∈ D'.outNbrs a, p' b ≤ Fq q (∑ b ∈ D'.inNbrs a, p' b) (∑ b ∈ D'.gapNbrs a, p' b) := by
    by_contra hall; push Not at hall
    exact hnot ⟨by omega, hD'_free, fun a => hp_pos _, hall⟩
  obtain ⟨a, ha⟩ := hex
  set u := (e a).1
  have huv_ne : u ≠ v := (Finset.mem_erase.mp (e a).2).1
  have hsum_eq : ∀ (f : Fin n → Bool),
      ∑ b ∈ Finset.univ.filter (fun b : Fin (n - 1) => f (e b).1 = true), p' b =
      ∑ j ∈ (Finset.univ.filter fun j : Fin n => f j = true).erase v, p j := fun f =>
    Finset.sum_bij (fun b _ => (e b).1)
      (fun b hb => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (e b).2).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
      (fun j hj => by
        have hjS : j ∈ S := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
        refine ⟨e.symm ⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
        · simp)
      (fun _ _ => rfl)
  have hO_eq : ∑ b ∈ D'.outNbrs a, p' b = ∑ j ∈ (D.outNbrs u).erase v, p j :=
    hsum_eq (fun j => D.adj u j)
  have hI_eq : ∑ b ∈ D'.inNbrs a, p' b = ∑ j ∈ (D.inNbrs u).erase v, p j :=
    hsum_eq (fun j => D.adj j u)
  have hG_eq : ∑ b ∈ D'.gapNbrs a, p' b = ∑ j ∈ (D.gapNbrs u).erase v, p j := by
    refine Finset.sum_bij (fun b _ => (e b).1)
      (fun b hb => by
        have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hb).2
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (e b).2).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq => h1 (e.injective (Subtype.ext heq)), h2, h3⟩⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
      (fun j hj => by
        obtain ⟨hjv, hjG⟩ := Finset.mem_erase.mp hj
        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hjG).2
        have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hjv, Finset.mem_univ _⟩
        refine ⟨e.symm ⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
        · intro heq; exact h1 (by have := congrArg (fun x => (e x).1) heq; simpa using this)
        · dsimp only [D']; simpa only [Equiv.apply_symm_apply] using h2
        · dsimp only [D']; simpa only [Equiv.apply_symm_apply] using h3
        · simp)
      (fun _ _ => rfl)
  rw [hO_eq, hI_eq, hG_eq] at ha
  have hFq_mono : ∀ {l1 l2 g1 g2 : ℝ}, 0 ≤ l1 → l1 ≤ l2 → 0 ≤ g1 → g1 ≤ g2 →
      Fq q l1 g1 ≤ Fq q l2 g2 := fun hl1 hll hg1 hgg =>
    mul_le_mul
      (Real.rpow_le_rpow hl1 hll (div_nonneg zero_le_one (le_of_lt hq1_pos)))
      (Real.rpow_le_rpow (div_nonneg hg1 (le_of_lt hq2_pos))
        (div_le_div_of_nonneg_right hgg (le_of_lt hq2_pos))
        (div_nonneg (le_of_lt hq2_pos) (le_of_lt hq1_pos)))
      (Real.rpow_nonneg (div_nonneg hg1 (le_of_lt hq2_pos)) _)
      (Real.rpow_nonneg (hl1.trans hll) _)
  have hI_le : ∑ j ∈ (D.inNbrs u).erase v, p j ≤ ∑ j ∈ D.inNbrs u, p j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => le_of_lt (hp_pos j)
  have hG_le : ∑ j ∈ (D.gapNbrs u).erase v, p j ≤ ∑ j ∈ D.gapNbrs u, p j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => le_of_lt (hp_pos j)
  have hFq_le := hFq_mono (Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j)) hI_le
    (Finset.sum_nonneg fun j _ => le_of_lt (hp_pos j)) hG_le
  have hv_in_O : v ∈ D.outNbrs u := by
    by_contra hnotO
    have heq : (D.outNbrs u).erase v = D.outNbrs u := Finset.erase_eq_of_notMem hnotO
    rw [heq] at ha; linarith [hce u]
  have hO_split : ∑ j ∈ D.outNbrs u, p j = p v + ∑ j ∈ (D.outNbrs u).erase v, p j :=
    (Finset.add_sum_erase (D.outNbrs u) p hv_in_O).symm
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hv_in_O).2⟩,
    sub_pos.mpr (hce u), by linarith [ha, hFq_le, hO_split]⟩

/-- **`skew_adjugate_congruence_mod_q` (`L02-Thm 4(c)`):**
    Exact mod-`q` skew-adjugate congruence for all `q ≥ 2` and `n ≥ 2`:
    `((A^T - A) * adj(I - J + q A))_{i, k} ≡ (d^-_i - d^+_i) - (n - 1)(A_{k, i} - A_{i, k}) (mod q)`. -/
theorem skew_adjugate_congruence_mod_q {n q : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (D : OrientedDigraph n) (i k : Fin n) :
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if D.adj a b = true then 1 else 0
    let J : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun _ _ => 1
    let K : Matrix (Fin n) (Fin n) ℤ := 1 - J + (q : ℤ) • A
    ((A.transpose - A) * K.adjugate) i k ≡
      ((D.inDeg i : ℤ) - (D.outDeg i : ℤ)) - ((n : ℤ) - 1) * (A k i - A i k) [ZMOD (q : ℤ)] := by
  intro A J K
  let JZ : Matrix (Fin n) (Fin n) ℤ := J
  let C : Matrix (Fin n) (Fin n) ℤ := JZ - ((n : ℤ) - 1) • (1 : Matrix (Fin n) (Fin n) ℤ)
  have hJJ : JZ * JZ = (n : ℤ) • JZ := by
    ext a b; simp [JZ, J, Matrix.mul_apply]
  have hmul_C : (1 - JZ) * C = (1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [C]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, hJJ]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, JZ, J,
      Matrix.of_apply]; ring
  have hC_mul : C * (1 - JZ) = (1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    dsimp only [C]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, hJJ]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, JZ, J,
      Matrix.of_apply]; ring
  have hdet_1subJ : ((1 : Matrix (Fin n) (Fin n) ℤ) - JZ).det = 1 - (n : ℤ) := by
    let U : Matrix (Fin n) (Fin 1) ℤ := Matrix.of fun _ _ => (-1 : ℤ)
    let V : Matrix (Fin 1) (Fin n) ℤ := Matrix.of fun _ _ => (1 : ℤ)
    have hUV : (1 : Matrix (Fin n) (Fin n) ℤ) - JZ = 1 + U * V := by
      ext a b; simp [U, V, JZ, J, Matrix.mul_apply, sub_eq_add_neg]
    rw [hUV, Matrix.det_one_add_mul_comm]
    simp [Matrix.det_unique, U, V, Matrix.mul_apply, sub_eq_add_neg]
  have hadj_1subJ : ((1 : Matrix (Fin n) (Fin n) ℤ) - JZ).adjugate = C := by
    have h1 : (1 - JZ) * (1 - JZ).adjugate = (1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      rw [Matrix.mul_adjugate, hdet_1subJ]
    have h2 : (1 - (n : ℤ)) • (1 - JZ).adjugate = (1 - (n : ℤ)) • C := by
      calc (1 - (n : ℤ)) • (1 - JZ).adjugate
          = ((1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) * (1 - JZ).adjugate := by
              rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (C * (1 - JZ)) * (1 - JZ).adjugate := by rw [← hC_mul]
        _ = C * ((1 - JZ) * (1 - JZ).adjugate) := Matrix.mul_assoc _ _ _
        _ = C * ((1 - (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by rw [h1]
        _ = (1 - (n : ℤ)) • C := by rw [Matrix.mul_smul, Matrix.mul_one]
    ext a b
    have hab := congrFun (congrFun h2 a) b
    simp only [Matrix.smul_apply, smul_eq_mul] at hab
    exact Int.eq_of_mul_eq_mul_left (by omega : (1 : ℤ) - (n : ℤ) ≠ 0) hab
  have : NeZero q := ⟨by omega⟩
  let f : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hK_map : f.mapMatrix K = f.mapMatrix (1 - JZ) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, K, JZ, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul]
    have hqz : f (q : ℤ) = 0 := by show ((q : ℤ) : ZMod q) = 0; simp
    rw [hqz, zero_mul, add_zero]
  have hadj_map : f.mapMatrix K.adjugate = f.mapMatrix C := by
    rw [f.map_adjugate K, hK_map, ← f.map_adjugate (1 - JZ), hadj_1subJ]
  have hprod_map : f.mapMatrix ((A.transpose - A) * K.adjugate) =
      f.mapMatrix ((A.transpose - A) * C) := by
    rw [map_mul, hadj_map, ← map_mul]
  have hentry : (((A.transpose - A) * K.adjugate) i k : ZMod q) =
      (((A.transpose - A) * C) i k : ZMod q) := by
    simpa [f] using congrFun (congrFun hprod_map i) k
  have hC_eval : ((A.transpose - A) * C) i k =
      ((D.inDeg i : ℤ) - (D.outDeg i : ℤ)) - ((n : ℤ) - 1) * (A k i - A i k) := by
    have hin : ∑ j : Fin n, A j i = (D.inDeg i : ℤ) := by
      simp only [A, Matrix.of_apply, OrientedDigraph.inDeg, OrientedDigraph.inNbrs,
        Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hout : ∑ j : Fin n, A i j = (D.outDeg i : ℤ) := by
      simp only [A, Matrix.of_apply, OrientedDigraph.outDeg, OrientedDigraph.outNbrs,
        Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply, C, JZ, J,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hin, hout]
    ring
  rw [← hC_eval]
  exact (ZMod.intCast_eq_intCast_iff _ _ q).mp hentry

/-- **`l16_outside_cut_arc_deletion_monotone` (`L02-Thm 4(e)`):**
    Deleting any subset of arcs whose tails all lie in `S` from a triangle-free digraph `D`
    shrinks `X(v) = I(v) ∪ N_2(v) ∪ N_2^T(v)` monotonically at every vertex `v ∉ S`. -/
theorem l16_outside_cut_arc_deletion_monotone {n : ℕ}
    (D D' : OrientedDigraph n) (hfree : ¬D.hasDirectedTriangle)
    (S : Finset (Fin n))
    (hsub : ∀ x y : Fin n, D'.adj x y = true → D.adj x y = true)
    (hkeep : ∀ v : Fin n, v ∉ S → ∀ y : Fin n, D.adj v y = true → D'.adj v y = true)
    (v : Fin n) (hv : v ∉ S) :
    D'.inNbrs v ∪ (D'.strictSecondOutNbrs v ∪ D'.secondInNbrs v) ⊆
      D.inNbrs v ∪ (D.strictSecondOutNbrs v ∪ D.secondInNbrs v) ∧
    ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) →
      (∑ j ∈ D'.inNbrs v, p j) +
        (∑ j ∈ D'.strictSecondOutNbrs v ∪ D'.secondInNbrs v, p j) -
        2 * (∑ j ∈ D'.outNbrs v, p j) ≤
      (∑ j ∈ D.inNbrs v, p j) +
        (∑ j ∈ D.strictSecondOutNbrs v ∪ D.secondInNbrs v, p j) -
        2 * (∑ j ∈ D.outNbrs v, p j) := by
  have hXsub : D'.inNbrs v ∪ (D'.strictSecondOutNbrs v ∪ D'.secondInNbrs v) ⊆
      D.inNbrs v ∪ (D.strictSecondOutNbrs v ∪ D.secondInNbrs v) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hI | hN
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, hsub w v (Finset.mem_filter.mp hI).2⟩)
    · rcases Finset.mem_union.mp hN with hN2 | hN2T
      · obtain ⟨hne, hno, u, hvu, huw⟩ := (Finset.mem_filter.mp hN2).2
        have hvuD := hsub v u hvu
        have huwD := hsub u w huw
        have hnoD : D.adj v w = false := Bool.eq_false_iff.mpr fun h => by
          have := hkeep v hv w h; rw [this] at hno; cases hno
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne, hnoD, u, hvuD, huwD⟩))
      · obtain ⟨hne, _, u, huO, hux⟩ := (Finset.mem_filter.mp hN2T).2
        have hwuD := hsub w u (Finset.mem_filter.mp huO).2
        have huvD := hsub u v hux
        by_cases hwv : D.adj w v = true
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne,
              fun hmem => hwv (Finset.mem_filter.mp hmem).2,
              u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hwuD⟩, huvD⟩))
  refine ⟨hXsub, fun p hp_nn => ?_⟩
  have hO_eq : D'.outNbrs v = D.outNbrs v := by
    ext y; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hsub v y, hkeep v hv y⟩
  have hdisj : ∀ (E : OrientedDigraph n), ¬E.hasDirectedTriangle →
      Disjoint (E.inNbrs v) (E.strictSecondOutNbrs v ∪ E.secondInNbrs v) := fun E htf =>
    Finset.disjoint_left.mpr fun w hI hN => by
      have hwv : E.adj w v = true := (Finset.mem_filter.mp hI).2
      rcases Finset.mem_union.mp hN with hN2 | hN2T
      · obtain ⟨_, _, u, hvu, huw⟩ := (Finset.mem_filter.mp hN2).2
        exact htf ⟨v, u, w, hvu, huw, hwv⟩
      · exact (Finset.mem_filter.mp hN2T).2.2.1 hI
  have hfree' : ¬D'.hasDirectedTriangle := fun ⟨a, b, c, h1, h2, h3⟩ =>
    hfree ⟨a, b, c, hsub a b h1, hsub b c h2, hsub c a h3⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hXsub fun j _ _ => hp_nn j
  rw [Finset.sum_union (hdisj D' hfree'), Finset.sum_union (hdisj D hfree)] at hle
  rw [hO_eq]; linarith

/-! ### Block D — All-`q` `L16` Structural Theorems (`L16-T1`–`T3`) &
          Carbon's Complement-Minimality Law (`Eq. 3.3`) -/

/-- **`allQ_shortcutFree_kl_shell_product` (`L16-T1`):**
    For `k ≥ 2`, every shortcut-free `QFree(k)` digraph satisfies the multi-step KL
    shell-product inequality for all `t ≥ 0` and `α ∈ [0, 1]`, unconditionally closing
    `OAI(k)`, `O_rev^(k+1)`, `PB(k)`, and `L16-sym(k+1)`. -/
theorem allQ_shortcutFree_kl_shell_product {n k : ℕ} (hk : 2 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k)
    (hnsf : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ k → ∀ u v : Fin n, D.hasWalk a u v → ¬D.hasWalk b u v)
    (x : Fin n → ℝ) (hx_pos : ∀ i, 0 < x i)
    (hd_pos : ∀ i, 0 < ∑ j ∈ D.outNbrs i, x j)
    (hl_pos : ∀ i, 0 < ∑ j ∈ D.inNbrs i, x j)
    (π : Fin n → ℝ) (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (hstat : ∀ j : Fin n,
      ∑ i ∈ D.inNbrs j, π i * (x j / ∑ c ∈ D.outNbrs i, x c) = π j)
    (t α : ℝ) (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let d (i : Fin n) := ∑ j ∈ D.outNbrs i, x j
    let l (i : Fin n) := ∑ j ∈ D.inNbrs i, x j
    let s (r : ℕ) (i : Fin n) := ∑ j ∈ D.distOutShell r i, x j
    let sRev (r : ℕ) (i : Fin n) := ∑ j ∈ D.distInShell r i, x j
    (∃ i : Fin n,
      1 ≤ (l i / d i) ^ t *
        ∏ r ∈ Finset.Icc 2 k, ((s r i / d i) ^ α * (sRev r i / d i) ^ (1 - α))) ∧
    (∃ i : Fin n, (k : ℝ) * d i ≤ ∑ j ∈ D.kStrictBall k i, x j) ∧
    (∃ i : Fin n, ((k : ℝ) - 1) * d i ≤ ∑ r ∈ Finset.Icc 2 k, sRev r i) ∧
    (∃ i : Fin n, (k : ℝ) * d i ≤ l i + ∑ r ∈ Finset.Icc 2 k, sRev r i) := by
  intro d l s sRev
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if D.adj i j = true then x j / d i else 0
  have hP_nn : ∀ i j : Fin n, 0 ≤ P i j := fun i j => by
    dsimp only [P, Matrix.of_apply]; split_ifs
    · exact div_nonneg (le_of_lt (hx_pos j)) (le_of_lt (hd_pos i))
    · norm_num
  have hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 1 := fun i => by
    simp only [P, Matrix.of_apply, ← Finset.sum_filter]
    show (∑ j ∈ D.outNbrs i, x j / d i) = 1
    rw [← Finset.sum_div, div_self (ne_of_gt (hd_pos i))]
  have hP_stat : ∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j := fun j => by
    have : ∑ i : Fin n, π i * P i j =
        ∑ i ∈ D.inNbrs j, π i * (x j / d i) := by
      simp only [P, Matrix.of_apply, mul_ite, mul_zero, ← Finset.sum_filter]; rfl
    rw [this]; exact hstat j
  have hPm_nn : ∀ (m : ℕ) (i j : Fin n), 0 ≤ (P ^ m) i j := fun m => by
    induction m with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
        intro i j; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ => mul_nonneg (hP_nn i w) (ih w j)
  have hPm_row : ∀ (m : ℕ) (i : Fin n), ∑ j : Fin n, (P ^ m) i j = 1 := fun m => by
    induction m with
    | zero => intro i; simp [pow_zero, Matrix.one_apply]
    | succ m ih =>
        intro i; rw [pow_succ']
        calc ∑ j, ∑ w, P i w * (P ^ m) w j
            = ∑ w, P i w * ∑ j, (P ^ m) w j := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
          _ = 1 := by simp_rw [ih, mul_one, hP_row]
  have hPm_stat : ∀ (m : ℕ) (j : Fin n), ∑ i : Fin n, π i * (P ^ m) i j = π j := fun m => by
    induction m with
    | zero => intro j; simp [pow_zero, Matrix.one_apply]
    | succ m ih =>
        intro j; rw [pow_succ]
        calc ∑ i, π i * ∑ w, (P ^ m) i w * P w j
            = ∑ w, (∑ i, π i * (P ^ m) i w) * P w j := by
                simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
          _ = π j := by simp_rw [ih]; exact hP_stat j
  have hPm_walk : ∀ (m : ℕ) (i j : Fin n), 0 < (P ^ m) i j → D.hasWalk m i j := fun m => by
    induction m with
    | zero =>
        intro i j h; rw [pow_zero, Matrix.one_apply] at h
        by_cases hij : i = j
        · exact hij
        · rw [ite_eq_right hij] at h; linarith
    | succ m ih =>
        intro i j h; rw [pow_succ', Matrix.mul_apply] at h
        have hex : ∃ w : Fin n, 0 < P i w * (P ^ m) w j := by
          by_contra hall; push Not at hall
          exact absurd (Finset.sum_nonpos fun w _ => hall w) (not_le_of_gt h)
        obtain ⟨w, hw⟩ := hex
        have h1 : 0 < P i w := by
          by_contra hle; push Not at hle
          have := le_antisymm hle (hP_nn i w); rw [this, zero_mul] at hw; linarith
        have h2 : 0 < (P ^ m) w j := by
          by_contra hle; push Not at hle
          have := le_antisymm hle (hPm_nn m w j); rw [this, mul_zero] at hw; linarith
        have hadj : D.adj i w = true := by
          dsimp only [P, Matrix.of_apply] at h1
          by_contra hf; rw [ite_eq_right hf] at h1; linarith
        exact ⟨w, hadj, ih w j h2⟩
  -- Forward & backward shell inclusions along length-`m` walks (`1 ≤ m ≤ k - 1`).
  have hfwd_sub : ∀ (m : ℕ), 1 ≤ m → m ≤ k - 1 → ∀ i j : Fin n, D.hasWalk m i j →
      D.outNbrs j ⊆ D.distOutShell (m + 1) i := by
    intro m hm1 hmk i j hij w hw
    have hw_walk : D.hasWalk (m + 1) i w :=
      D.hasWalk_trans hij ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, (D.distStratum_eq_true_iff _ _ _).mpr
      ⟨hw_walk, fun a ha hwa => ?_⟩⟩
    cases a with
    | zero =>
        change i = w at hwa; subst hwa
        exact hfree ⟨m + 1, by omega, by omega, i, hw_walk⟩
    | succ a' =>
        exact hnsf (a' + 1) (m + 1) (by omega) ha (by omega) i w hwa hw_walk
  have hbwd_sub : ∀ (m : ℕ), 1 ≤ m → m ≤ k - 1 → ∀ i j : Fin n, D.hasWalk m i j →
      D.inNbrs i ⊆ D.distInShell (m + 1) j := by
    intro m hm1 hmk i j hij a ha
    have ha_walk : D.hasWalk (m + 1) a j := by
      have h1 : D.hasWalk 1 a i := ⟨i, (Finset.mem_filter.mp ha).2, rfl⟩
      have := D.hasWalk_trans h1 hij
      rwa [Nat.add_comm] at this
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, (D.distStratum_eq_true_iff _ _ _).mpr
      ⟨ha_walk, fun b hb hba => ?_⟩⟩
    cases b with
    | zero =>
        change a = j at hba; subst hba
        exact hfree ⟨m + 1, by omega, by omega, a, ha_walk⟩
    | succ b' =>
        exact hnsf (b' + 1) (m + 1) (by omega) hb (by omega) a j hba ha_walk
  have hPm_pos_ex : ∀ (m : ℕ) (i : Fin n), ∃ j : Fin n, 0 < (P ^ m) i j := fun m i => by
    by_contra hall; push Not at hall
    have := Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => hall j
    linarith [hPm_row m i]
  have hs_pos : ∀ r ∈ Finset.Icc 2 k, ∀ i : Fin n, 0 < s r i := fun r hr i => by
    obtain ⟨hr2, hrk⟩ := Finset.mem_Icc.mp hr
    obtain ⟨j, hj⟩ := hPm_pos_ex (r - 1) i
    have hsub := hfwd_sub (r - 1) (by omega) (by omega) i j (hPm_walk (r - 1) i j hj)
    have hr_eq : r - 1 + 1 = r := by omega
    rw [hr_eq] at hsub
    exact lt_of_lt_of_le (hd_pos j) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun w _ _ => le_of_lt (hx_pos w))
  have hsRev_pos : ∀ r ∈ Finset.Icc 2 k, ∀ j : Fin n, 0 < sRev r j := fun r hr j => by
    obtain ⟨hr2, hrk⟩ := Finset.mem_Icc.mp hr
    have hex_i : ∃ i : Fin n, 0 < (P ^ (r - 1)) i j := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin n, π i * (P ^ (r - 1)) i j ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hπ_pos i)) (hall i)
      linarith [hPm_stat (r - 1) j, hπ_pos j]
    obtain ⟨i, hi⟩ := hex_i
    have hsub := hbwd_sub (r - 1) (by omega) (by omega) i j (hPm_walk (r - 1) i j hi)
    have hr_eq : r - 1 + 1 = r := by omega
    rw [hr_eq] at hsub
    exact lt_of_lt_of_le (hl_pos i) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun w _ _ => le_of_lt (hx_pos w))
  -- (I) `0 ≤ ∑ π_i log (l_i / d_i)`.
  have hI : 0 ≤ ∑ i : Fin n, π i * Real.log (l i / d i) :=
    kl_entropy_in_over_out_nonneg D x hx_pos hd_pos hl_pos π hπ_pos hstat
  -- (II)_r `0 ≤ ∑ π_i log (s_r i / d_i)` for `r ∈ Icc 2 k`.
  have hII : ∀ r ∈ Finset.Icc 2 k, 0 ≤ ∑ i : Fin n, π i * Real.log (s r i / d i) := fun r hr => by
    obtain ⟨hr2, hrk⟩ := Finset.mem_Icc.mp hr
    have hineq : ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (d j) ≤
        ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (s r i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        by_cases h0 : (P ^ (r - 1)) i j = 0
        · simp [h0]
        · have hp : 0 < (P ^ (r - 1)) i j := lt_of_le_of_ne (hPm_nn (r - 1) i j) (Ne.symm h0)
          have hsub := hfwd_sub (r - 1) (by omega) (by omega) i j (hPm_walk (r - 1) i j hp)
          rw [show r - 1 + 1 = r by omega] at hsub
          have hle : d j ≤ s r i := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun w _ _ => le_of_lt (hx_pos w)
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (hd_pos j) hle)
            (mul_nonneg (le_of_lt (hπ_pos i)) (le_of_lt hp))
    have hlhs : ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (d j) =
        ∑ j, π j * Real.log (d j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hPm_stat (r - 1) j]
    have hrhs : ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (s r i) =
        ∑ i, π i * Real.log (s r i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, hPm_row, mul_one]
    rw [hlhs, hrhs] at hineq
    have hsplit : ∑ i, π i * Real.log (s r i / d i) =
        (∑ i, π i * Real.log (s r i)) - (∑ i, π i * Real.log (d i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.log_div (ne_of_gt (hs_pos r hr i)) (ne_of_gt (hd_pos i))]; ring
    linarith
  -- (III)_r `0 ≤ ∑ π_j log (sRev_r j / l_j)` for `r ∈ Icc 2 k`.
  have hIII : ∀ r ∈ Finset.Icc 2 k, 0 ≤ ∑ j : Fin n, π j * Real.log (sRev r j / l j) := fun r hr => by
    obtain ⟨hr2, hrk⟩ := Finset.mem_Icc.mp hr
    have hineq : ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (l i) ≤
        ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (sRev r j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        by_cases h0 : (P ^ (r - 1)) i j = 0
        · simp [h0]
        · have hp : 0 < (P ^ (r - 1)) i j := lt_of_le_of_ne (hPm_nn (r - 1) i j) (Ne.symm h0)
          have hsub := hbwd_sub (r - 1) (by omega) (by omega) i j (hPm_walk (r - 1) i j hp)
          rw [show r - 1 + 1 = r by omega] at hsub
          have hle : l i ≤ sRev r j := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun w _ _ => le_of_lt (hx_pos w)
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (hl_pos i) hle)
            (mul_nonneg (le_of_lt (hπ_pos i)) (le_of_lt hp))
    have hlhs : ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (l i) =
        ∑ i, π i * Real.log (l i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, hPm_row, mul_one]
    have hrhs : ∑ i, ∑ j, (π i * (P ^ (r - 1)) i j) * Real.log (sRev r j) =
        ∑ j, π j * Real.log (sRev r j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hPm_stat (r - 1) j]
    rw [hlhs, hrhs] at hineq
    have hsplit : ∑ j, π j * Real.log (sRev r j / l j) =
        (∑ j, π j * Real.log (sRev r j)) - (∑ j, π j * Real.log (l j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Real.log_div (ne_of_gt (hsRev_pos r hr j)) (ne_of_gt (hl_pos j))]; ring
    linarith
  -- Master helper: for any `t' ≥ 0, α' ∈ [0, 1]`, some `i` satisfies the log-product inequality.
  have hmaster : ∀ (t' α' : ℝ), 0 ≤ t' → 0 ≤ α' → α' ≤ 1 →
      ∃ i : Fin n,
        1 ≤ (l i / d i) ^ t' *
          ∏ r ∈ Finset.Icc 2 k, ((s r i / d i) ^ α' * (sRev r i / d i) ^ (1 - α')) := by
    intro t' α' ht' hα'0 hα'1
    have hlog_sum : 0 ≤ ∑ i : Fin n, π i *
        (t' * Real.log (l i / d i) +
          ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
            (1 - α') * Real.log (sRev r i / d i))) := by
      have heq : ∑ i : Fin n, π i *
          (t' * Real.log (l i / d i) +
            ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
              (1 - α') * Real.log (sRev r i / d i))) =
          (t' + (1 - α') * ((Finset.Icc 2 k).card : ℝ)) * (∑ i, π i * Real.log (l i / d i)) +
          α' * (∑ r ∈ Finset.Icc 2 k, ∑ i, π i * Real.log (s r i / d i)) +
          (1 - α') * (∑ r ∈ Finset.Icc 2 k, ∑ i, π i * Real.log (sRev r i / l i)) := by
        have hstep : ∀ i : Fin n,
            ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
              (1 - α') * Real.log (sRev r i / d i)) =
            (1 - α') * ((Finset.Icc 2 k).card : ℝ) * Real.log (l i / d i) +
            ∑ r ∈ Finset.Icc 2 k, α' * Real.log (s r i / d i) +
            ∑ r ∈ Finset.Icc 2 k, (1 - α') * Real.log (sRev r i / l i) := fun i => by
          have hpt_r : ∀ r ∈ Finset.Icc 2 k,
              Real.log (sRev r i / d i) = Real.log (sRev r i / l i) + Real.log (l i / d i) :=
            fun r hr => by
              rw [← Real.log_mul (ne_of_gt (div_pos (hsRev_pos r hr i) (hl_pos i)))
                (ne_of_gt (div_pos (hl_pos i) (hd_pos i))),
                div_mul_div_cancel₀ (ne_of_gt (hl_pos i))]
          calc ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
                  (1 - α') * Real.log (sRev r i / d i))
              = ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
                  (1 - α') * Real.log (sRev r i / l i) + (1 - α') * Real.log (l i / d i)) :=
                  Finset.sum_congr rfl fun r hr => by rw [hpt_r r hr]; ring
            _ = (∑ r ∈ Finset.Icc 2 k, α' * Real.log (s r i / d i)) +
                (∑ r ∈ Finset.Icc 2 k, (1 - α') * Real.log (sRev r i / l i)) +
                (Finset.Icc 2 k).card * ((1 - α') * Real.log (l i / d i)) := by
                  simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            _ = _ := by ring
        have hswap1 : ∑ i : Fin n, ∑ r ∈ Finset.Icc 2 k, π i * (α' * Real.log (s r i / d i)) =
            α' * ∑ r ∈ Finset.Icc 2 k, ∑ i : Fin n, π i * Real.log (s r i / d i) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have hswap2 : ∑ i : Fin n, ∑ r ∈ Finset.Icc 2 k, π i * ((1 - α') * Real.log (sRev r i / l i)) =
            (1 - α') * ∑ r ∈ Finset.Icc 2 k, ∑ i : Fin n, π i * Real.log (sRev r i / l i) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have h1 : (∑ i : Fin n, π i * (t' * Real.log (l i / d i))) +
            (∑ i : Fin n, π i * ((1 - α') * ((Finset.Icc 2 k).card : ℝ) * Real.log (l i / d i))) =
            (t' + (1 - α') * ((Finset.Icc 2 k).card : ℝ)) * ∑ i : Fin n, π i * Real.log (l i / d i) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hpt_add : ∀ i : Fin n,
            π i * (t' * Real.log (l i / d i) +
              ((1 - α') * ((Finset.Icc 2 k).card : ℝ) * Real.log (l i / d i) +
                ∑ r ∈ Finset.Icc 2 k, α' * Real.log (s r i / d i) +
                ∑ r ∈ Finset.Icc 2 k, (1 - α') * Real.log (sRev r i / l i))) =
            (π i * (t' * Real.log (l i / d i)) +
              π i * ((1 - α') * ((Finset.Icc 2 k).card : ℝ) * Real.log (l i / d i))) +
              (∑ r ∈ Finset.Icc 2 k, π i * (α' * Real.log (s r i / d i))) +
              (∑ r ∈ Finset.Icc 2 k, π i * ((1 - α') * Real.log (sRev r i / l i))) := fun i => by
          simp_rw [← Finset.mul_sum]; ring
        have hfinal :
            ∑ i : Fin n, π i * (t' * Real.log (l i / d i) +
              ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
                (1 - α') * Real.log (sRev r i / d i))) =
            ((∑ i : Fin n, π i * (t' * Real.log (l i / d i))) +
              (∑ i : Fin n, π i * ((1 - α') * ((Finset.Icc 2 k).card : ℝ) * Real.log (l i / d i)))) +
              (∑ i : Fin n, ∑ r ∈ Finset.Icc 2 k, π i * (α' * Real.log (s r i / d i))) +
              (∑ i : Fin n, ∑ r ∈ Finset.Icc 2 k, π i * ((1 - α') * Real.log (sRev r i / l i))) := by
          trans ∑ i : Fin n, ((π i * (t' * Real.log (l i / d i)) +
              π i * ((1 - α') * ((Finset.Icc 2 k).card : ℝ) * Real.log (l i / d i))) +
              (∑ r ∈ Finset.Icc 2 k, π i * (α' * Real.log (s r i / d i))) +
              (∑ r ∈ Finset.Icc 2 k, π i * ((1 - α') * Real.log (sRev r i / l i))))
          · exact Finset.sum_congr rfl fun i _ => by rw [hstep i, hpt_add i]
          · simp_rw [Finset.sum_add_distrib]
        rw [hfinal, h1, hswap1, hswap2]
      rw [heq]
      have hS2 : 0 ≤ ∑ r ∈ Finset.Icc 2 k, ∑ i, π i * Real.log (s r i / d i) :=
        Finset.sum_nonneg hII
      have hS3 : 0 ≤ ∑ r ∈ Finset.Icc 2 k, ∑ i, π i * Real.log (sRev r i / l i) :=
        Finset.sum_nonneg hIII
      have hc2 : 0 ≤ 1 - α' := by linarith
      have hc1 : 0 ≤ t' + (1 - α') * ((Finset.Icc 2 k).card : ℝ) := by positivity
      exact add_nonneg (add_nonneg (mul_nonneg hc1 hI) (mul_nonneg hα'0 hS2)) (mul_nonneg hc2 hS3)
    have hex : ∃ i : Fin n, 0 ≤ t' * Real.log (l i / d i) +
        ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
          (1 - α') * Real.log (sRev r i / d i)) := by
      by_contra hall; push Not at hall
      have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hπ_sum; linarith
      obtain ⟨i0, hi0⟩ := hne_univ
      have hlt : ∑ i : Fin n, π i * (t' * Real.log (l i / d i) +
          ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
            (1 - α') * Real.log (sRev r i / d i))) < 0 := by
        calc ∑ i : Fin n, π i * (t' * Real.log (l i / d i) +
              ∑ r ∈ Finset.Icc 2 k, (α' * Real.log (s r i / d i) +
                (1 - α') * Real.log (sRev r i / d i)))
            < ∑ _i : Fin n, (0 : ℝ) := Finset.sum_lt_sum
                (fun i _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hπ_pos i)) (le_of_lt (hall i)))
                ⟨i0, hi0, mul_neg_of_pos_of_neg (hπ_pos i0) (hall i0)⟩
          _ = 0 := by simp
      linarith
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hexp := Real.exp_le_exp.mpr hi
    rw [Real.exp_zero, Real.exp_add, Real.exp_sum] at hexp
    have hl_exp : Real.exp (t' * Real.log (l i / d i)) = (l i / d i) ^ t' := by
      rw [Real.rpow_def_of_pos (div_pos (hl_pos i) (hd_pos i)), mul_comm]
    have hr_exp : ∏ r ∈ Finset.Icc 2 k,
        Real.exp (α' * Real.log (s r i / d i) + (1 - α') * Real.log (sRev r i / d i)) =
        ∏ r ∈ Finset.Icc 2 k, ((s r i / d i) ^ α' * (sRev r i / d i) ^ (1 - α')) :=
      Finset.prod_congr rfl fun r hr => by
        rw [Real.exp_add,
          Real.rpow_def_of_pos (div_pos (hs_pos r hr i) (hd_pos i)),
          Real.rpow_def_of_pos (div_pos (hsRev_pos r hr i) (hd_pos i)),
          mul_comm _ α', mul_comm _ (1 - α')]
    rw [hl_exp, hr_exp] at hexp; exact hexp
  have hcard_Icc : (Finset.Icc 2 k).card = k - 1 := by simp [Nat.card_Icc]
  have hamgm_sum_ge : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (di : ℝ), S.Nonempty → 0 < di →
      (∀ r ∈ S, 0 ≤ f r) → 1 ≤ ∏ r ∈ S, (f r / di) →
      (S.card : ℝ) * di ≤ ∑ r ∈ S, f r := by
    intro S f di hSne hdi hf_nn hprod
    have hc_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSne
    have hg_nn : ∀ r ∈ S, 0 ≤ f r / di := fun r hr => div_nonneg (hf_nn r hr) (le_of_lt hdi)
    have hgm := Real.geom_mean_le_arith_mean_weighted S (fun _ => 1 / (S.card : ℝ))
      (fun r => f r / di) (fun _ _ => by positivity) (by simp [ne_of_gt hc_pos]) hg_nn
    rw [Real.finsetProd_rpow S (fun r => f r / di) hg_nn, ← Finset.mul_sum] at hgm
    have h1 : 1 ≤ (∏ r ∈ S, f r / di) ^ (1 / (S.card : ℝ)) :=
      Real.one_le_rpow hprod (by positivity)
    have h2 : 1 ≤ (1 / (S.card : ℝ)) * ∑ r ∈ S, f r / di := h1.trans hgm
    rw [← Finset.sum_div, one_div_mul_eq_div, one_le_div hc_pos, le_div_iff₀ hdi] at h2
    exact h2
  have hIcc_ne : (Finset.Icc 2 k).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  refine ⟨hmaster t α ht hα0 hα1, ?_, ?_, ?_⟩
  · -- (1) `OAI(k)`: `t = 0, α = 1`.
    obtain ⟨i, hi⟩ := hmaster 0 1 le_rfl zero_le_one le_rfl
    simp only [Real.rpow_zero, one_mul, Real.rpow_one, sub_self, mul_one] at hi
    have hge1 := hamgm_sum_ge (Finset.Icc 2 k) (fun r => s r i) (d i) hIcc_ne (hd_pos i)
      (fun r hr => le_of_lt (hs_pos r hr i)) hi
    rw [hcard_Icc, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hge1
    -- Pairwise disjointness of `D.outNbrs i` and `D.distOutShell r i` inside `D.kStrictBall k i`.
    have hpw : Set.PairwiseDisjoint (↑(insert 1 (Finset.Icc 2 k)) : Set ℕ)
        (fun r => D.distOutShell r i) := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
      have ⟨hw1, hmin1⟩ := (D.distStratum_eq_true_iff r₁ i j).mp (Finset.mem_filter.mp hj1).2
      have ⟨hw2, hmin2⟩ := (D.distStratum_eq_true_iff r₂ i j).mp (Finset.mem_filter.mp hj2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hmin2 r₁ hlt hw1
      · exact hmin1 r₂ hgt hw2
    have hsub : (insert 1 (Finset.Icc 2 k)).biUnion (fun r => D.distOutShell r i) ⊆
        D.kStrictBall k i := by
      intro j hj
      obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.mp hj
      have ⟨hw, _⟩ := (D.distStratum_eq_true_iff r i j).mp (Finset.mem_filter.mp hjr).2
      rw [D.kStrictBall_eq_kOutBall hfree]
      have hr_bd : 1 ≤ r ∧ r ≤ k := by
        rcases Finset.mem_insert.mp hr with rfl | hI
        · exact ⟨le_rfl, by omega⟩
        · have := Finset.mem_Icc.mp hI; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (D.cumBall_eq_true_iff k i j).mpr ⟨r, hr_bd.1, hr_bd.2, hw⟩⟩
    have hsum_ball : d i + ∑ r ∈ Finset.Icc 2 k, s r i ≤ ∑ j ∈ D.kStrictBall k i, x j := by
      have h1_eq : D.distOutShell 1 i = D.outNbrs i := by
        ext j; simp [OrientedDigraph.distOutShell, OrientedDigraph.outNbrs, D.distStratum_one_eq_adj]
      have hsum_u := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => le_of_lt (hx_pos j)
      rw [Finset.sum_biUnion hpw,
        Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 k), h1_eq] at hsum_u
      exact hsum_u
    exact ⟨i, by linarith⟩
  · -- (2) `O_rev^(k+1)`: `t = 0, α = 0`.
    obtain ⟨i, hi⟩ := hmaster 0 0 le_rfl le_rfl zero_le_one
    simp only [Real.rpow_zero, one_mul, sub_zero, Real.rpow_one] at hi
    have hge1 := hamgm_sum_ge (Finset.Icc 2 k) (fun r => sRev r i) (d i) hIcc_ne (hd_pos i)
      (fun r hr => le_of_lt (hsRev_pos r hr i)) hi
    rw [hcard_Icc, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hge1
    exact ⟨i, hge1⟩
  · -- (3) `PB(k)`: `t = 1, α = 0`.
    obtain ⟨i, hi⟩ := hmaster 1 0 zero_le_one le_rfl zero_le_one
    simp only [Real.rpow_one, Real.rpow_zero, one_mul, sub_zero] at hi
    let S_all := insert 1 (Finset.Icc 2 k)
    let g : ℕ → ℝ := fun r => if r = 1 then l i else sRev r i
    have hprod_eq : (l i / d i) * ∏ r ∈ Finset.Icc 2 k, (sRev r i / d i) =
        ∏ r ∈ S_all, (g r / d i) := by
      rw [Finset.prod_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 k)]
      simp only [g, ↓reduceIte]; congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have : r ≠ 1 := by have := (Finset.mem_Icc.mp hr).1; omega
      simp [this]
    have hg_nn : ∀ r ∈ S_all, 0 ≤ g r := fun r hr => by
      dsimp only [g]; split_ifs with h1
      · exact le_of_lt (hl_pos i)
      · exact le_of_lt (hsRev_pos r ((Finset.mem_insert.mp hr).resolve_left h1) i)
    rw [hprod_eq] at hi
    have hge1 := hamgm_sum_ge S_all g (d i) ⟨1, Finset.mem_insert_self _ _⟩ (hd_pos i) hg_nn hi
    have hS_card : (S_all.card : ℝ) = (k : ℝ) := by
      have : S_all.card = k := by
        rw [Finset.card_insert_of_notMem (by simp : (1 : ℕ) ∉ Finset.Icc 2 k), hcard_Icc]; omega
      exact_mod_cast this
    have hsum_eq : ∑ r ∈ S_all, g r = l i + ∑ r ∈ Finset.Icc 2 k, sRev r i := by
      rw [Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 k)]
      simp only [g, ↓reduceIte]; congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have : r ≠ 1 := by have := (Finset.mem_Icc.mp hr).1; omega
      simp [this]
    rw [hS_card, hsum_eq] at hge1
    exact ⟨i, hge1⟩

/-- **`allQ_symmetric_skew_envelope_identity` (`L16-T2`):**
    Exact all-`q` bilateral-equalizer identity for any `M = (q - 2) A - R + t (A - A^T)`:
    `(2 t + q - 2) pᵀ U x = (p - x)ᵀ E_R^(q) (p - x) + pᵀ (R - Rᵀ) x`,
    and its symmetric specialization `R = Rᵀ`. -/
theorem allQ_symmetric_skew_envelope_identity {n q : ℕ} (_hq : 3 ≤ q)
    (D : OrientedDigraph n) (R : Matrix (Fin n) (Fin n) ℝ) (t δ : ℝ)
    (p x : Fin n → ℝ)
    (hx_sum : ∑ i, x i = 1) (hp_sum : ∑ i, p i = 1)
    (hx_eq : (((q : ℝ) - 2) • D.adjMat - R + t • (D.adjMat - D.adjMat.transpose)).mulVec x =
      fun _ => δ)
    (hp_eq : (((q : ℝ) - 2) • D.adjMat - R + t • (D.adjMat - D.adjMat.transpose)).transpose.mulVec p =
      fun _ => δ) :
    let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose
    let ER : Matrix (Fin n) (Fin n) ℝ :=
      (((q : ℝ) - 2) / 2) • (D.adjMat + D.adjMat.transpose) - (1 / 2 : ℝ) • (R + R.transpose)
    (2 * t + (q : ℝ) - 2) * dotProduct p (U.mulVec x) =
      dotProduct (p - x) (ER.mulVec (p - x)) + dotProduct p ((R - R.transpose).mulVec x) ∧
    (R = R.transpose →
      2 * (2 * t + (q : ℝ) - 2) * dotProduct p (U.mulVec x) =
        -dotProduct (p - x) ((((q : ℝ) - 2) • ((1 : Matrix (Fin n) (Fin n) ℝ) + D.gapMat) +
          (2 : ℝ) • R).mulVec (p - x))) := by
  intro U ER
  let M : Matrix (Fin n) (Fin n) ℝ := ((q : ℝ) - 2) • D.adjMat - R + t • U
  let Ω : Matrix (Fin n) (Fin n) ℝ := (t + ((q : ℝ) - 2) / 2) • U - (1 / 2 : ℝ) • (R - R.transpose)
  have hM_eq : M = ER + Ω := by
    ext i j
    simp only [M, ER, Ω, U, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]; ring
  have hER_sym : ER.transpose = ER := by
    ext i j
    simp only [ER, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hΩ_skew : Ω.transpose = -Ω := by
    ext i j
    simp only [Ω, U, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  have hskew_quad : ∀ v : Fin n → ℝ, dotProduct v (Ω.mulVec v) = 0 := fun v => by
    have h1 : dotProduct v (Ω.mulVec v) = dotProduct (Ω.transpose.mulVec v) v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hΩ_skew, Matrix.neg_mulVec, neg_dotProduct] at h1
    rw [dotProduct_comm] at h1
    have h2 : dotProduct (Ω.mulVec v) v = 0 := by linarith
    rwa [dotProduct_comm] at h2
  have hxERx : dotProduct x (ER.mulVec x) = δ := by
    have h := congrArg (dotProduct x) hx_eq
    change dotProduct x (M.mulVec x) = dotProduct x (fun _ => δ) at h
    rw [hM_eq, Matrix.add_mulVec, dotProduct_add, hskew_quad x, add_zero] at h
    have hδ : dotProduct x (fun _ => δ) = δ := by
      simp only [dotProduct, ← Finset.sum_mul, hx_sum, one_mul]
    linarith
  have hpERp : dotProduct p (ER.mulVec p) = δ := by
    have h := congrArg (dotProduct p) hp_eq
    change dotProduct p (M.transpose.mulVec p) = dotProduct p (fun _ => δ) at h
    rw [hM_eq, Matrix.transpose_add, hER_sym, hΩ_skew, Matrix.add_mulVec, Matrix.neg_mulVec,
      dotProduct_add, dotProduct_neg, hskew_quad p, neg_zero, add_zero] at h
    have hδ : dotProduct p (fun _ => δ) = δ := by
      simp only [dotProduct, ← Finset.sum_mul, hp_sum, one_mul]
    linarith
  have hpERx : dotProduct p (ER.mulVec x) + dotProduct p (Ω.mulVec x) = δ := by
    have h := congrArg (dotProduct p) hx_eq
    change dotProduct p (M.mulVec x) = dotProduct p (fun _ => δ) at h
    rw [hM_eq, Matrix.add_mulVec, dotProduct_add] at h
    have hδ : dotProduct p (fun _ => δ) = δ := by
      simp only [dotProduct, ← Finset.sum_mul, hp_sum, one_mul]
    linarith
  have hsym_cross : dotProduct x (ER.mulVec p) = dotProduct p (ER.mulVec x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hER_sym, dotProduct_comm]
  have hexpand : dotProduct (p - x) (ER.mulVec (p - x)) = 2 * dotProduct p (Ω.mulVec x) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      hxERx, hpERp, hsym_cross]
    linarith [hpERx]
  have h2Ω : 2 * dotProduct p (Ω.mulVec x) =
      (2 * t + (q : ℝ) - 2) * dotProduct p (U.mulVec x) -
        dotProduct p ((R - R.transpose).mulVec x) := by
    simp only [Ω, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; ring
  have hmain : (2 * t + (q : ℝ) - 2) * dotProduct p (U.mulVec x) =
      dotProduct (p - x) (ER.mulVec (p - x)) + dotProduct p ((R - R.transpose).mulVec x) := by
    linarith
  refine ⟨hmain, fun hRsym => ?_⟩
  have hskew0 : (R - R.transpose) = 0 := by rw [← hRsym, sub_self]
  rw [hskew0, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hmain
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have h2ER : (2 : ℝ) • ER = ((q : ℝ) - 2) • J -
      (((q : ℝ) - 2) • ((1 : Matrix (Fin n) (Fin n) ℝ) + D.gapMat) + (2 : ℝ) • R) := by
    ext i j
    simp only [ER, ← hRsym, J, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, D.gapMat_eq i j]
    by_cases h : i = j
    · subst h; simp [D.adjMat_diag]; ring
    · simp [h]; ring
  have hJ0 : J.mulVec (p - x) = 0 := by
    funext i
    simp only [J, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.sub_apply,
      Pi.zero_apply, Finset.sum_sub_distrib, hp_sum, hx_sum, sub_self]
  have hquad2 : 2 * dotProduct (p - x) (ER.mulVec (p - x)) =
      -dotProduct (p - x) ((((q : ℝ) - 2) • ((1 : Matrix (Fin n) (Fin n) ℝ) + D.gapMat) +
        (2 : ℝ) • R).mulVec (p - x)) := by
    calc 2 * dotProduct (p - x) (ER.mulVec (p - x))
        = dotProduct (p - x) (((2 : ℝ) • ER).mulVec (p - x)) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = _ := by rw [h2ER, Matrix.sub_mulVec, Matrix.smul_mulVec, hJ0, smul_zero, zero_sub,
            dotProduct_neg]
  linarith

/-- Real `0/1` `k`-step out-ball matrix `H_k(D)`. -/
noncomputable def kBallMat {n : ℕ} (k : ℕ) (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if D.cumBall k i j = true then 1 else 0

/-- Power-ball tower matrix `P_k(D) = k A - H_k(D)ᵀ` (`L16-T3`). -/
noncomputable def pbkMat {n : ℕ} (k : ℕ) (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  (k : ℝ) • D.adjMat - (kBallMat k D).transpose

/-- **`pbK_implies_CH_k_and_succ` (`L16-T3`):**
    On any `QFree(k)` digraph, `∃ i, (P_k x)_i ≤ 0` implies weighted `CH(k)`;
    on any `QFree(k + 1)` digraph, it simultaneously implies weighted `CH(k + 1)`. -/
theorem pbK_implies_CH_k_and_succ {n k : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (hpb : ∃ i : Fin n, (pbkMat k D).mulVec x i ≤ 0) :
    (¬D.hasDirectedCycleLe k →
      ∃ i : Fin n, x i + (k : ℝ) * (∑ j ∈ D.outNbrs i, x j) ≤ 1) ∧
    (¬D.hasDirectedCycleLe (k + 1) →
      ∃ i : Fin n, x i + ((k : ℝ) + 1) * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  obtain ⟨i, hi⟩ := hpb
  have heval : (pbkMat k D).mulVec x i =
      (k : ℝ) * (∑ j ∈ D.outNbrs i, x j) - ∑ j ∈ D.kInBall k i, x j := by
    have h1 : (D.adjMat.mulVec x) i = ∑ j ∈ D.outNbrs i, x j := by
      simp only [Matrix.mulVec, dotProduct, OrientedDigraph.adjMat, Matrix.of_apply,
        OrientedDigraph.outNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h2 : ((kBallMat k D).transpose.mulVec x) i = ∑ j ∈ D.kInBall k i, x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kBallMat, Matrix.of_apply,
        OrientedDigraph.kInBall, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    simp only [pbkMat, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, h1, h2]
  rw [heval] at hi
  refine ⟨fun hfree => ⟨i, ?_⟩, fun hfree1 => ⟨i, ?_⟩⟩
  · have hnot : i ∉ D.kInBall k i := D.self_not_mem_kInBall hfree i
    have hle : x i + ∑ j ∈ D.kInBall k i, x j ≤ 1 := by
      rw [← Finset.sum_insert hnot, ← hx_sum]
      exact Finset.sum_le_univ_sum_of_nonneg hx_nn
    linarith
  · have hfree_k : ¬D.hasDirectedCycleLe k := D.not_hasDirectedCycleLe_of_le (Nat.le_succ k) hfree1
    have hdisj : Disjoint (D.outNbrs i) (D.kInBall k i) := D.outNbrs_disjoint_kInBall hfree1 i
    have hnot : i ∉ D.outNbrs i ∪ D.kInBall k i := by
      intro hm
      rcases Finset.mem_union.mp hm with hO | hB
      · have := (Finset.mem_filter.mp hO).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
      · exact D.self_not_mem_kInBall hfree_k i hB
    have hle : ∑ j ∈ insert i (D.outNbrs i ∪ D.kInBall k i), x j ≤ 1 := by
      rw [← hx_sum]; exact Finset.sum_le_univ_sum_of_nonneg hx_nn
    rw [Finset.sum_insert hnot, Finset.sum_union hdisj] at hle
    linarith

/-- **`pbK_single_tail_deletion_zero_exception` (`L16-T3`):**
    Deleting any subset `F ⊆ O(u)` of arcs leaving a single vertex `u` from a `QFree(k)` digraph
    produces `L_F = P_k(D) - P_k(D \ F)` with `L_F[u, v] = k · 1_{v ∈ F}` and `L_F[w, v] ≤ 0` for all `w ≠ u`. -/
theorem pbK_single_tail_deletion_zero_exception {n k : ℕ}
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (u : Fin n) (F : Finset (Fin n)) (hF : F ⊆ D.outNbrs u) :
    let D' : OrientedDigraph n :=
      { adj := fun x y => D.adj x y && !(decide (x = u) && decide (y ∈ F))
        irrefl := fun x => by simp [D.irrefl]
        antisymm := fun x y hxy => by
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not] at hxy
          simp [D.antisymm x y hxy.1] }
    let LF := pbkMat k D - pbkMat k D'
    (∀ v : Fin n, LF u v = if v ∈ F then (k : ℝ) else 0) ∧
    (∀ w : Fin n, w ≠ u → ∀ v : Fin n, LF w v ≤ 0) := by
  intro D' LF
  have hsub : ∀ x y : Fin n, D'.adj x y = true → D.adj x y = true := fun x y h =>
    (Bool.and_eq_true _ _ |>.mp h).1
  have hwalk_keep : ∀ (m : ℕ) (a : Fin n), 1 ≤ m → m ≤ k → D.hasWalk m a u → D'.hasWalk m a u := by
    intro m
    induction m with
    | zero => intro _ h1; omega
    | succ m ih =>
        intro a _ hmk ⟨z, haz, hzu⟩
        have hau_ne : a ≠ u := fun heq => by
          subst heq; exact hfree ⟨m + 1, by omega, hmk, a, ⟨z, haz, hzu⟩⟩
        have haz' : D'.adj a z = true := by
          simp [D', haz, hau_ne]
        cases m with
        | zero =>
            change z = u at hzu; subst hzu
            exact ⟨z, haz', rfl⟩
        | succ m' =>
            exact ⟨z, haz', ih z (by omega) (by omega) hzu⟩
  have hH_le : ∀ a b : Fin n, kBallMat k D' a b ≤ kBallMat k D a b := fun a b => by
    simp only [kBallMat, Matrix.of_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      obtain ⟨t, ht1, htk, hw⟩ := (D'.cumBall_eq_true_iff k a b).mp h1
      exact (D.cumBall_eq_true_iff k a b).mpr ⟨t, ht1, htk,
        (HasWalkRel_adj_iff D t a b).mp (((HasWalkRel_adj_iff D' t a b).mpr hw).mono hsub)⟩
    · norm_num
    · exact le_rfl
  have hH_u_eq : ∀ v : Fin n, kBallMat k D' v u = kBallMat k D v u := fun v => by
    simp only [kBallMat, Matrix.of_apply]
    have hiff : D'.cumBall k v u = true ↔ D.cumBall k v u = true := by
      rw [D'.cumBall_eq_true_iff, D.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, h1, h2, hw⟩
        exact ⟨t, h1, h2, (HasWalkRel_adj_iff D t v u).mp
          (((HasWalkRel_adj_iff D' t v u).mpr hw).mono hsub)⟩
      · rintro ⟨t, h1, h2, hw⟩
        exact ⟨t, h1, h2, hwalk_keep t v h1 h2 hw⟩
    by_cases h : D.cumBall k v u = true
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  refine ⟨fun v => ?_, fun w hwu v => ?_⟩
  · simp only [LF, pbkMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, hH_u_eq v, sub_sub_sub_cancel_right]
    simp only [OrientedDigraph.adjMat, Matrix.of_apply, D']
    by_cases hvF : v ∈ F
    · have huv : D.adj u v = true := (Finset.mem_filter.mp (hF hvF)).2
      simp [hvF, huv]
    · simp [hvF]
  · have hA_eq : D'.adj w v = D.adj w v := by simp [D', hwu]
    simp only [LF, pbkMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul, OrientedDigraph.adjMat, Matrix.of_apply, hA_eq]
    linarith [hH_le v w]

/-- **`complement_minimality_incoming_expansion_allQ` (`Carbon` Eq. 3.3):**
    For every `q ≥ 3` and every `x ∈ Δ_n` satisfying outgoing `hMin` expansion
    `x(T ∪ O(T)) ≥ (1 + δ)/q + ((q - 1)/q) x(T)` on all nonempty proper `T`,
    every nonempty `S ⊆ V` satisfies incoming expansion
    `x(S ∪ I(S)) ≥ min 1 ((q / (q - 1)) x(S) + δ / (q - 1))`. -/
theorem complement_minimality_incoming_expansion_allQ {n q : ℕ} (hq : 3 ≤ q)
    (D : OrientedDigraph n) (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (δ : ℝ)
    (hexp : ∀ T : Finset (Fin n), T.Nonempty → T ≠ Finset.univ →
      (1 + δ) / (q : ℝ) + (((q : ℝ) - 1) / (q : ℝ)) * (∑ i ∈ T, x i) ≤
        ∑ i ∈ T ∪ D.kOutImage T, x i)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    min 1 (((q : ℝ) / ((q : ℝ) - 1)) * (∑ i ∈ S, x i) + δ / ((q : ℝ) - 1)) ≤
      ∑ i ∈ S ∪ D.kInImage S, x i := by
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let T : Finset (Fin n) := (S ∪ D.kInImage S)ᶜ
  by_cases hTe : T = ∅
  · have huniv : S ∪ D.kInImage S = Finset.univ := by
      have := congrArg (fun A : Finset (Fin n) => Aᶜ) hTe
      simpa [T] using this
    rw [huniv, hx_sum]; exact min_le_left _ _
  · have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
    have hT_ne_univ : T ≠ Finset.univ := fun heq => by
      obtain ⟨s, hs⟩ := hS
      have : s ∈ T := by rw [heq]; exact Finset.mem_univ s
      exact (Finset.mem_compl.mp this) (Finset.mem_union_left _ hs)
    have hdisj : Disjoint (T ∪ D.kOutImage T) S :=
      Finset.disjoint_left.mpr fun w hw hs => by
        rcases Finset.mem_union.mp hw with hT | hO
        · exact (Finset.mem_compl.mp hT) (Finset.mem_union_left _ hs)
        · obtain ⟨u, huT, huw⟩ := (Finset.mem_filter.mp hO).2
          exact (Finset.mem_compl.mp huT)
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, w, hs, huw⟩))
    have hTO_le : ∑ i ∈ T ∪ D.kOutImage T, x i ≤ 1 - ∑ i ∈ S, x i := by
      have hsum_le : ∑ i ∈ (T ∪ D.kOutImage T) ∪ S, x i ≤ 1 := by
        rw [← hx_sum]; exact Finset.sum_le_univ_sum_of_nonneg hx_nn
      rw [Finset.sum_union hdisj] at hsum_le; linarith
    have hT_sum : ∑ i ∈ T, x i = 1 - ∑ i ∈ S ∪ D.kInImage S, x i := by
      have hcompl := Finset.sum_compl_add_sum (S ∪ D.kInImage S) x
      change ∑ i ∈ T, x i + ∑ i ∈ S ∪ D.kInImage S, x i = ∑ i, x i at hcompl
      linarith
    have he := hexp T hT_ne hT_ne_univ
    rw [hT_sum] at he
    have hbound : ((q : ℝ) / ((q : ℝ) - 1)) * (∑ i ∈ S, x i) + δ / ((q : ℝ) - 1) ≤
        ∑ i ∈ S ∪ D.kInImage S, x i := by
      have hmul := mul_le_mul_of_nonneg_left (he.trans hTO_le) (le_of_lt hq_pos)
      have hsimp : (q : ℝ) * ((1 + δ) / (q : ℝ) +
          ((q : ℝ) - 1) / (q : ℝ) * (1 - ∑ i ∈ S ∪ D.kInImage S, x i)) =
          (1 + δ) + ((q : ℝ) - 1) * (1 - ∑ i ∈ S ∪ D.kInImage S, x i) := by
        field_simp [ne_of_gt hq_pos]
      rw [hsimp] at hmul
      have hlin : (q : ℝ) * (∑ i ∈ S, x i) + δ ≤ ((q : ℝ) - 1) * (∑ i ∈ S ∪ D.kInImage S, x i) := by
        linarith
      calc ((q : ℝ) / ((q : ℝ) - 1)) * (∑ i ∈ S, x i) + δ / ((q : ℝ) - 1)
          = ((q : ℝ) * (∑ i ∈ S, x i) + δ) / ((q : ℝ) - 1) := by ring
        _ ≤ ∑ i ∈ S ∪ D.kInImage S, x i := (div_le_iff₀ hq1_pos).mpr (by linarith)
    exact (min_le_right _ _).trans hbound

end Section513


end DATG.Capstone
