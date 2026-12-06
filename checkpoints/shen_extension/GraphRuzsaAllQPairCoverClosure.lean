import checkpoints.shen_extension.Factor3aLinearHeadCapAndQ3Records
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Universal Graph-Ruzsa Identity & All-`4 ≤ q` `FULL PairCover` Analytic Refutations
# (`GraphRuzsaAllQPairCoverClosure.lean`, Module #43)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of the
universal Graph-Ruzsa double-counting framework and analytic refutations of `4 ≤ q` `FULL PairCover`:

1. **Universal Graph-Ruzsa Identity (`graph_ruzsa_identity`):**
   For EVERY finite digraph `(D, V)` and radius `r`:
   `∑ u ∈ V, ∑ v ∈ V.erase u, |inBall' D V r u ∩ inBall' D V r v| = ∑ z ∈ V, |outBall' D V r z| * (|outBall' D V r z| - 1)`.
2. **Vertex-Transitive / Constant-Ball `q = 4` Refutation (`q4_const_ball_full_paircover_order`):**
   Every `QFree 4` digraph with `InEq s`, `FULL PairCover`, and constant `|outBall' D V 2 z| = b`
   satisfies **`4 * s + 7 ≤ V.card`**.
3. **Theorem H2-C (`q4_biregular_full_paircover_false` — 10-Line ZERO-`NoHost` Global Refutation!):**
   With **ZERO `NoHost`**, NO `s`-bi-regular (`OutEq s` and `InEq s`), `QFree 4`, `FULL PairCover`
   digraph exists on `V.card ≤ 4 * s + 1` vertices for **ANY `1 ≤ s`**!
4. **Theorem H2-D (`allq_ge4_biregular_full_paircover_false` — ALL `4 ≤ q`, ALL `1 ≤ s`!):**
   Using `ball_growth_linear_step` (forward & reverse) + symmetric `(k, k)` (even `q = 2 * k`) and
   asymmetric `(k, k + 1)` concave quadratic linear-envelope (odd `q = 2 * k + 1`) Graph-Ruzsa,
   NO `s`-bi-regular, `QFree q`, `∀ t, 0 < t → t < s → NoHost q t`, `FULL PairCover` digraph
   exists on `V.card ≤ q * s` vertices for **EVERY `4 ≤ q` and EVERY `1 ≤ s`**!
5. **Theorem H2-E (`q4_exists_low_indegree_of_full_paircover` — ZERO `InEq s`!):**
   On EVERY `QFree 4`, `OutEq s`, `∀ t, 0 < t → t < s → NoHost 4 t`, `FULL PairCover` digraph
   (NO bi-regularity assumed!) with `V.card ≤ 4 * s` and `2 ≤ s`, there MUST exist a low-in-degree
   vertex `v ∈ V` with **`71 * (inN D V v).card ≤ 60 * s`** (`d^-(v) < 0.8451 * s`)!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.GraphRuzsaAllQPairCoverClosure

open Finset BRq2 BRq3 BR45 BypassRepair
open scoped Classical

/-! ### Section 1: Punctured Balls, Graph Reversal, & Universal Graph-Ruzsa Identity -/

/-- Reversed digraph (`revD D i j = D j i`). -/
def revD (D : CH.Digraph) : CH.Digraph := fun i j => D j i

/-- Punctured forward `r`-ball `{u ∈ V \ {z} | dist_D(z, u) ≤ r}`. -/
noncomputable def outBall' (D : CH.Digraph) (V : Finset ℕ) (r z : ℕ) : Finset ℕ :=
  (ball D V z r).erase z

/-- Punctured backward `r`-ball `{u ∈ V \ {z} | dist_D(u, z) ≤ r}`. -/
noncomputable def inBall' (D : CH.Digraph) (V : Finset ℕ) (r z : ℕ) : Finset ℕ :=
  (ball (revD D) V z r).erase z

/-- Full pair cover: every pair of distinct vertices in `V` has a common in-neighbor in `V`. -/
def FullPairCover (D : CH.Digraph) (V : Finset ℕ) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∃ w ∈ V, D w u = true ∧ D w v = true

private theorem walk_rev_iff {D : CH.Digraph} {V : Finset ℕ} {u v k : ℕ}
    (hu : u ∈ V) (hv : v ∈ V) :
    Walk (revD D) V u v k ↔ Walk D V v u k := by
  have fwd : ∀ {D' : CH.Digraph} {x y m : ℕ}, x ∈ V → Walk D' V x y m → Walk (revD D') V y x m := by
    intro D' x y m hx w
    induction w with
    | refl => exact .refl _
    | step hy xy _ ih => exact (ih hy).snoc hx xy
  exact ⟨fwd hu, fun w => by simpa [revD] using fwd hv w⟩

private theorem qfree_revD {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) : QFree (revD D) V q := by
  intro i k hpos hlen w
  have hiV : i ∈ V := by
    cases w with
    | refl => omega
    | step hy _ tail =>
      have hend : ∀ {x y m : ℕ}, Walk (revD D) V x y m → x ∈ V → y ∈ V := by
        intro x y m p hx; induction p with | refl => exact hx | step h _ _ ih => exact ih h
      exact hend tail hy
  exact free i k hpos hlen ((walk_rev_iff hiV hiV).mp w)

private theorem mem_inBall'_iff_mem_outBall' {D : CH.Digraph} {V : Finset ℕ} {r z u : ℕ}
    (hz : z ∈ V) (hu : u ∈ V) :
    z ∈ inBall' D V r u ↔ u ∈ outBall' D V r z := by
  simp only [inBall', outBall', mem_erase, mem_ball]
  constructor
  · rintro ⟨hzu, _, k, hk, w⟩
    exact ⟨Ne.symm hzu, hu, k, hk, (walk_rev_iff hu hz).mp w⟩
  · rintro ⟨huz, _, k, hk, w⟩
    exact ⟨Ne.symm huz, hz, k, hk, (walk_rev_iff hu hz).mpr w⟩

/-- **Universal Graph-Ruzsa Double-Counting Identity (`graph_ruzsa_identity`):**
For EVERY finite digraph `(D, V)` and radius `r`:
`∑ u ∈ V, ∑ v ∈ V.erase u, (inBall' D V r u ∩ inBall' D V r v).card = ∑ z ∈ V, (outBall' D V r z).card * ((outBall' D V r z).card - 1)`. -/
theorem graph_ruzsa_identity (D : CH.Digraph) (V : Finset ℕ) (r : ℕ) :
    ∑ u ∈ V, ∑ v ∈ V.erase u, (inBall' D V r u ∩ inBall' D V r v).card =
      ∑ z ∈ V, (outBall' D V r z).card * ((outBall' D V r z).card - 1) := by
  have hL :
      ∑ u ∈ V, ∑ v ∈ V.erase u, (inBall' D V r u ∩ inBall' D V r v).card =
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ z ∈ V,
        if z ∈ inBall' D V r u ∧ z ∈ inBall' D V r v then 1 else 0 := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext z
    simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_ball.mp (mem_erase.mp h1).2).1, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  rw [hL]
  have hcomm1 :
      (∑ u ∈ V, ∑ v ∈ V.erase u, ∑ z ∈ V,
        if z ∈ inBall' D V r u ∧ z ∈ inBall' D V r v then 1 else 0) =
      ∑ z ∈ V, ∑ u ∈ V, ∑ v ∈ V.erase u,
        if z ∈ inBall' D V r u ∧ z ∈ inBall' D V r v then 1 else 0 := by
    trans (∑ u ∈ V, ∑ z ∈ V, ∑ v ∈ V.erase u,
        if z ∈ inBall' D V r u ∧ z ∈ inBall' D V r v then 1 else 0)
    · exact sum_congr rfl fun u _ => sum_comm
    · exact sum_comm
  rw [hcomm1]
  refine sum_congr rfl fun z hz => ?_
  have hrew :
      (∑ u ∈ V, ∑ v ∈ V.erase u, if z ∈ inBall' D V r u ∧ z ∈ inBall' D V r v then 1 else 0) =
      ∑ u ∈ V, if u ∈ outBall' D V r z then ((outBall' D V r z).erase u).card else 0 := by
    refine sum_congr rfl fun u hu => ?_
    by_cases huz : u ∈ outBall' D V r z
    · have hzu : z ∈ inBall' D V r u := (mem_inBall'_iff_mem_outBall' hz hu).mpr huz
      simp only [huz, hzu, true_and, ↓reduceIte]
      have hite : ∀ v ∈ V.erase u,
          (if z ∈ inBall' D V r v then 1 else 0) = if v ∈ (outBall' D V r z).erase u then 1 else 0 := by
        intro v hv
        have hvu := (mem_erase.mp hv).1
        have hvV := (mem_erase.mp hv).2
        have hiff : z ∈ inBall' D V r v ↔ v ∈ (outBall' D V r z).erase u := by
          rw [mem_inBall'_iff_mem_outBall' hz hvV, mem_erase]; exact ⟨fun h => ⟨hvu, h⟩, fun h => h.2⟩
        by_cases h : z ∈ inBall' D V r v
        · simp [h, hiff.mp h]
        · simp [h, mt hiff.mpr h]
      rw [sum_congr rfl hite, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext v
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨h.1, (mem_ball.mp (mem_erase.mp h.2).2).1⟩, h⟩⟩
    · have hzu : z ∉ inBall' D V r u := fun h => huz ((mem_inBall'_iff_mem_outBall' hz hu).mp h)
      simp [huz, hzu]
  rw [hrew, ← sum_filter]
  have hflt : V.filter (fun u => u ∈ outBall' D V r z) = outBall' D V r z := by
    ext u; simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_ball.mp (mem_erase.mp h).2).1, h⟩⟩
  rw [hflt]
  have hcard : ∀ u ∈ outBall' D V r z,
      ((outBall' D V r z).erase u).card = (outBall' D V r z).card - 1 := fun u hu =>
    card_erase_of_mem hu
  rw [sum_congr rfl hcard, sum_const, smul_eq_mul]

/-- **Ball Disjointness (`outBall'_disjoint_inBall'`):**
Under `QFree D V q` with `r₁ + r₂ ≤ q`, `outBall' D V r₁ z` and `inBall' D V r₂ z` are disjoint. -/
theorem outBall'_disjoint_inBall' {q r₁ r₂ : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (hr : r₁ + r₂ ≤ q) {z : ℕ} (hz : z ∈ V) :
    Disjoint (outBall' D V r₁ z) (inBall' D V r₂ z) := by
  rw [disjoint_left]
  intro u huO huI
  have huz : u ≠ z := (mem_erase.mp huO).1
  obtain ⟨huV, k₁, hk₁, w₁⟩ := mem_ball.mp (mem_erase.mp huO).2
  obtain ⟨_, k₂, hk₂, w₂⟩ := mem_ball.mp (mem_erase.mp huI).2
  have w₂' : Walk D V u z k₂ := (walk_rev_iff hz huV).mp w₂
  have hpos : 0 < k₁ + k₂ := by
    by_contra h0
    have hk10 : k₁ = 0 := by omega
    subst hk10; cases w₁; exact huz rfl
  exact free z (k₁ + k₂) hpos (by omega) (w₁.append w₂')

/-- Pointwise sum bound `|outBall' r₁ z| + |inBall' r₂ z| ≤ V.card - 1`. -/
theorem outBall'_add_inBall'_le {q r₁ r₂ : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (hr : r₁ + r₂ ≤ q) {z : ℕ} (hz : z ∈ V) :
    (outBall' D V r₁ z).card + (inBall' D V r₂ z).card ≤ V.card - 1 := by
  have hdisj := outBall'_disjoint_inBall' free hr hz
  have hsub : outBall' D V r₁ z ∪ inBall' D V r₂ z ⊆ V.erase z := by
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact mem_erase.mpr ⟨(mem_erase.mp h1).1, (mem_ball.mp (mem_erase.mp h1).2).1⟩
    · exact mem_erase.mpr ⟨(mem_erase.mp h2).1, (mem_ball.mp (mem_erase.mp h2).2).1⟩
  rw [← card_union_of_disjoint hdisj, ← card_erase_of_mem hz]
  exact card_le_card hsub

/-- Total `outBall'` sum equals total `inBall'` sum for any radius `r`. -/
theorem sum_outBall'_eq_sum_inBall' (D : CH.Digraph) (V : Finset ℕ) (r : ℕ) :
    ∑ z ∈ V, (outBall' D V r z).card = ∑ z ∈ V, (inBall' D V r z).card := by
  have h1 : ∀ z ∈ V, (outBall' D V r z).card = ∑ u ∈ V, if u ∈ outBall' D V r z then 1 else 0 := by
    intro z _
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext u; simp only [mem_filter]
    exact ⟨fun h => ⟨(mem_ball.mp (mem_erase.mp h).2).1, h⟩, fun h => h.2⟩
  have h2 : ∀ u ∈ V, (inBall' D V r u).card = ∑ z ∈ V, if z ∈ inBall' D V r u then 1 else 0 := by
    intro u _
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext z; simp only [mem_filter]
    exact ⟨fun h => ⟨(mem_ball.mp (mem_erase.mp h).2).1, h⟩, fun h => h.2⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun u hu => ?_
  rw [h2 u hu]
  refine sum_congr rfl fun z hz => ?_
  by_cases h : u ∈ outBall' D V r z
  · simp [h, (mem_inBall'_iff_mem_outBall' hz hu).mpr h]
  · have h' : z ∉ inBall' D V r u := fun hx => h ((mem_inBall'_iff_mem_outBall' hz hu).mp hx)
    simp [h, h']

/-- Sum of two complementary ball radii is bounded by `|V| * (|V| - 1)`. -/
theorem sum_outBall'_pair_le {q r₁ r₂ : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (hr : r₁ + r₂ ≤ q) :
    (∑ z ∈ V, (outBall' D V r₁ z).card) + (∑ z ∈ V, (outBall' D V r₂ z).card) ≤
      V.card * (V.card - 1) := by
  rw [sum_outBall'_eq_sum_inBall' D V r₂, ← sum_add_distrib]
  calc ∑ z ∈ V, ((outBall' D V r₁ z).card + (inBall' D V r₂ z).card)
      ≤ ∑ _z ∈ V, (V.card - 1) := sum_le_sum fun z hz => outBall'_add_inBall'_le free hr hz
    _ = V.card * (V.card - 1) := by rw [sum_const, smul_eq_mul]

/-- Reverse closed ball `ball (revD D) V w (r - 1)` around any common in-neighbor `w` of `u, v`
lies inside `inBall' D V r u ∩ inBall' D V r v` whenever `1 ≤ r ≤ q`! -/
theorem revBall_subset_inBall'_inter {q r : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ q) (free : QFree D V q)
    {u v w : ℕ} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V)
    (hwu : D w u = true) (hwv : D w v = true) :
    ball (revD D) V w (r - 1) ⊆ inBall' D V r u ∩ inBall' D V r v := by
  intro z hz
  obtain ⟨hzV, k, hk, wk⟩ := mem_ball.mp hz
  have wzu : Walk (revD D) V u z (k + 1) := .step hw hwu wk
  have wzv : Walk (revD D) V v z (k + 1) := .step hw hwv wk
  have hzu : z ≠ u := by
    rintro rfl
    exact (qfree_revD free) z (k + 1) (by omega) (by omega) wzu
  have hzv : z ≠ v := by
    rintro rfl
    exact (qfree_revD free) z (k + 1) (by omega) (by omega) wzv
  exact mem_inter.mpr
    ⟨mem_erase.mpr ⟨hzu, mem_ball.mpr ⟨hzV, k + 1, by omega, wzu⟩⟩,
     mem_erase.mpr ⟨hzv, mem_ball.mpr ⟨hzV, k + 1, by omega, wzv⟩⟩⟩

/-- Oriented-graph average in-degree bound: any nonempty `QFree 2` subset `S ⊆ V` contains a
vertex `w ∈ S` with `2 * (inN D S w).card ≤ S.card - 1`. -/
theorem exists_low_indegree_in_oriented {q : ℕ} {D : CH.Digraph} {V S : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (hSV : S ⊆ V) (hSne : S.Nonempty) :
    ∃ w ∈ S, 2 * (inN D S w).card ≤ S.card - 1 := by
  have hsum : 2 * ∑ w ∈ S, (inN D S w).card ≤ S.card * (S.card - 1) := by
    have hpair : ∑ u ∈ S, ∑ v ∈ S.erase u, (if D u v = true then 1 else 0) +
        ∑ u ∈ S, ∑ v ∈ S.erase u, (if D v u = true then 1 else 0) ≤
        ∑ u ∈ S, ∑ _v ∈ S.erase u, 1 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun u hu => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun v hv => ?_
      have hvS : v ∈ S := (mem_erase.mp hv).2
      by_cases huv : D u v = true
      · have hvu : D v u ≠ true := fun h => digonfree free hq (hSV hu) (hSV hvS) huv h
        simp [huv, hvu]
      · by_cases hvu : D v u = true <;> simp [huv, hvu]
    have h1 : ∑ u ∈ S, ∑ v ∈ S.erase u, (if D u v = true then 1 else 0) = ∑ u ∈ S, (outN D S u).card := by
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp only [mem_filter, mem_erase, mem_outN]
      exact ⟨fun ⟨⟨_, hvS⟩, huv⟩ => ⟨hvS, huv⟩,
             fun ⟨hvS, huv⟩ => ⟨⟨fun h => loopfree free (by omega) (hSV hu) (h ▸ huv), hvS⟩, huv⟩⟩
    have h2 : ∑ u ∈ S, ∑ v ∈ S.erase u, (if D v u = true then 1 else 0) = ∑ u ∈ S, (inN D S u).card := by
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp only [mem_filter, mem_erase, mem_inN]
      exact ⟨fun ⟨⟨_, hvS⟩, hvu⟩ => ⟨hvS, hvu⟩,
             fun ⟨hvS, hvu⟩ => ⟨⟨fun h => loopfree free (by omega) (hSV hu) (h ▸ hvu), hvS⟩, hvu⟩⟩
    have h3 : ∑ u ∈ S, ∑ _v ∈ S.erase u, 1 = S.card * (S.card - 1) := by
      have hi : ∀ u ∈ S, ∑ _v ∈ S.erase u, 1 = S.card - 1 := fun u hu => by
        rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hu]
      rw [sum_congr rfl hi, sum_const, smul_eq_mul]
    have hio := Compose.ThinRigid.sum_out_eq_sum_in D S
    change ∑ u ∈ S, (outN D S u).card = ∑ u ∈ S, (inN D S u).card at hio
    rw [h1, h2, h3, hio] at hpair; omega
  by_contra! hbig
  have hge : S.card * S.card ≤ 2 * ∑ w ∈ S, (inN D S w).card := by
    calc S.card * S.card = ∑ _w ∈ S, S.card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ S, (2 * (inN D S w).card) := sum_le_sum fun w hw => by have := hbig w hw; omega
      _ = 2 * ∑ w ∈ S, (inN D S w).card := by rw [← mul_sum]
  have hpos : 0 < S.card := card_pos.mpr hSne
  have hlt : S.card * (S.card - 1) < S.card * S.card :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  omega

/-- Oriented-graph average out-degree bound (exact dual of `exists_low_indegree_in_oriented`). -/
theorem exists_low_outdegree_in_oriented {q : ℕ} {D : CH.Digraph} {V S : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (hSV : S ⊆ V) (hSne : S.Nonempty) :
    ∃ w ∈ S, 2 * (outN D S w).card ≤ S.card - 1 := by
  obtain ⟨w, hwS, hle⟩ := exists_low_indegree_in_oriented hq (qfree_revD free) hSV hSne
  exact ⟨w, hwS, hle⟩

/-- **ZERO-`NoHost` Oriented `2`-Ball Growth:**
On ANY `QFree D V 2` digraph with `OutEq s D V` (`1 ≤ s`), for EVERY `z ∈ V`,
`2 * s - (s - 1) / 2 ≤ (outBall' D V 2 z).card` (i.e., `3 * s + 1 ≤ 2 * (outBall' D V 2 z).card`!). -/
theorem outBall'_two_ge_oriented {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (free : QFree D V q) (reg : OutEq s D V) {z : ℕ} (hz : z ∈ V) :
    2 * s - (s - 1) / 2 ≤ (outBall' D V 2 z).card := by
  set O := outN D V z
  have hOcard : O.card = s := reg z hz
  have hOV : O ⊆ V := outN_subset
  have hOne : O.Nonempty := card_pos.mp (by omega)
  obtain ⟨u, huO, hlow⟩ := exists_low_outdegree_in_oriented hq free hOV hOne
  have huV : u ∈ V := (mem_outN.mp huO).1
  have hzu : D z u = true := (mem_outN.mp huO).2
  have hsub : O ∪ outN D V u ⊆ outBall' D V 2 z := by
    intro y hy
    rcases mem_union.mp hy with hyO | hyOu
    · have hyV := (mem_outN.mp hyO).1
      have hzy := (mem_outN.mp hyO).2
      have hne : y ≠ z := fun h => loopfree free (by omega) hz (h ▸ hzy)
      exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨hyV, 1, by omega, .step hyV hzy (.refl y)⟩⟩
    · have hyV := (mem_outN.mp hyOu).1
      have huy := (mem_outN.mp hyOu).2
      have hne : y ≠ z := fun h => digonfree free hq hz huV hzu (h ▸ huy)
      exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨hyV, 2, by omega, .step huV hzu (.step hyV huy (.refl y))⟩⟩
  have hinter : O ∩ outN D V u = outN D O u := by
    ext y; simp only [mem_inter, mem_outN]; exact ⟨fun ⟨hyO, _, huy⟩ => ⟨hyO, huy⟩, fun ⟨hyO, huy⟩ => ⟨hyO, hOV hyO, huy⟩⟩
  have hcardU := card_union_add_card_inter O (outN D V u)
  rw [hinter, hOcard, reg u huV] at hcardU
  have hle := card_le_card hsub
  omega

/-- **General `NoHost` Punctured Ball Growth (`outBall'_linear_step`):**
On ANY `QFree D V q` digraph with `OutEq s D V` (`1 ≤ s`, `2 ≤ q`) and `∀ t, 0 < t → t < s → NoHost q t`,
for every `1 ≤ r < q` and `z ∈ V`:
if `(outBall' D V r z).card ≤ q * (s - 1)`, then
`(q - 1) * (outBall' D V r z).card + q * s + 1 ≤ q * (outBall' D V (r + 1) z).card`! -/
theorem outBall'_linear_step {q s r : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (hr1 : 1 ≤ r) (hrq : r < q)
    (free : QFree D V q) (reg : OutEq s D V)
    (lower : ∀ t, 0 < t → t < s → NoHost q t)
    {z : ℕ} (hz : z ∈ V) (hcap : (outBall' D V r z).card ≤ q * (s - 1)) :
    (q - 1) * (outBall' D V r z).card + q * s + 1 ≤ q * (outBall' D V (r + 1) z).card := by
  set B := outBall' D V r z
  set B' := outBall' D V (r + 1) z
  have hBV : B ⊆ V := fun u hu => (mem_ball.mp (mem_erase.mp hu).2).1
  have hBB' : B ⊆ B' := fun u hu => by
    obtain ⟨hne, hb⟩ := mem_erase.mp hu
    obtain ⟨huV, k, hk, wk⟩ := mem_ball.mp hb
    exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨huV, k, by omega, wk⟩⟩
  have hOB : outN D V z ⊆ B := fun u hu => by
    have huV := (mem_outN.mp hu).1
    have hzu := (mem_outN.mp hu).2
    exact mem_erase.mpr ⟨fun h => loopfree free (by omega) hz (h ▸ hzu),
      mem_ball.mpr ⟨huV, 1, by omega, .step huV hzu (.refl u)⟩⟩
  have hBge : s ≤ B.card := by rw [← reg z hz]; exact card_le_card hOB
  have hBne : B.Nonempty := card_pos.mp (by omega)
  set d := (B.card - 1) / q
  set t := d + 1
  have ht0 : 0 < t := Nat.succ_pos d
  have hdiv : q * d + (B.card - 1) % q = B.card - 1 := Nat.div_add_mod (B.card - 1) q
  have hmod : (B.card - 1) % q < q := Nat.mod_lt (B.card - 1) (by omega)
  have ht_lt : t < s := by
    by_contra! hge
    have hmul : q * (s - 1) ≤ q * d := Nat.mul_le_mul_left q (by omega)
    omega
  have hB_qt : B.card ≤ q * t := by
    rw [show q * t = q * d + q by rw [Nat.mul_add, Nat.mul_one]]; omega
  have hno := lower t ht0 ht_lt D B hBne hB_qt (free.mono_set hBV)
  push Not at hno
  obtain ⟨w, hwB, hwdeg⟩ := hno
  have hwV : w ∈ V := hBV hwB
  obtain ⟨_, kw, hkw, ww⟩ := mem_ball.mp (mem_erase.mp hwB).2
  have hout_sub : outN D V w ⊆ B' := by
    intro y hy
    have hyV := (mem_outN.mp hy).1
    have hwy := (mem_outN.mp hy).2
    have hyz : y ≠ z := by
      rintro rfl
      exact free y (kw + 1) (by omega) (by omega) (ww.snoc hz hwy)
    exact mem_erase.mpr ⟨hyz, mem_ball.mpr ⟨hyV, kw + 1, by omega, ww.snoc hyV hwy⟩⟩
  have hsub : B ∪ outN D V w ⊆ B' := union_subset hBB' hout_sub
  have hinter : B ∩ outN D V w = outN D B w := by
    ext y; simp only [mem_inter, mem_outN]; exact ⟨fun ⟨hyB, _, hwy⟩ => ⟨hyB, hwy⟩, fun ⟨hyB, hwy⟩ => ⟨hyB, hBV hyB, hwy⟩⟩
  have hcardU := card_union_add_card_inter B (outN D V w)
  rw [hinter, reg w hwV] at hcardU
  have hstep : B.card + s - d ≤ B'.card := by
    have := card_le_card hsub; omega
  have hmul : q * B.card + q * s ≤ q * B'.card + q * d := by
    have : B.card + s ≤ B'.card + d := by omega
    have h1 := Nat.mul_le_mul_left q this
    rw [Nat.mul_add, Nat.mul_add] at h1; exact h1
  have hqB : (q - 1) * B.card + B.card = q * B.card := by
    calc (q - 1) * B.card + B.card = ((q - 1) + 1) * B.card := by ring
      _ = q * B.card := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  omega

/-- Rational exponential-decay lower bound on `outBall' D V r z` for ALL `r` with `2 * (r - 1) ≤ q`
and `2 ≤ s` (UNCONDITIONAL — handles both `|outBall' k z| ≤ q * (s - 1)` via `outBall'_linear_step`
and `q * (s - 1) < |outBall' k z|` directly via Bernoulli!). -/
theorem outBall'_exp_lower {q s r : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (hs : 2 ≤ s) (hrq : r ≤ q) (h2r : 2 * (r - 1) ≤ q)
    (free : QFree D V q) (reg : OutEq s D V)
    (lower : ∀ t, 0 < t → t < s → NoHost q t)
    {z : ℕ} (hz : z ∈ V) :
    (q : ℝ) * (s : ℝ) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ r) ≤ ((outBall' D V r z).card : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  induction r with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hOB : outN D V z ⊆ outBall' D V 1 z := fun u hu => by
        have huV := (mem_outN.mp hu).1; have hzu := (mem_outN.mp hu).2
        exact mem_erase.mpr ⟨fun h => loopfree free (by omega) hz (h ▸ hzu),
          mem_ball.mpr ⟨huV, 1, le_rfl, .step huV hzu (.refl u)⟩⟩
      have hge : (s : ℝ) ≤ ((outBall' D V 1 z).card : ℝ) := by
        exact_mod_cast (by rw [← reg z hz]; exact card_le_card hOB)
      have halg : (q : ℝ) * (s : ℝ) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ 1) = (s : ℝ) := by
        field_simp [hqpos.ne']; ring
      rw [halg]; exact hge
    · by_cases hcap : (outBall' D V k z).card ≤ q * (s - 1)
      · have ih' := ih (by omega) (by omega)
        have hstepN := outBall'_linear_step hq (by omega) (by omega) (by omega) free reg lower hz hcap
        have hstepR : (((q : ℝ) - 1) * ((outBall' D V k z).card : ℝ) + (q : ℝ) * (s : ℝ) + 1) ≤
            (q : ℝ) * ((outBall' D V (k + 1) z).card : ℝ) := by
          have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          have h1 : (((q - 1) * (outBall' D V k z).card + q * s + 1 : ℕ) : ℝ) ≤
              ((q * (outBall' D V (k + 1) z).card : ℕ) : ℝ) := by exact_mod_cast hstepN
          push_cast at h1; rw [hcast] at h1; exact h1
        have hqm1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith
        have hmul := mul_le_mul_of_nonneg_left ih' hqm1
        have halg : (q : ℝ) * ((q : ℝ) * (s : ℝ) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (k + 1))) =
            ((q : ℝ) - 1) * ((q : ℝ) * (s : ℝ) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ k)) + (q : ℝ) * (s : ℝ) := by
          rw [pow_succ]; field_simp [hqpos.ne']; ring
        have htot : (q : ℝ) * ((q : ℝ) * (s : ℝ) * (1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (k + 1))) ≤
            (q : ℝ) * ((outBall' D V (k + 1) z).card : ℝ) := by linarith
        exact le_of_mul_le_mul_left htot hqpos
      · -- `q * (s - 1) + 1 ≤ |outBall' k z| ≤ |outBall' (k + 1) z|`, and Bernoulli gives `((q - 1)/q)^k ≥ 1/2`!
        have hsub : outBall' D V k z ⊆ outBall' D V (k + 1) z := fun u hu => by
          obtain ⟨hne, hb⟩ := mem_erase.mp hu
          obtain ⟨huV, m, hm, wm⟩ := mem_ball.mp hb
          exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨huV, m, by omega, wm⟩⟩
        have hcardN : q * (s - 1) + 1 ≤ (outBall' D V (k + 1) z).card := by
          have := card_le_card hsub; omega
        have hcardR : (q : ℝ) * ((s : ℝ) - 1) + 1 ≤ ((outBall' D V (k + 1) z).card : ℝ) := by
          have h1 : ((q * (s - 1) + 1 : ℕ) : ℝ) ≤ ((outBall' D V (k + 1) z).card : ℝ) := by exact_mod_cast hcardN
          push_cast at h1; rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at h1; exact h1
        have hbern : (1 / 2 : ℝ) ≤ (((q : ℝ) - 1) / (q : ℝ)) ^ k := by
          have hbase : (-2 : ℝ) ≤ -(1 / (q : ℝ)) := by
            have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
            have hdiv : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ this hqpos.le
            linarith
          have hb := one_add_mul_le_pow hbase k
          have heq1 : 1 + -(1 / (q : ℝ)) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hqpos.ne']; ring
          have h2k : (2 : ℝ) * (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ q)
          have hhalf : (1 / 2 : ℝ) ≤ 1 + (k : ℝ) * -(1 / (q : ℝ)) := by
            have hdiv : (k : ℝ) / (q : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hqpos (by norm_num)]; linarith
            have : (k : ℝ) * -(1 / (q : ℝ)) = -((k : ℝ) / (q : ℝ)) := by ring
            linarith
          rw [heq1] at hb; linarith
        have hqs_pow : (q : ℝ) - 1 ≤ (q : ℝ) * (s : ℝ) * (((q : ℝ) - 1) / (q : ℝ)) ^ (k + 1) := by
          have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          have hqm1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            linarith
          have hrew : (q : ℝ) * (s : ℝ) * (((q : ℝ) - 1) / (q : ℝ)) ^ (k + 1) =
              (s : ℝ) * ((q : ℝ) - 1) * (((q : ℝ) - 1) / (q : ℝ)) ^ k := by
            rw [pow_succ]; field_simp [hqpos.ne']
          rw [hrew]
          have h1 : (q : ℝ) - 1 ≤ (s : ℝ) * ((q : ℝ) - 1) * (1 / 2 : ℝ) := by nlinarith only [hs2, hqm1]
          have h2 : (s : ℝ) * ((q : ℝ) - 1) * (1 / 2 : ℝ) ≤
              (s : ℝ) * ((q : ℝ) - 1) * (((q : ℝ) - 1) / (q : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_left hbern (mul_nonneg (by linarith) hqm1)
          linarith
        linarith

/-! ### Section 2: Theorem H2-B (Constant-Ball / Vertex-Transitive `q = 4` Refutation) -/

/-- **Theorem H2-B (`q4_const_ball_full_paircover_order`):**
Every `QFree 4` digraph with `InEq s` (`1 ≤ s`), `FULL PairCover`, and constant `|outBall' D V 2 z| = b`
satisfies **`4 * s + 7 ≤ V.card`**! -/
theorem q4_const_ball_full_paircover_order {s b : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hs : 1 ≤ s) (hVne : V.Nonempty) (free : QFree D V 4)
    (inReg : ∀ v ∈ V, (inN D V v).card = s)
    (pc : FullPairCover D V) (hconst : ∀ z ∈ V, (outBall' D V 2 z).card = b) :
    4 * s + 7 ≤ V.card := by
  have h2b : 2 * b ≤ V.card - 1 := by
    have hsum := sum_outBall'_pair_le (r₁ := 2) (r₂ := 2) free (by omega)
    have hc : ∑ z ∈ V, (outBall' D V 2 z).card = V.card * b := by
      rw [sum_congr rfl fun z hz => hconst z hz, sum_const, smul_eq_mul]
    rw [hc] at hsum
    have hVpos : 0 < V.card := card_pos.mpr hVne
    have hmul : V.card * (2 * b) ≤ V.card * (V.card - 1) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul hVpos
  have hpair : ∀ u ∈ V, ∀ v ∈ V.erase u, s + 1 ≤ (inBall' D V 2 u ∩ inBall' D V 2 v).card := by
    intro u hu v hv
    obtain ⟨w, hwV, hwu, hwv⟩ := pc u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
    have hsub := revBall_subset_inBall'_inter (q := 4) (r := 2) (by omega) (by omega) free hu (mem_erase.mp hv).2 hwV hwu hwv
    have hball1 : insert w (inN D V w) ⊆ ball (revD D) V w 1 := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzin
      · exact mem_ball.mpr ⟨hwV, 0, by omega, .refl z⟩
      · exact mem_ball.mpr ⟨(mem_inN.mp hzin).1, 1, by omega, .step (mem_inN.mp hzin).1 (mem_inN.mp hzin).2 (.refl z)⟩
    have hwnot : w ∉ inN D V w := fun h => loopfree free (by omega) hwV (mem_inN.mp h).2
    have hcard : (insert w (inN D V w)).card = s + 1 := by rw [card_insert_of_notMem hwnot, inReg w hwV]
    rw [← hcard]; exact card_le_card (hball1.trans hsub)
  have hLHS : V.card * (V.card - 1) * (s + 1) ≤
      ∑ u ∈ V, ∑ v ∈ V.erase u, (inBall' D V 2 u ∩ inBall' D V 2 v).card := by
    have h1 : V.card * (V.card - 1) * (s + 1) = ∑ u ∈ V, ∑ _v ∈ V.erase u, (s + 1) := by
      have hi : ∀ u ∈ V, ∑ _v ∈ V.erase u, (s + 1) = (V.card - 1) * (s + 1) := fun u hu => by
        rw [sum_const, smul_eq_mul, card_erase_of_mem hu]
      rw [sum_congr rfl hi, sum_const, smul_eq_mul]; ring
    rw [h1]
    exact sum_le_sum fun u hu => sum_le_sum fun v hv => hpair u hu v hv
  have hRHS : ∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) =
      V.card * (b * (b - 1)) := by
    rw [sum_congr rfl fun z hz => by rw [hconst z hz], sum_const, smul_eq_mul]
  rw [graph_ruzsa_identity, hRHS] at hLHS
  have hVpos : 0 < V.card := card_pos.mpr hVne
  have hcancel : (V.card - 1) * (s + 1) ≤ b * (b - 1) := by
    have h1 : V.card * ((V.card - 1) * (s + 1)) ≤ V.card * (b * (b - 1)) := by linarith
    exact Nat.le_of_mul_le_mul_left h1 hVpos
  have h4 : 4 * (b * (b - 1)) ≤ (V.card - 1) * (V.card - 3) := by
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have hV3 : 3 ≤ V.card := by
        have h2b' : 2 ≤ V.card - 1 := by omega
        omega
      have h1 : 2 * b ≤ V.card - 1 := h2b
      have h2 : 2 * (b - 1) ≤ V.card - 3 := by omega
      have hmul := Nat.mul_le_mul h1 h2
      linarith
  have hmul4 : (V.card - 1) * (4 * (s + 1)) ≤ (V.card - 1) * (V.card - 3) := by linarith
  have hVm1 : 0 < V.card - 1 := by
    have hb1 : 1 ≤ b := by
      by_contra hb0; push Not at hb0
      have hb0' : b = 0 := by omega
      subst hb0'; simp at hcancel
      obtain ⟨u, hu⟩ := hVne
      have hV2 : 2 ≤ V.card := by
        have hsub : inN D V u ⊆ V := Finset.filter_subset _ _
        have := card_le_card (insert_subset hu hsub)
        have hnot : u ∉ inN D V u := fun h => loopfree free (by omega) hu (mem_inN.mp h).2
        rw [card_insert_of_notMem hnot, inReg u hu] at this; omega
      omega
    omega
  have hfin : 4 * (s + 1) ≤ V.card - 3 := Nat.le_of_mul_le_mul_left hmul4 hVm1
  omega

/-! ### Section 3: Theorem H2-C (10-Line ZERO-`NoHost` Bi-Regular `q = 4` Global Refutation!) -/

/-- Sum of `|C(u, v)| = |inN u ∩ inN v|` over all ordered pairs `u ≠ v` equals `n * s * (s - 1)` under `OutEq s`. -/
private theorem sum_common_in_eq {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (reg : OutEq s D V) :
    ∑ u ∈ V, ∑ v ∈ V.erase u, (inN D V u ∩ inN D V v).card = V.card * s * (s - 1) := by
  have hL :
      ∑ u ∈ V, ∑ v ∈ V.erase u, (inN D V u ∩ inN D V v).card =
      ∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ V, if D w u = true ∧ D w v = true then 1 else 0 := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext w; simp only [mem_filter, mem_inter, mem_inN]; tauto
  rw [hL]
  have hcomm :
      (∑ u ∈ V, ∑ v ∈ V.erase u, ∑ w ∈ V, if D w u = true ∧ D w v = true then 1 else 0) =
      ∑ w ∈ V, ∑ u ∈ V, ∑ v ∈ V.erase u, if D w u = true ∧ D w v = true then 1 else 0 := by
    trans (∑ u ∈ V, ∑ w ∈ V, ∑ v ∈ V.erase u, if D w u = true ∧ D w v = true then 1 else 0)
    · exact sum_congr rfl fun u _ => sum_comm
    · exact sum_comm
  rw [hcomm]
  have hw : ∀ w ∈ V,
      (∑ u ∈ V, ∑ v ∈ V.erase u, if D w u = true ∧ D w v = true then 1 else 0) = s * (s - 1) := by
    intro w hw
    have hu : ∀ u ∈ V, (∑ v ∈ V.erase u, if D w u = true ∧ D w v = true then 1 else 0) =
        if D w u = true then s - 1 else 0 := by
      intro u huV
      by_cases hwu : D w u = true
      · simp only [hwu, true_and, ↓reduceIte]
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have hflt : (V.erase u).filter (fun v => D w v = true) = (outN D V w).erase u := by
          ext v; simp only [mem_filter, mem_erase, mem_outN]; tauto
        rw [hflt, card_erase_of_mem (mem_outN.mpr ⟨huV, hwu⟩), reg w hw]
      · simp [hwu]
    rw [sum_congr rfl hu, ← sum_filter]
    have hflt : V.filter (fun u => D w u = true) = outN D V w := by
      ext u; simp only [mem_filter, mem_outN]
    rw [hflt, sum_const, smul_eq_mul, reg w hw]
  rw [sum_congr rfl hw, sum_const, smul_eq_mul]; ring

/-- Multi-witness `r = 2` bound for ANY `u ≠ v` with `C(u, v) := inN u ∩ inN v` nonempty:
`2 * minIn + |C(u, v)| + 1 ≤ 2 * |inBall' D V 2 u ∩ inBall' D V 2 v|` whenever `∀ w ∈ V, minIn ≤ |inN D V w|`! -/
private theorem multi_witness_r2_lower {q minIn : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (hmin : ∀ w ∈ V, minIn ≤ (inN D V w).card)
    {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) (hCne : (inN D V u ∩ inN D V v).Nonempty) :
    2 * minIn + (inN D V u ∩ inN D V v).card + 1 ≤ 2 * (inBall' D V 2 u ∩ inBall' D V 2 v).card := by
  set C := inN D V u ∩ inN D V v
  have hCV : C ⊆ V := fun w hw => (mem_inN.mp (mem_inter.mp hw).1).1
  obtain ⟨w, hwC, hlow⟩ := exists_low_indegree_in_oriented hq free hCV hCne
  have hwV : w ∈ V := hCV hwC
  have hwu : D w u = true := (mem_inN.mp (mem_inter.mp hwC).1).2
  have hwv : D w v = true := (mem_inN.mp (mem_inter.mp hwC).2).2
  have hCsub : C ⊆ inBall' D V 2 u ∩ inBall' D V 2 v := by
    intro x hx
    have hxV := hCV hx
    have hxu := (mem_inN.mp (mem_inter.mp hx).1).2
    have hxv := (mem_inN.mp (mem_inter.mp hx).2).2
    have hrb := revBall_subset_inBall'_inter (q := q) (r := 2) (by omega) (by omega) free hu hv hxV hxu hxv
    exact hrb (mem_ball.mpr ⟨hxV, 0, by omega, .refl x⟩)
  have hNwsub : inN D V w ⊆ inBall' D V 2 u ∩ inBall' D V 2 v := by
    have hrb := revBall_subset_inBall'_inter (q := q) (r := 2) (by omega) (by omega) free hu hv hwV hwu hwv
    intro x hx
    exact hrb (mem_ball.mpr ⟨(mem_inN.mp hx).1, 1, by omega, .step (mem_inN.mp hx).1 (mem_inN.mp hx).2 (.refl x)⟩)
  have hsub : C ∪ inN D V w ⊆ inBall' D V 2 u ∩ inBall' D V 2 v := union_subset hCsub hNwsub
  have hinter : C ∩ inN D V w = inN D C w := by
    ext x; simp only [mem_inter, mem_inN]
    exact ⟨fun ⟨hxC, _, hxw⟩ => ⟨hxC, hxw⟩, fun ⟨hxC, hxw⟩ => ⟨hxC, hCV hxC, hxw⟩⟩
  have hcardU := card_union_add_card_inter C (inN D V w)
  rw [hinter] at hcardU
  have hle := card_le_card hsub
  have hwmin := hmin w hwV
  have hC1 : 1 ≤ C.card := card_pos.mpr hCne
  omega

/-- **Theorem H2-C (`q4_biregular_full_paircover_false` — ZERO `NoHost`!):**
NO `s`-bi-regular (`OutEq s` and `InEq s`), `QFree 4`, `FULL PairCover` digraph exists on
`V.card ≤ 4 * s + 1` vertices for **ANY `1 ≤ s`**! -/
theorem q4_biregular_full_paircover_false {s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hs : 1 ≤ s) (hVne : V.Nonempty) (free : QFree D V 4)
    (outReg : OutEq s D V) (inReg : ∀ v ∈ V, (inN D V v).card = s)
    (pc : FullPairCover D V) (hord : V.card ≤ 4 * s + 1) : False := by
  have hVge2 : 2 ≤ V.card := by
    obtain ⟨u, hu⟩ := hVne
    have hnot : u ∉ outN D V u := fun h => loopfree free (by omega) hu (mem_outN.mp h).2
    have := card_le_card (insert_subset hu (outN_subset : outN D V u ⊆ V))
    rw [card_insert_of_notMem hnot, outReg u hu] at this; omega
  by_cases hs1 : s = 1
  · subst hs1
    have hsum := sum_common_in_eq outReg
    have hpos : 0 < ∑ u ∈ V, ∑ v ∈ V.erase u, (inN D V u ∩ inN D V v).card := by
      obtain ⟨u, hu⟩ := hVne
      have hne_er : (V.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu]; omega)
      obtain ⟨v, hv⟩ := hne_er
      obtain ⟨w, hwV, hwu, hwv⟩ := pc u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
      have h1 : 1 ≤ (inN D V u ∩ inN D V v).card :=
        card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_inN.mpr ⟨hwV, hwu⟩, mem_inN.mpr ⟨hwV, hwv⟩⟩⟩
      have h2 : (inN D V u ∩ inN D V v).card ≤ ∑ v' ∈ V.erase u, (inN D V u ∩ inN D V v').card :=
        single_le_sum (f := fun v' => (inN D V u ∩ inN D V v').card) (fun _ _ => Nat.zero_le _) hv
      have h3 : ∑ v' ∈ V.erase u, (inN D V u ∩ inN D V v').card ≤
          ∑ u' ∈ V, ∑ v' ∈ V.erase u', (inN D V u' ∩ inN D V v').card :=
        single_le_sum (f := fun u' => ∑ v' ∈ V.erase u', (inN D V u' ∩ inN D V v').card) (fun _ _ => Nat.zero_le _) hu
      omega
    omega
  have hs2 : 2 ≤ s := by omega
  set n := V.card
  set a := 2 * s - (s - 1) / 2
  have ha_out : ∀ z ∈ V, a ≤ (outBall' D V 2 z).card := fun z hz =>
    outBall'_two_ge_oriented (by omega) hs free outReg hz
  have ha_in : ∀ z ∈ V, a ≤ (inBall' D V 2 z).card := fun z hz =>
    outBall'_two_ge_oriented (D := revD D) (by omega) hs (qfree_revD free) inReg hz
  have h2a_le : 2 * a ≤ n - 1 := by
    obtain ⟨z, hz⟩ := hVne
    have h1 := ha_out z hz
    have h2 := ha_in z hz
    have h3 := outBall'_add_inBall'_le (r₁ := 2) (r₂ := 2) free (by omega) hz
    omega
  set b := n - 1 - a
  have hab_sum : a + b = n - 1 := by omega
  have ha_le_b : a ≤ b := by omega
  have hB_bounds : ∀ z ∈ V, a ≤ (outBall' D V 2 z).card ∧ (outBall' D V 2 z).card ≤ b := by
    intro z hz
    have h1 := ha_out z hz
    have h2 := ha_in z hz
    have h3 := outBall'_add_inBall'_le (r₁ := 2) (r₂ := 2) free (by omega) hz
    exact ⟨h1, by omega⟩
  -- Pointwise linear envelope: `x * (x - 1) ≤ (n - 2) * x - a * b` for `x ∈ [a, b]`!
  have henv : ∀ z ∈ V,
      ((outBall' D V 2 z).card : ℤ) * ((outBall' D V 2 z).card - 1) ≤
        ((n : ℤ) - 2) * (outBall' D V 2 z).card - (a : ℤ) * (b : ℤ) := by
    intro z hz
    obtain ⟨h1, h2⟩ := hB_bounds z hz
    have h1Z : (a : ℤ) ≤ (outBall' D V 2 z).card := by exact_mod_cast h1
    have h2Z : ((outBall' D V 2 z).card : ℤ) ≤ (b : ℤ) := by exact_mod_cast h2
    have hsumZ : (a : ℤ) + (b : ℤ) = (n : ℤ) - 1 := by omega
    nlinarith
  have hRHS_Z :
      2 * (∑ z ∈ V, ((outBall' D V 2 z).card : ℤ) * ((outBall' D V 2 z).card - 1)) ≤
        (n : ℤ) * (((n : ℤ) - 2) * ((n : ℤ) - 1) - 2 * (a : ℤ) * (b : ℤ)) := by
    have hsum_le :
        (∑ z ∈ V, ((outBall' D V 2 z).card : ℤ) * ((outBall' D V 2 z).card - 1)) ≤
        ((n : ℤ) - 2) * (∑ z ∈ V, ((outBall' D V 2 z).card : ℤ)) - (n : ℤ) * ((a : ℤ) * (b : ℤ)) := by
      calc ∑ z ∈ V, ((outBall' D V 2 z).card : ℤ) * ((outBall' D V 2 z).card - 1)
          ≤ ∑ z ∈ V, (((n : ℤ) - 2) * (outBall' D V 2 z).card - (a : ℤ) * (b : ℤ)) := sum_le_sum henv
        _ = ((n : ℤ) - 2) * (∑ z ∈ V, ((outBall' D V 2 z).card : ℤ)) - (n : ℤ) * ((a : ℤ) * (b : ℤ)) := by
            rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hmu : 2 * (∑ z ∈ V, ((outBall' D V 2 z).card : ℤ)) ≤ (n : ℤ) * ((n : ℤ) - 1) := by
      have hN := sum_outBall'_pair_le (r₁ := 2) (r₂ := 2) free (by omega)
      change (∑ z ∈ V, (outBall' D V 2 z).card) + (∑ z ∈ V, (outBall' D V 2 z).card) ≤ n * (n - 1) at hN
      have hN' : 2 * ∑ z ∈ V, (outBall' D V 2 z).card ≤ n * (n - 1) := by omega
      have hZ : ((2 * ∑ z ∈ V, (outBall' D V 2 z).card : ℕ) : ℤ) ≤ ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast hN'
      have hnm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      push_cast at hZ; rw [hnm1] at hZ; exact hZ
    have hn2 : (0 : ℤ) ≤ (n : ℤ) - 2 := by omega
    nlinarith
  -- Multi-witness lower bound on LHS:
  have hLHS_N : n * ((n - 1) * (2 * s + 1) + s * (s - 1)) ≤
      2 * ∑ u ∈ V, ∑ v ∈ V.erase u, (inBall' D V 2 u ∩ inBall' D V 2 v).card := by
    have hstep :
        ∑ u ∈ V, ∑ v ∈ V.erase u, (2 * s + (inN D V u ∩ inN D V v).card + 1) ≤
        2 * ∑ u ∈ V, ∑ v ∈ V.erase u, (inBall' D V 2 u ∩ inBall' D V 2 v).card := by
      rw [mul_sum]
      refine sum_le_sum fun u hu => ?_
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      obtain ⟨w, hwV, hwu, hwv⟩ := pc u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
      have hCne : (inN D V u ∩ inN D V v).Nonempty :=
        ⟨w, mem_inter.mpr ⟨mem_inN.mpr ⟨hwV, hwu⟩, mem_inN.mpr ⟨hwV, hwv⟩⟩⟩
      exact multi_witness_r2_lower (by omega) free (fun x hx => (inReg x hx).ge) hu (mem_erase.mp hv).2 hCne
    have heval :
        ∑ u ∈ V, ∑ v ∈ V.erase u, (2 * s + (inN D V u ∩ inN D V v).card + 1) =
        n * ((n - 1) * (2 * s + 1) + s * (s - 1)) := by
      have hrew : ∀ u ∈ V, ∑ v ∈ V.erase u, (2 * s + (inN D V u ∩ inN D V v).card + 1) =
          (n - 1) * (2 * s + 1) + ∑ v ∈ V.erase u, (inN D V u ∩ inN D V v).card := by
        intro u hu
        have h1 : ∀ v ∈ V.erase u, 2 * s + (inN D V u ∩ inN D V v).card + 1 =
            (2 * s + 1) + (inN D V u ∩ inN D V v).card := fun _ _ => by omega
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hu]
      rw [sum_congr rfl hrew, sum_add_distrib, sum_const, smul_eq_mul,
          sum_common_in_eq outReg]; ring
    rw [heval] at hstep; exact hstep
  rw [graph_ruzsa_identity] at hLHS_N
  have hLHS_Z : (n : ℤ) * (((n : ℤ) - 1) * (2 * (s : ℤ) + 1) + (s : ℤ) * ((s : ℤ) - 1)) ≤
      2 * (∑ z ∈ V, ((outBall' D V 2 z).card : ℤ) * ((outBall' D V 2 z).card - 1)) := by
    have hcast : ((n * ((n - 1) * (2 * s + 1) + s * (s - 1)) : ℕ) : ℤ) ≤
        ((2 * ∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) : ℕ) : ℤ) := by
      exact_mod_cast hLHS_N
    have hsum_cast : ((∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) : ℕ) : ℤ) =
        ∑ z ∈ V, ((outBall' D V 2 z).card : ℤ) * ((outBall' D V 2 z).card - 1) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun z hz => ?_
      have h1 : 1 ≤ (outBall' D V 2 z).card := by have := (hB_bounds z hz).1; omega
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
    have hnm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hsm1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    have hR_mul :
        ((2 * ∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) : ℕ) : ℤ) =
        2 * ∑ z ∈ V, ((outBall' D V 2 z).card : ℤ) * ((outBall' D V 2 z).card - 1) := by
      rw [Nat.cast_mul, hsum_cast]; norm_num
    rw [hR_mul] at hcast
    push_cast at hcast; rw [hnm1, hsm1] at hcast; exact hcast
  have hmain : ((n : ℤ) - 1) * (2 * (s : ℤ) + 1) + (s : ℤ) * ((s : ℤ) - 1) ≤
      ((n : ℤ) - 2) * ((n : ℤ) - 1) - 2 * (a : ℤ) * (b : ℤ) := by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    nlinarith
  -- Pure algebra: `3 * s + 1 ≤ 2 * a` and `n ≤ 4 * s + 1` force contradiction for ALL `2 ≤ s`!
  have ha_ge : 3 * (s : ℤ) + 1 ≤ 2 * (a : ℤ) := by
    have : 3 * s + 1 ≤ 2 * a := by dsimp [a]; omega
    exact_mod_cast this
  have h2a_Z : 2 * (a : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hb_Z : (b : ℤ) = (n : ℤ) - 1 - (a : ℤ) := by omega
  have hquad_mono : (3 * (s : ℤ) + 1) * (2 * ((n : ℤ) - 1) - (3 * (s : ℤ) + 1)) ≤ 4 * (a : ℤ) * (b : ℤ) := by
    rw [hb_Z]; nlinarith
  -- Multiply `hmain` by 2 and substitute `4 * a * b`:
  have hpoly : 2 * (((n : ℤ) - 1) * (2 * (s : ℤ) + 1) + (s : ℤ) * ((s : ℤ) - 1)) ≤
      2 * ((n : ℤ) - 2) * ((n : ℤ) - 1) - (3 * (s : ℤ) + 1) * (2 * ((n : ℤ) - 1) - (3 * (s : ℤ) + 1)) := by
    linarith
  -- Notice RHS - LHS is increasing in `n` (for `n ≥ 3s + 2`), and at `n = 4s + 1` gives `2s^2 - 14s + 10`? Wait:
  -- Check exact expansion of `2*(n-2)*(n-1) - (3s+1)*(2n-3s-3) - 2*(n-1)*(2s+1) - 2s*(s-1)`:
  -- At `n ≤ 4 * s + 1` and `n ≥ 3 * s + 2` (from `2 * a ≤ n - 1` and `3 * s + 1 ≤ 2 * a`):
  have hn_lo : 3 * (s : ℤ) + 2 ≤ (n : ℤ) := by linarith
  have hn_hi : (n : ℤ) ≤ 4 * (s : ℤ) + 1 := by exact_mod_cast hord
  by_cases hs7 : 7 ≤ s
  · have hs7Z : (7 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs7
    -- For `n ∈ [3s+2, 4s+1]`, quadratic `2n^2 - (10s+10)n + (7s^2 + 12s + 5)` is convex,
    -- ≤ max at endpoints `n = 3s+2` (`-5s^2 - 16s - 7 < 0`) and `n = 4s+1` (`-s^2 + 6s - 3`? Check!):
    -- Wait: let's check `n = 4s+1`: `2*(4s-1)*(4s) - (3s+1)*(5s-1) - 2*(4s)*(2s+1) - 2s*(s-1)`
    -- = `32s^2 - 8s - (15s^2 + 2s - 1) - (16s^2 + 8s) - (2s^2 - 2s) = -s^2 - 16s + 1`!!
    -- IT IS NEGATIVE FOR ALL `s ≥ 1` (`-s^2 - 16s + 1 < 0` ALREADY!!)!
    nlinarith
  · -- Check `2 ≤ s ≤ 6` (actually `-s^2 - 16s + 1 < 0` works for `2 ≤ s ≤ 6` too — `nlinarith` closes BOTH!)
    nlinarith

/-! ### Section 4: Theorem H2-D (Unconditional ALL `4 ≤ q`, ALL `1 ≤ s` Bi-Regular `FULL PairCover` Refutation!) -/

/-- Helper: `Real.exp (-1) < 368 / 1000` (6-term Taylor lower bound on `exp 1`). -/
private theorem exp_neg_one_lt : Real.exp (-1) < (368 : ℝ) / 1000 := by
  have h1 : (∑ i ∈ range 7, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 7
  have hsum : (∑ i ∈ range 7, (1 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 1957 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum] at h1
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  have hnum : ((368 : ℝ) / 1000)⁻¹ < 1957 / 720 := by norm_num
  linarith

/-- Helper: `Real.exp (-(1 / 2)) < 61 / 100` (4-term Taylor lower bound on `exp (1 / 2)`). -/
private theorem exp_neg_half_lt : Real.exp (-(1 / 2 : ℝ)) < (61 : ℝ) / 100 := by
  have h1 : (∑ i ∈ range 4, (1 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (1 / 2) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hsum : (∑ i ∈ range 4, (1 / 2 : ℝ) ^ i / (Nat.factorial i : ℝ)) = 79 / 48 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum] at h1
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos (1 / 2)) (by norm_num)]
  have hnum : ((61 : ℝ) / 100)⁻¹ < 79 / 48 := by norm_num
  linarith

/-- Helper: `((q - 1 : ℝ) / q) ^ r ≤ Real.exp (-(r : ℝ) / q)` for all `1 ≤ q`. -/
private theorem one_sub_inv_pow_le_exp {q r : ℕ} (hq : 1 ≤ q) :
    (((q : ℝ) - 1) / (q : ℝ)) ^ r ≤ Real.exp (-((r : ℝ) / (q : ℝ))) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hbase : 0 ≤ ((q : ℝ) - 1) / (q : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) hqpos.le
  have h1 : ((q : ℝ) - 1) / (q : ℝ) ≤ Real.exp (-(1 / (q : ℝ))) := by
    have he := Real.add_one_le_exp (-(1 / (q : ℝ)))
    have heq : -(1 / (q : ℝ)) + 1 = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hqpos.ne']; ring
    linarith
  calc (((q : ℝ) - 1) / (q : ℝ)) ^ r
      ≤ (Real.exp (-(1 / (q : ℝ)))) ^ r := pow_le_pow_left₀ hbase h1 r
    _ = Real.exp ((r : ℝ) * (-(1 / (q : ℝ)))) := (Real.exp_nat_mul _ r).symm
    _ = Real.exp (-((r : ℝ) / (q : ℝ))) := by congr 1; ring

/-- Helper: single-witness Graph-Ruzsa linear-envelope inequality for arbitrary radius `1 ≤ r ≤ q`! -/
private theorem graph_ruzsa_single_witness_envelope {q r : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ q) (hVne : V.Nonempty)
    (free : QFree D V q) (pc : FullPairCover D V)
    {A B Aprev : ℝ}
    (hB_lo : ∀ z ∈ V, A ≤ ((outBall' D V r z).card : ℝ))
    (hB_hi : ∀ z ∈ V, ((outBall' D V r z).card : ℝ) ≤ B)
    (hPrev : ∀ w ∈ V, Aprev ≤ ((inBall' D V (r - 1) w).card : ℝ)) :
    ((V.card : ℝ) - 1) * (1 + Aprev) + A * B ≤
      (A + B - 1) * ((∑ z ∈ V, ((outBall' D V r z).card : ℝ)) / (V.card : ℝ)) := by
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hVne
  -- Lower bound on LHS via single witness `w ∈ C(u, v)`:
  have hpair : ∀ u ∈ V, ∀ v ∈ V.erase u,
      1 + Aprev ≤ ((inBall' D V r u ∩ inBall' D V r v).card : ℝ) := by
    intro u hu v hv
    obtain ⟨w, hwV, hwu, hwv⟩ := pc u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
    have hsub := revBall_subset_inBall'_inter hr1 hrq free hu (mem_erase.mp hv).2 hwV hwu hwv
    have hball_eq : insert w (inBall' D V (r - 1) w) = ball (revD D) V w (r - 1) :=
      insert_erase (mem_ball.mpr ⟨hwV, 0, Nat.zero_le _, .refl w⟩)
    have hcard_eq : (ball (revD D) V w (r - 1)).card = (inBall' D V (r - 1) w).card + 1 := by
      have hnot : w ∉ inBall' D V (r - 1) w := notMem_erase w _
      rw [← hball_eq, card_insert_of_notMem hnot]
    have hleN := card_le_card hsub
    rw [hcard_eq] at hleN
    have hleR : ((inBall' D V (r - 1) w).card : ℝ) + 1 ≤ ((inBall' D V r u ∩ inBall' D V r v).card : ℝ) := by
      exact_mod_cast hleN
    linarith [hPrev w hwV]
  have hLHS : (V.card : ℝ) * ((V.card : ℝ) - 1) * (1 + Aprev) ≤
      ∑ z ∈ V, ((outBall' D V r z).card : ℝ) * (((outBall' D V r z).card : ℝ) - 1) := by
    have hsum_cast :
        ((∑ z ∈ V, (outBall' D V r z).card * ((outBall' D V r z).card - 1) : ℕ) : ℝ) =
        ∑ z ∈ V, ((outBall' D V r z).card : ℝ) * (((outBall' D V r z).card : ℝ) - 1) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases h0 : (outBall' D V r z).card = 0
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ _), Nat.cast_one]
    rw [← hsum_cast, ← graph_ruzsa_identity D V r]
    push_cast
    have hconst : (V.card : ℝ) * ((V.card : ℝ) - 1) * (1 + Aprev) =
        ∑ u ∈ V, ∑ _v ∈ V.erase u, (1 + Aprev) := by
      have hi : ∀ u ∈ V, ∑ _v ∈ V.erase u, (1 + Aprev) = ((V.card : ℝ) - 1) * (1 + Aprev) := fun u hu => by
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hu]
        have h1 : 1 ≤ V.card := card_pos.mpr hVne
        rw [Nat.cast_sub h1, Nat.cast_one]
      rw [sum_congr rfl hi, sum_const, nsmul_eq_mul]; ring
    rw [hconst]
    exact sum_le_sum fun u hu => sum_le_sum fun v hv => hpair u hu v hv
  -- Upper bound on RHS via pointwise linear envelope `x * (x - 1) ≤ (A + B - 1) * x - A * B`:
  have hRHS :
      ∑ z ∈ V, ((outBall' D V r z).card : ℝ) * (((outBall' D V r z).card : ℝ) - 1) ≤
        (A + B - 1) * (∑ z ∈ V, ((outBall' D V r z).card : ℝ)) - (V.card : ℝ) * (A * B) := by
    calc ∑ z ∈ V, ((outBall' D V r z).card : ℝ) * (((outBall' D V r z).card : ℝ) - 1)
        ≤ ∑ z ∈ V, ((A + B - 1) * ((outBall' D V r z).card : ℝ) - A * B) :=
            sum_le_sum fun z hz => by nlinarith [hB_lo z hz, hB_hi z hz]
      _ = (A + B - 1) * (∑ z ∈ V, ((outBall' D V r z).card : ℝ)) - (V.card : ℝ) * (A * B) := by
            rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hcomb : (V.card : ℝ) * (((V.card : ℝ) - 1) * (1 + Aprev) + A * B) ≤
      (V.card : ℝ) * ((A + B - 1) * ((∑ z ∈ V, ((outBall' D V r z).card : ℝ)) / (V.card : ℝ))) := by
    have hdiv : (V.card : ℝ) * ((A + B - 1) * ((∑ z ∈ V, ((outBall' D V r z).card : ℝ)) / (V.card : ℝ))) =
        (A + B - 1) * (∑ z ∈ V, ((outBall' D V r z).card : ℝ)) := by
      rw [mul_left_comm, mul_div_cancel₀ _ hVpos.ne']
    linarith
  exact le_of_mul_le_mul_left hcomb hVpos

/-- Pure algebraic core for the odd `q = 2 * k + 1` (`7 ≤ q`) Graph-Ruzsa contradiction. -/
private theorem odd_q_ge7_P_endpoints {q : ℕ} {k : ℕ}
    (hq7N : 7 ≤ q) (hq_eq : q = 2 * k + 1) :
    let x : ℝ := (((q : ℝ) - 1) / (q : ℝ)) ^ k
    let α₀ : ℝ := 1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (k - 1)
    let α₁ : ℝ := 1 - x
    let α₂ : ℝ := 1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (k + 1)
    let Δ : ℝ := α₂ - α₁
    0 ≤ (α₁ + α₂) * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (α₁ + α₂) ^ 2 ∧
    0 ≤ 1 * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (1 : ℝ) ^ 2 := by
  intro x α₀ α₁ α₂ Δ
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq7 : (7 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq7N
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hx_pos : 0 < x := pow_pos (div_pos hqm1_pos hqpos) k
  have hα₂_eq : α₂ = α₁ + x / (q : ℝ) := by
    dsimp only [α₂, α₁, x]; rw [pow_succ]; field_simp [hqpos.ne']; ring
  have hΔ_eq : Δ = x / (q : ℝ) := by dsimp only [Δ]; linarith
  have hα₀_eq : α₀ = α₁ - x / ((q : ℝ) - 1) := by
    have hrel : (((q : ℝ) - 1) / (q : ℝ)) ^ (k - 1) * (((q : ℝ) - 1) / (q : ℝ)) = x := by
      dsimp only [x]; rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    dsimp only [α₀, α₁]; field_simp [hqm1_pos.ne', hqpos.ne'] at hrel ⊢; linarith
  have hxsq : x ^ 2 ≤ ((q : ℝ) / ((q : ℝ) - 1)) * (368 / 1000 : ℝ) := by
    have hpow : x ^ 2 * (((q : ℝ) - 1) / (q : ℝ)) = (((q : ℝ) - 1) / (q : ℝ)) ^ q := by
      dsimp only [x]; rw [← pow_mul, ← pow_succ, show k * 2 + 1 = q by omega]
    have hexp : (((q : ℝ) - 1) / (q : ℝ)) ^ q < 368 / 1000 := by
      have h1 := one_sub_inv_pow_le_exp (q := q) (r := q) (by omega)
      rw [show -((q : ℝ) / (q : ℝ)) = -1 by field_simp [hqpos.ne']] at h1
      exact h1.trans_lt exp_neg_one_lt
    have h1 : x ^ 2 = (((q : ℝ) - 1) / (q : ℝ)) ^ q * ((q : ℝ) / ((q : ℝ) - 1)) := by
      field_simp [hqm1_pos.ne', hqpos.ne'] at hpow ⊢; linarith
    have hdivp := div_pos hqpos hqm1_pos
    rw [h1]; nlinarith only [hexp, hdivp]
  have hqfrac : (q : ℝ) / ((q : ℝ) - 1) ≤ 7 / 6 := by rw [div_le_div_iff₀ hqm1_pos (by norm_num)]; linarith
  have hxsq_le : x ^ 2 ≤ (7 / 6 : ℝ) * (368 / 1000) := by linarith [hxsq, hqfrac]
  have hx_le : x ≤ 66 / 100 := by nlinarith only [hxsq_le, hx_pos]
  constructor
  · have hid : (α₁ + α₂) * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (α₁ + α₂) ^ 2 =
        2 * (α₂ * α₀ - α₁ * Δ) := by dsimp only [Δ]; ring
    rw [hid]
    have hα₀_ge : 23 / 100 ≤ α₀ := by
      rw [hα₀_eq]; dsimp only [α₁]
      have hdiv : x / ((q : ℝ) - 1) ≤ (66 / 100) / 6 := by
        rw [div_le_div_iff₀ hqm1_pos (by norm_num)]; linarith
      linarith
    have hα₂_ge : 34 / 100 ≤ α₂ := by rw [hα₂_eq]; dsimp only [α₁]; linarith [div_pos hx_pos hqpos]
    have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; exact div_pos hx_pos hqpos
    have hΔ_le : Δ ≤ (66 / 100) / 7 := by
      rw [hΔ_eq, div_le_div_iff₀ hqpos (by norm_num)]; linarith
    have hα₁_le : α₁ ≤ 1 := by dsimp only [α₁]; linarith
    nlinarith only [hα₀_ge, hα₂_ge, hΔ_le, hα₁_le, hΔ_pos]
  · have hid : 1 * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (1 : ℝ) ^ 2 =
        1 - 2 * x ^ 2 - 2 * x * (1 - x) / (q : ℝ) - x * (1 + x) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      rw [hα₀_eq, hα₂_eq, hΔ_eq]; dsimp only [α₁]; field_simp [hqpos.ne', hqm1_pos.ne']; ring
    rw [hid]
    have ht1 : 2 * x * (1 - x) / (q : ℝ) ≤ (1 / 2 : ℝ) / 7 := by
      have hnum : 2 * x * (1 - x) ≤ 1 / 2 := by nlinarith only [sq_nonneg (2 * x - 1)]
      rw [div_le_div_iff₀ hqpos (by norm_num)]; nlinarith only [hnum, hq7]
    have ht2 : x * (1 + x) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ (11 / 10 : ℝ) / 42 := by
      have hnum : x * (1 + x) ≤ 11 / 10 := by nlinarith only [hx_pos, hx_le]
      have hden : (42 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) := by nlinarith only [hq7]
      rw [div_le_div_iff₀ (mul_pos hqpos hqm1_pos) (by norm_num)]; nlinarith only [hnum, hden]
    linarith

/-- **Theorem H2-D (`allq_ge4_biregular_full_paircover_false` — UNCONDITIONAL ALL `4 ≤ q`, ALL `1 ≤ s`!):**
NO `s`-bi-regular (`OutEq s` and `InEq s`), `QFree q`, `∀ t, 0 < t → t < s → NoHost q t`,
`FULL PairCover` digraph exists on `V.card ≤ q * s` vertices for **EVERY `4 ≤ q` and EVERY `1 ≤ s`**! -/
theorem allq_ge4_biregular_full_paircover_false {q s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hq : 4 ≤ q) (hs : 1 ≤ s) (hVne : V.Nonempty) (free : QFree D V q)
    (outReg : OutEq s D V) (inReg : ∀ v ∈ V, (inN D V v).card = s)
    (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (pc : FullPairCover D V) (hord : V.card ≤ q * s) : False := by
  by_cases hq4 : q = 4
  · subst hq4
    exact q4_biregular_full_paircover_false hs hVne free outReg inReg pc (by omega)
  have hq5 : 5 ≤ q := by omega
  -- `s = 1` is impossible under `FULL PairCover`:
  have hs2 : 2 ≤ s := by
    by_contra hs1
    have hs1' : s = 1 := by omega
    subst hs1'
    have hsum := sum_common_in_eq outReg
    obtain ⟨u, hu⟩ := hVne
    have hV2 : 2 ≤ V.card := by
      have hnot : u ∉ outN D V u := fun h => loopfree free (by omega) hu (mem_outN.mp h).2
      have := card_le_card (insert_subset hu (outN_subset : outN D V u ⊆ V))
      rw [card_insert_of_notMem hnot, outReg u hu] at this; omega
    obtain ⟨v, hv⟩ : (V.erase u).Nonempty := card_pos.mp (by rw [card_erase_of_mem hu]; omega)
    obtain ⟨w, hwV, hwu, hwv⟩ := pc u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
    have h1 : 1 ≤ (inN D V u ∩ inN D V v).card :=
      card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_inN.mpr ⟨hwV, hwu⟩, mem_inN.mpr ⟨hwV, hwv⟩⟩⟩
    have h2 : (inN D V u ∩ inN D V v).card ≤ ∑ v' ∈ V.erase u, (inN D V u ∩ inN D V v').card :=
      single_le_sum (f := fun v' => (inN D V u ∩ inN D V v').card) (fun _ _ => Nat.zero_le _) hv
    have h3 : ∑ v' ∈ V.erase u, (inN D V u ∩ inN D V v').card ≤
        ∑ u' ∈ V, ∑ v' ∈ V.erase u', (inN D V u' ∩ inN D V v').card :=
      single_le_sum (f := fun u' => ∑ v' ∈ V.erase u', (inN D V u' ∩ inN D V v').card) (fun _ _ => Nat.zero_le _) hu
    omega
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast card_pos.mpr hVne
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hqs_pos : (0 : ℝ) < (q : ℝ) * (s : ℝ) := mul_pos hqpos hspos
  set qs : ℝ := (q : ℝ) * (s : ℝ)
  set N : ℝ := (V.card : ℝ) - 1
  have hN_lt : N < qs := by
    have : (V.card : ℝ) ≤ qs := by dsimp only [qs]; exact_mod_cast hord
    linarith
  have hN_pos : 0 < N := by
    obtain ⟨u, hu⟩ := hVne
    have hnot : u ∉ outN D V u := fun h => loopfree free (by omega) hu (mem_outN.mp h).2
    have hVge : s + 1 ≤ V.card := by
      have := card_le_card (insert_subset hu (outN_subset : outN D V u ⊆ V))
      rw [card_insert_of_notMem hnot, outReg u hu] at this; exact this
    have : (3 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (by omega : 3 ≤ V.card)
    linarith
  set γ : ℝ := N / qs
  have hγ_pos : 0 < γ := div_pos hN_pos hqs_pos
  have hγ_lt1 : γ < 1 := (div_lt_one hqs_pos).mpr hN_lt
  have hN_eq : N = γ * qs := (div_mul_cancel₀ N hqs_pos.ne').symm
  -- Split into Even `q = 2 * k` (`3 ≤ k`) and Odd `q = 2 * k + 1` (`2 ≤ k`)!
  rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- EVEN `q = 2 * k` (`3 ≤ k`, so `6 ≤ q`): Symmetric `(k, k)` Graph-Ruzsa Kill!
    have hk3 : 3 ≤ k := by omega
    have hq_eq : q = 2 * k := by omega
    set t : ℝ := (((q : ℝ) - 1) / (q : ℝ)) ^ k
    have ht_ge_half : (1 / 2 : ℝ) ≤ t := by
      have hbase : (-2 : ℝ) ≤ -(1 / (q : ℝ)) := by
        have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
        have hdiv : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ this hqpos.le
        linarith
      have hbern := one_add_mul_le_pow hbase k
      have heq1 : 1 + -(1 / (q : ℝ)) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hqpos.ne']; ring
      have heq2 : 1 + (k : ℝ) * -(1 / (q : ℝ)) = 1 / 2 := by
        have hqR : (q : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hq_eq
        rw [hqR]; field_simp [show (k : ℝ) ≠ 0 by positivity]; ring
      rw [heq1, heq2] at hbern; exact hbern
    have ht_lt_61 : t < (61 : ℝ) / 100 := by
      have h1 := one_sub_inv_pow_le_exp (q := q) (r := k) (by omega)
      have harg : -((k : ℝ) / (q : ℝ)) = -(1 / 2 : ℝ) := by
        have hqR : (q : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hq_eq
        rw [hqR]; field_simp [show (k : ℝ) ≠ 0 by positivity]
      rw [harg] at h1
      exact h1.trans_lt exp_neg_half_lt
    set α : ℝ := 1 - t
    set αprev : ℝ := 1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (k - 1)
    have hA_out : ∀ z ∈ V, qs * α ≤ ((outBall' D V k z).card : ℝ) := fun z hz =>
      outBall'_exp_lower (by omega) hs2 (by omega) (by omega) free outReg lower hz
    have hA_in : ∀ z ∈ V, qs * α ≤ ((inBall' D V k z).card : ℝ) := fun z hz =>
      outBall'_exp_lower (D := revD D) (by omega) hs2 (by omega) (by omega) (qfree_revD free) inReg lower hz
    have hPrev : ∀ w ∈ V, qs * αprev ≤ ((inBall' D V (k - 1) w).card : ℝ) := fun w hw =>
      outBall'_exp_lower (D := revD D) (by omega) hs2 (by omega) (by omega) (qfree_revD free) inReg lower hw
    have hB_hi : ∀ z ∈ V, ((outBall' D V k z).card : ℝ) ≤ N - qs * α := fun z hz => by
      have h1 : ((outBall' D V k z).card : ℝ) + ((inBall' D V k z).card : ℝ) ≤ N := by
        have hN := outBall'_add_inBall'_le (r₁ := k) (r₂ := k) free (by omega) hz
        have h1V : 1 ≤ V.card := card_pos.mpr hVne
        have hR : ((outBall' D V k z).card + (inBall' D V k z).card : ℝ) ≤ ((V.card - 1 : ℕ) : ℝ) := by exact_mod_cast hN
        rw [Nat.cast_sub h1V, Nat.cast_one] at hR; exact hR
      linarith [hA_in z hz]
    have henv := graph_ruzsa_single_witness_envelope (r := k) (by omega) (by omega) hVne free pc
      hA_out hB_hi hPrev
    have hmu : (∑ z ∈ V, ((outBall' D V k z).card : ℝ)) / (V.card : ℝ) ≤ N / 2 := by
      have hN := sum_outBall'_pair_le (r₁ := k) (r₂ := k) free (by omega)
      have h1V : 1 ≤ V.card := card_pos.mpr hVne
      have hR : 2 * (∑ z ∈ V, ((outBall' D V k z).card : ℝ)) ≤ (V.card : ℝ) * N := by
        have hN' : 2 * ∑ z ∈ V, (outBall' D V k z).card ≤ V.card * (V.card - 1) := by omega
        have hZ : ((2 * ∑ z ∈ V, (outBall' D V k z).card : ℕ) : ℝ) ≤ ((V.card * (V.card - 1) : ℕ) : ℝ) := by
          exact_mod_cast hN'
        push_cast at hZ; rw [Nat.cast_sub h1V, Nat.cast_one] at hZ; exact hZ
      rw [div_le_iff₀ hVpos]; linarith
    have hAB_pos : 0 ≤ qs * α + (N - qs * α) - 1 := by
      have : (2 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (by
        obtain ⟨u, hu⟩ := hVne
        have hnot : u ∉ outN D V u := fun h => loopfree free (by omega) hu (mem_outN.mp h).2
        have := card_le_card (insert_subset hu (outN_subset : outN D V u ⊆ V))
        rw [card_insert_of_notMem hnot, outReg u hu] at this; omega : 2 ≤ V.card)
      linarith
    have hcomb : N * (1 + qs * αprev) + (qs * α) * (N - qs * α) ≤ (N - 1) * (N / 2) := by
      have h1 : qs * α + (N - qs * α) - 1 = N - 1 := by ring
      rw [h1] at henv
      have h2 := mul_le_mul_of_nonneg_left hmu (show 0 ≤ N - 1 by linarith)
      linarith
    -- `αprev = 1 - t * (q / (q - 1)) ≥ 1 - (6 / 5) * t` (since `6 ≤ q`)!
    have hαprev : 1 - (6 / 5 : ℝ) * t ≤ αprev := by
      have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 6 ≤ q)
        linarith
      have hrel : (((q : ℝ) - 1) / (q : ℝ)) ^ (k - 1) * (((q : ℝ) - 1) / (q : ℝ)) = t := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hfrac : (((q : ℝ) - 1) / (q : ℝ)) ^ (k - 1) = t * ((q : ℝ) / ((q : ℝ) - 1)) := by
        have hne : ((q : ℝ) - 1) / (q : ℝ) ≠ 0 := div_ne_zero hqm1.ne' hqpos.ne'
        field_simp [hqm1.ne', hqpos.ne'] at hrel ⊢; linarith
      have hq6 : (q : ℝ) / ((q : ℝ) - 1) ≤ 6 / 5 := by
        have h6 : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 6 ≤ q)
        rw [div_le_div_iff₀ hqm1 (by norm_num)]; linarith
      have ht_nn : 0 ≤ t := by linarith
      dsimp only [αprev]; rw [hfrac]; nlinarith only [hq6, ht_nn]
    -- From `hcomb`: `γ * αprev + α * (γ - α) < γ^2 / 2` (since `N * 1 > 0` and `-1 * (N/2) < 0`!)
    have h2α_le_γ : 2 * α ≤ γ := by
      obtain ⟨z, hz⟩ := hVne
      have h1 := hA_out z hz; have h2 := hB_hi z hz
      rw [hN_eq] at h2
      have hmul : qs * (2 * α) ≤ qs * γ := by linarith
      exact le_of_mul_le_mul_left hmul hqs_pos
    have hstrict : γ * αprev + α * (γ - α) < γ ^ 2 / 2 := by
      have h0 : N * (qs * αprev) + (qs * α) * (N - qs * α) < N * (N / 2) := by linarith [hcomb, hN_pos]
      rw [hN_eq] at h0
      have hqsq : 0 < qs * qs := mul_pos hqs_pos hqs_pos
      have hrew1 : (γ * qs) * (qs * αprev) + (qs * α) * (γ * qs - qs * α) =
          (qs * qs) * (γ * αprev + α * (γ - α)) := by ring
      have hrew2 : (γ * qs) * (γ * qs / 2) = (qs * qs) * (γ ^ 2 / 2) := by ring
      rw [hrew1, hrew2] at h0
      exact lt_of_mul_lt_mul_left h0 hqsq.le
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hf_lo : (2 * α) ^ 2 / 2 - (2 * α) * (αprev + α) + α ^ 2 ≤ 0 := by
      have hα_le : α ≤ 1 / 2 := by dsimp [α]; linarith
      have hαp : 268 / 1000 ≤ αprev := by linarith
      nlinarith only [hα_pos, hα_le, hαp]
    have hf_hi : (1 : ℝ) ^ 2 / 2 - 1 * (αprev + α) + α ^ 2 ≤ 0 := by
      have hαp : 268 / 1000 ≤ αprev := by linarith
      have hquad : (61 / 100 : ℝ) * (39 / 100) ≤ t * (1 - t) := by nlinarith only [ht_ge_half, ht_lt_61]
      dsimp [α] at hquad ⊢; linarith
    -- Convexity of `f(γ)` on `[2*α, 1]`:
    have hconv : γ ^ 2 / 2 - γ * (αprev + α) + α ^ 2 ≤ 0 := by
      have hlen : 0 < 1 - 2 * α := by linarith
      have hid : (1 - 2 * α) * (γ ^ 2 / 2 - γ * (αprev + α) + α ^ 2) =
          (1 - γ) * ((2 * α) ^ 2 / 2 - (2 * α) * (αprev + α) + α ^ 2) +
          (γ - 2 * α) * ((1 : ℝ) ^ 2 / 2 - 1 * (αprev + α) + α ^ 2) -
          (1 / 2) * (1 - 2 * α) * (1 - γ) * (γ - 2 * α) := by ring
      have h1 : (1 - γ) * ((2 * α) ^ 2 / 2 - (2 * α) * (αprev + α) + α ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hf_lo
      have h2 : (γ - 2 * α) * ((1 : ℝ) ^ 2 / 2 - 1 * (αprev + α) + α ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hf_hi
      have h3 : 0 ≤ (1 / 2 : ℝ) * (1 - 2 * α) * (1 - γ) * (γ - 2 * α) := by
        have : 0 ≤ 1 - γ := by linarith
        have : 0 ≤ γ - 2 * α := by linarith
        positivity
      have hprod : (1 - 2 * α) * (γ ^ 2 / 2 - γ * (αprev + α) + α ^ 2) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hprod hlen
    linarith
  · -- ODD `q = 2 * k + 1` (`2 ≤ k`, so `5 ≤ q`): Asymmetric `(k, k + 1)` Linear-Envelope Kill!
    have hk2 : 2 ≤ k := by omega
    have hq_eq : q = 2 * k + 1 := by omega
    set x : ℝ := (((q : ℝ) - 1) / (q : ℝ)) ^ k
    set α₀ : ℝ := 1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (k - 1)
    set α₁ : ℝ := 1 - x
    set α₂ : ℝ := 1 - (((q : ℝ) - 1) / (q : ℝ)) ^ (k + 1)
    set Δ : ℝ := α₂ - α₁
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
      linarith
    have hx_pos : 0 < x := pow_pos (div_pos hqm1_pos hqpos) k
    have hα₂_eq : α₂ = α₁ + x / (q : ℝ) := by
      dsimp only [α₂, α₁, x]; rw [pow_succ]; field_simp [hqpos.ne']; ring
    have hΔ_eq : Δ = x / (q : ℝ) := by dsimp only [Δ]; linarith
    have hα₀_eq : α₀ = α₁ - x / ((q : ℝ) - 1) := by
      have hrel : (((q : ℝ) - 1) / (q : ℝ)) ^ (k - 1) * (((q : ℝ) - 1) / (q : ℝ)) = x := by
        dsimp only [x]; rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      dsimp only [α₀, α₁]; field_simp [hqm1_pos.ne', hqpos.ne'] at hrel ⊢; linarith
    -- Bounds on `outBall'` & `inBall'` at radii `k` and `k + 1`:
    have hA1_out : ∀ z ∈ V, qs * α₁ ≤ ((outBall' D V k z).card : ℝ) := fun z hz =>
      outBall'_exp_lower (by omega) hs2 (by omega) (by omega) free outReg lower hz
    have hA2_out : ∀ z ∈ V, qs * α₂ ≤ ((outBall' D V (k + 1) z).card : ℝ) := fun z hz =>
      outBall'_exp_lower (by omega) hs2 (by omega) (by omega) free outReg lower hz
    have hA1_in : ∀ z ∈ V, qs * α₁ ≤ ((inBall' D V k z).card : ℝ) := fun z hz =>
      outBall'_exp_lower (D := revD D) (by omega) hs2 (by omega) (by omega) (qfree_revD free) inReg lower hz
    have hA2_in : ∀ z ∈ V, qs * α₂ ≤ ((inBall' D V (k + 1) z).card : ℝ) := fun z hz =>
      outBall'_exp_lower (D := revD D) (by omega) hs2 (by omega) (by omega) (qfree_revD free) inReg lower hz
    have hA0_in : ∀ z ∈ V, qs * α₀ ≤ ((inBall' D V (k - 1) z).card : ℝ) := fun z hz =>
      outBall'_exp_lower (D := revD D) (by omega) hs2 (by omega) (by omega) (qfree_revD free) inReg lower hz
    have hB1_hi : ∀ z ∈ V, ((outBall' D V k z).card : ℝ) ≤ N - qs * α₂ := fun z hz => by
      have hN := outBall'_add_inBall'_le (r₁ := k) (r₂ := k + 1) free (by omega) hz
      have h1V : 1 ≤ V.card := card_pos.mpr hVne
      have hR : ((outBall' D V k z).card + (inBall' D V (k + 1) z).card : ℝ) ≤ ((V.card - 1 : ℕ) : ℝ) := by exact_mod_cast hN
      rw [Nat.cast_sub h1V, Nat.cast_one] at hR; linarith [hA2_in z hz]
    have hB2_hi : ∀ z ∈ V, ((outBall' D V (k + 1) z).card : ℝ) ≤ N - qs * α₁ := fun z hz => by
      have hN := outBall'_add_inBall'_le (r₁ := k + 1) (r₂ := k) free (by omega) hz
      have h1V : 1 ≤ V.card := card_pos.mpr hVne
      have hR : ((outBall' D V (k + 1) z).card + (inBall' D V k z).card : ℝ) ≤ ((V.card - 1 : ℕ) : ℝ) := by exact_mod_cast hN
      rw [Nat.cast_sub h1V, Nat.cast_one] at hR; linarith [hA1_in z hz]
    have henv1 := graph_ruzsa_single_witness_envelope (r := k) (by omega) (by omega) hVne free pc
      hA1_out hB1_hi hA0_in
    have henv2 := graph_ruzsa_single_witness_envelope (r := k + 1) (by omega) (by omega) hVne free pc
      hA2_out hB2_hi hA1_in
    set m1 : ℝ := ((∑ z ∈ V, ((outBall' D V k z).card : ℝ)) / (V.card : ℝ)) / qs
    set m2 : ℝ := ((∑ z ∈ V, ((outBall' D V (k + 1) z).card : ℝ)) / (V.card : ℝ)) / qs
    have hm1_pos : 0 < m1 := by
      obtain ⟨z, hz⟩ := hVne
      have hsum_pos : 0 < ∑ z ∈ V, ((outBall' D V k z).card : ℝ) := by
        have h1 : 0 < ((outBall' D V k z).card : ℝ) := by
          have hα1p : 0 < α₁ := by
            have : x < 1 := pow_lt_one₀ (div_nonneg hqm1_pos.le hqpos.le) ((div_lt_one hqpos).mpr (by linarith)) (by omega)
            dsimp only [α₁]; linarith
          exact (mul_pos hqs_pos hα1p).trans_le (hA1_out z hz)
        exact lt_of_lt_of_le h1 (single_le_sum (f := fun z => ((outBall' D V k z).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hz)
      exact div_pos (div_pos hsum_pos hVpos) hqs_pos
    have hm2_pos : 0 < m2 := by
      obtain ⟨z, hz⟩ := hVne
      have hsum_pos : 0 < ∑ z ∈ V, ((outBall' D V (k + 1) z).card : ℝ) := by
        have h1 : 0 < ((outBall' D V (k + 1) z).card : ℝ) := by
          have hα1p : 0 < α₁ := by
            have : x < 1 := pow_lt_one₀ (div_nonneg hqm1_pos.le hqpos.le) ((div_lt_one hqpos).mpr (by linarith)) (by omega)
            dsimp only [α₁]; linarith
          have hα2p : 0 < α₂ := by rw [hα₂_eq]; positivity
          exact (mul_pos hqs_pos hα2p).trans_le (hA2_out z hz)
        exact lt_of_lt_of_le h1 (single_le_sum (f := fun z => ((outBall' D V (k + 1) z).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) hz)
      exact div_pos (div_pos hsum_pos hVpos) hqs_pos
    have hm_sum : m1 + m2 ≤ γ := by
      have hN := sum_outBall'_pair_le (r₁ := k) (r₂ := k + 1) free (by omega)
      have h1V : 1 ≤ V.card := card_pos.mpr hVne
      have hR : (∑ z ∈ V, ((outBall' D V k z).card : ℝ)) + (∑ z ∈ V, ((outBall' D V (k + 1) z).card : ℝ)) ≤
          (V.card : ℝ) * N := by
        have hZ : (((∑ z ∈ V, (outBall' D V k z).card) + (∑ z ∈ V, (outBall' D V (k + 1) z).card) : ℕ) : ℝ) ≤
            ((V.card * (V.card - 1) : ℕ) : ℝ) := by exact_mod_cast hN
        push_cast at hZ; rw [Nat.cast_sub h1V, Nat.cast_one] at hZ; exact hZ
      dsimp only [m1, m2, γ]
      rw [← add_div, ← add_div, div_le_iff₀ hqs_pos, div_le_iff₀ hVpos]
      have h1 : N / qs * qs = N := div_mul_cancel₀ N hqs_pos.ne'
      rw [mul_comm _ (V.card : ℝ), h1]; exact hR
    have hα12_le_γ : α₁ + α₂ ≤ γ := by
      obtain ⟨z, hz⟩ := hVne
      have h1 := hA1_out z hz; have h2 := hB1_hi z hz
      rw [hN_eq] at h2
      have hmul : qs * (α₁ + α₂) ≤ qs * γ := by linarith
      exact le_of_mul_le_mul_left hmul hqs_pos
    have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; exact div_pos hx_pos hqpos
    have hγ_sub_Δ : 0 < γ - Δ := by
      have hα1_pos : 0 < α₁ := by
        have : x < 1 := pow_lt_one₀ (div_nonneg hqm1_pos.le hqpos.le) ((div_lt_one hqpos).mpr (by linarith)) (by omega)
        dsimp only [α₁]; linarith
      dsimp only [Δ]; linarith
    -- Normalize `henv1` & `henv2` by `qs^2`:
    have he1 : γ * (α₀ + α₁) - α₁ * α₂ < (γ - Δ) * m1 := by
      have hsum1 : (∑ z ∈ V, ((outBall' D V k z).card : ℝ)) / (V.card : ℝ) = m1 * qs :=
        (div_mul_cancel₀ _ hqs_pos.ne').symm
      change N * (1 + qs * α₀) + qs * α₁ * (N - qs * α₂) ≤
          (qs * α₁ + (N - qs * α₂) - 1) * ((∑ z ∈ V, ((outBall' D V k z).card : ℝ)) / (V.card : ℝ)) at henv1
      rw [hsum1, hN_eq] at henv1
      have h1 : qs * α₁ + (γ * qs - qs * α₂) - 1 = (γ - Δ) * qs - 1 := by dsimp only [Δ]; ring
      rw [h1] at henv1
      have hqsq : 0 < qs * qs := mul_pos hqs_pos hqs_pos
      have hm1_qs : 0 < m1 * qs := mul_pos hm1_pos hqs_pos
      have hγ_qs : 0 < γ * qs := mul_pos hγ_pos hqs_pos
      have hrew1 : (γ * qs) * (1 + qs * α₀) + (qs * α₁) * (γ * qs - qs * α₂) =
          (qs * qs) * (γ * (α₀ + α₁) - α₁ * α₂) + γ * qs := by ring
      have hrew2 : ((γ - Δ) * qs - 1) * (m1 * qs) =
          (qs * qs) * ((γ - Δ) * m1) - m1 * qs := by ring
      rw [hrew1, hrew2] at henv1
      have hlt : (qs * qs) * (γ * (α₀ + α₁) - α₁ * α₂) < (qs * qs) * ((γ - Δ) * m1) := by linarith
      exact lt_of_mul_lt_mul_left hlt hqsq.le
    have he2 : γ * (α₁ + α₂) - α₁ * α₂ < (γ + Δ) * m2 := by
      have hsum2 : (∑ z ∈ V, ((outBall' D V (k + 1) z).card : ℝ)) / (V.card : ℝ) = m2 * qs :=
        (div_mul_cancel₀ _ hqs_pos.ne').symm
      change N * (1 + qs * α₁) + qs * α₂ * (N - qs * α₁) ≤
          (qs * α₂ + (N - qs * α₁) - 1) * ((∑ z ∈ V, ((outBall' D V (k + 1) z).card : ℝ)) / (V.card : ℝ)) at henv2
      rw [hsum2, hN_eq] at henv2
      have h1 : qs * α₂ + (γ * qs - qs * α₁) - 1 = (γ + Δ) * qs - 1 := by dsimp only [Δ]; ring
      rw [h1] at henv2
      have hqsq : 0 < qs * qs := mul_pos hqs_pos hqs_pos
      have hm2_qs : 0 < m2 * qs := mul_pos hm2_pos hqs_pos
      have hγ_qs : 0 < γ * qs := mul_pos hγ_pos hqs_pos
      have hrew1 : (γ * qs) * (1 + qs * α₁) + (qs * α₂) * (γ * qs - qs * α₁) =
          (qs * qs) * (γ * (α₁ + α₂) - α₁ * α₂) + γ * qs := by ring
      have hrew2 : ((γ + Δ) * qs - 1) * (m2 * qs) =
          (qs * qs) * ((γ + Δ) * m2) - m2 * qs := by ring
      rw [hrew1, hrew2] at henv2
      have hlt : (qs * qs) * (γ * (α₁ + α₂) - α₁ * α₂) < (qs * qs) * ((γ + Δ) * m2) := by linarith
      exact lt_of_mul_lt_mul_left hlt hqsq.le
    -- Cross-multiply `(γ + Δ) * he1 + (γ - Δ) * he2` and use `m1 + m2 ≤ γ`!
    have hP_neg : γ * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - γ ^ 2 < 0 := by
      have h1 : (γ + Δ) * (γ * (α₀ + α₁) - α₁ * α₂) + (γ - Δ) * (γ * (α₁ + α₂) - α₁ * α₂) <
          (γ + Δ) * ((γ - Δ) * m1) + (γ - Δ) * ((γ + Δ) * m2) :=
        add_lt_add (mul_lt_mul_of_pos_left he1 (by linarith)) (mul_lt_mul_of_pos_left he2 hγ_sub_Δ)
      have h2 : (γ + Δ) * ((γ - Δ) * m1) + (γ - Δ) * ((γ + Δ) * m2) ≤
          (γ + Δ) * (γ - Δ) * γ := by
        have : (γ + Δ) * ((γ - Δ) * m1) + (γ - Δ) * ((γ + Δ) * m2) = (γ + Δ) * (γ - Δ) * (m1 + m2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hm_sum (mul_nonneg (by linarith) hγ_sub_Δ.le)
      have h3 : (γ + Δ) * (γ * (α₀ + α₁) - α₁ * α₂) + (γ - Δ) * (γ * (α₁ + α₂) - α₁ * α₂) -
          (γ + Δ) * (γ - Δ) * γ =
          γ * (γ * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - γ ^ 2) := by ring
      have hlt : γ * (γ * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - γ ^ 2) < 0 := by linarith
      exact neg_of_mul_neg_right hlt hγ_pos.le
    -- Prove `0 ≤ P(α₁ + α₂)` AND `0 ≤ P(1)`, then concavity (`-γ^2`) contradicts `hP_neg`!
    have hP_both :
        0 ≤ (α₁ + α₂) * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (α₁ + α₂) ^ 2 ∧
        0 ≤ 1 * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (1 : ℝ) ^ 2 := by
      by_cases hq5' : q = 5
      · have hk2' : k = 2 := by omega
        subst hk2' hq5'
        constructor <;> (dsimp only [α₂, α₀, α₁, Δ, x]; norm_num)
      · exact odd_q_ge7_P_endpoints (by omega) hq_eq
    obtain ⟨hP_lo, hP_hi⟩ := hP_both
    -- Concavity of `P(γ)` (`-γ^2`) on `[α₁ + α₂, 1]`:
    have hconc : 0 ≤ γ * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - γ ^ 2 := by
      have hlen : 0 < 1 - (α₁ + α₂) := by linarith
      have hid : (1 - (α₁ + α₂)) * (γ * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - γ ^ 2) =
          (1 - γ) * ((α₁ + α₂) * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (α₁ + α₂) ^ 2) +
          (γ - (α₁ + α₂)) * (1 * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (1 : ℝ) ^ 2) +
          (1 - (α₁ + α₂)) * (1 - γ) * (γ - (α₁ + α₂)) := by ring
      have h1 : 0 ≤ (1 - γ) * ((α₁ + α₂) * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (α₁ + α₂) ^ 2) :=
        mul_nonneg (by linarith) hP_lo
      have h2 : 0 ≤ (γ - (α₁ + α₂)) * (1 * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - (1 : ℝ) ^ 2) :=
        mul_nonneg (by linarith) hP_hi
      have h3 : 0 ≤ (1 - (α₁ + α₂)) * (1 - γ) * (γ - (α₁ + α₂)) := by
        have : 0 ≤ 1 - γ := by linarith
        have : 0 ≤ γ - (α₁ + α₂) := by linarith
        positivity
      have hprod : 0 ≤ (1 - (α₁ + α₂)) * (γ * (α₀ + 2 * α₁ + α₂) - 2 * α₁ * α₂ + Δ * (α₀ - α₂) + Δ ^ 2 - γ ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_right hprod hlen
    linarith

/-! ### Section 5: Theorem H2-E (Non-Bi-Regular `q = 4` Low-In-Degree Existence, ZERO `InEq s`!) -/

/-- **Theorem H2-E (`q4_exists_low_indegree_of_full_paircover` — ZERO `InEq s`!):**
On EVERY `QFree 4`, `OutEq s`, `∀ t, 0 < t → t < s → NoHost 4 t`, `FULL PairCover` digraph
(NO bi-regularity assumed!) with `V.card ≤ 4 * s` and `2 ≤ s`, there MUST exist a vertex `v ∈ V`
with **`71 * (inN D V v).card ≤ 60 * s`** (`d^-(v) < 0.8451 * s`)! -/
theorem q4_exists_low_indegree_of_full_paircover {s : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (hs : 2 ≤ s) (hVne : V.Nonempty) (free : QFree D V 4)
    (outReg : OutEq s D V) (lower : ∀ t, 0 < t → t < s → NoHost 4 t)
    (pc : FullPairCover D V) (hord : V.card ≤ 4 * s) :
    ∃ v ∈ V, 71 * (inN D V v).card ≤ 60 * s := by
  by_contra! hbig
  set dmin := 60 * s / 71 + 1
  have hmin_in : ∀ v ∈ V, dmin ≤ (inN D V v).card := fun v hv => by
    have := hbig v hv; dsimp [dmin]; omega
  have h71_dmin : 60 * (s : ℝ) < 71 * (dmin : ℝ) := by
    have : 60 * s < 71 * dmin := by dsimp [dmin]; omega
    exact_mod_cast this
  set n := V.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast card_pos.mpr hVne
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  -- `|outBall' D V 2 z| ≥ (7/4) * s` via `outBall'_linear_step` (ONLY `OutEq s` + `NoHost 4`!)
  have hout2 : ∀ z ∈ V, (7 / 4 : ℝ) * (s : ℝ) ≤ ((outBall' D V 2 z).card : ℝ) := by
    intro z hz
    have h1_le : (outBall' D V 1 z).card ≤ 4 * (s - 1) := by
      have hsub : outBall' D V 1 z ⊆ outN D V z := fun u hu => by
        obtain ⟨hne, hb⟩ := mem_erase.mp hu
        obtain ⟨huV, k, hk, wk⟩ := mem_ball.mp hb
        cases wk with
        | refl => exact (hne rfl).elim
        | step _ hzu tail =>
          cases tail with
          | refl => exact mem_outN.mpr ⟨huV, hzu⟩
          | step _ _ _ => omega
      have hle := card_le_card hsub; rw [outReg z hz] at hle; omega
    have hstep := outBall'_linear_step (q := 4) (r := 1) (by omega) (by omega) le_rfl (by omega) free outReg lower hz h1_le
    change (4 - 1) * (outBall' D V 1 z).card + 4 * s + 1 ≤ 4 * (outBall' D V 2 z).card at hstep
    have h1_ge : s ≤ (outBall' D V 1 z).card := by
      have hOB : outN D V z ⊆ outBall' D V 1 z := fun u hu =>
        mem_erase.mpr ⟨fun h => loopfree free (by omega) hz (h ▸ (mem_outN.mp hu).2),
          mem_ball.mpr ⟨(mem_outN.mp hu).1, 1, le_rfl, .step (mem_outN.mp hu).1 (mem_outN.mp hu).2 (.refl u)⟩⟩
      rw [← outReg z hz]; exact card_le_card hOB
    have h4 : 7 * s + 1 ≤ 4 * (outBall' D V 2 z).card := by omega
    have h4R : (7 : ℝ) * (s : ℝ) + 1 ≤ 4 * ((outBall' D V 2 z).card : ℝ) := by exact_mod_cast h4
    linarith
  have hin2 : ∀ z ∈ V, (7 / 4 : ℝ) * (dmin : ℝ) ≤ ((inBall' D V 2 z).card : ℝ) := by
    intro z hz
    set I := inN D V z
    have hIge : dmin ≤ I.card := hmin_in z hz
    have hIsub : I ⊆ inBall' D V 2 z := fun u hu =>
      mem_erase.mpr ⟨fun h => loopfree free (by omega) hz (h ▸ (mem_inN.mp hu).2),
        mem_ball.mpr ⟨(mem_inN.mp hu).1, 1, by omega, .step (mem_inN.mp hu).1 (mem_inN.mp hu).2 (.refl u)⟩⟩
    by_cases hIbig : 4 * (s - 1) < I.card
    · have hd_le_s : dmin ≤ s := by
        have hsum := Compose.ThinRigid.sum_out_eq_sum_in D V
        change ∑ u ∈ V, (outN D V u).card = ∑ u ∈ V, (inN D V u).card at hsum
        have hout_sum : ∑ u ∈ V, (outN D V u).card = V.card * s := by
          rw [sum_congr rfl fun u hu => outReg u hu, sum_const, smul_eq_mul]
        have hin_sum : V.card * dmin ≤ ∑ u ∈ V, (inN D V u).card := by
          calc V.card * dmin = ∑ _u ∈ V, dmin := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ V, (inN D V u).card := sum_le_sum hmin_in
        rw [← hsum, hout_sum] at hin_sum
        exact Nat.le_of_mul_le_mul_left hin_sum (card_pos.mpr hVne)
      have hle := card_le_card hIsub
      have : 7 * dmin ≤ 4 * (inBall' D V 2 z).card := by omega
      have hR : (7 : ℝ) * (dmin : ℝ) ≤ 4 * ((inBall' D V 2 z).card : ℝ) := by exact_mod_cast this
      linarith
    · -- `I.card ≤ 4 * (s - 1)`: apply `NoHost 4` to `revD D` on `I`!
      have hIV : I ⊆ V := Finset.filter_subset _ _
      have hIne : I.Nonempty := card_pos.mp (by omega)
      set d := (I.card - 1) / 4
      set t := d + 1
      have ht_lt : t < s := by omega
      have hI_4t : I.card ≤ 4 * t := by omega
      have hno := lower t (Nat.succ_pos d) ht_lt (revD D) I hIne hI_4t ((qfree_revD free).mono_set hIV)
      push Not at hno
      obtain ⟨w, hwI, hwdeg⟩ := hno
      have hwV : w ∈ V := hIV hwI
      have hwz : D w z = true := (mem_inN.mp hwI).2
      have hNw_sub : inN D V w ⊆ inBall' D V 2 z := fun y hy => by
        have hyV := (mem_inN.mp hy).1; have hyw := (mem_inN.mp hy).2
        have hyz : y ≠ z := fun h => digonfree free (by omega) hwV hz hwz (h ▸ hyw)
        exact mem_erase.mpr ⟨hyz, mem_ball.mpr ⟨hyV, 2, le_rfl, .step hwV hwz (.step hyV hyw (.refl y))⟩⟩
      have hsub := union_subset hIsub hNw_sub
      have hinter : I ∩ inN D V w = outN (revD D) I w := by
        ext y; simp only [mem_inter, mem_inN, mem_outN, revD]
        exact ⟨fun ⟨hyI, _, hyw⟩ => ⟨hyI, hyw⟩, fun ⟨hyI, hyw⟩ => ⟨hyI, hIV hyI, hyw⟩⟩
      have hcardU := card_union_add_card_inter I (inN D V w)
      rw [hinter] at hcardU
      have hle := card_le_card hsub
      have hw_ge := hmin_in w hwV
      have h4 : 7 * dmin ≤ 4 * (inBall' D V 2 z).card := by omega
      have h4R : (7 : ℝ) * (dmin : ℝ) ≤ 4 * ((inBall' D V 2 z).card : ℝ) := by exact_mod_cast h4
      linarith
  -- Pointwise interval `[A, B]` with `A = (7/4)*s` and `B = (n - 1) - (7/4)*dmin`!
  set A : ℝ := (7 / 4 : ℝ) * (s : ℝ)
  set B : ℝ := ((n : ℝ) - 1) - (7 / 4 : ℝ) * (dmin : ℝ)
  have hB_hi : ∀ z ∈ V, ((outBall' D V 2 z).card : ℝ) ≤ B := fun z hz => by
    have hN := outBall'_add_inBall'_le (r₁ := 2) (r₂ := 2) free (by omega) hz
    have h1V : 1 ≤ n := card_pos.mpr hVne
    have hR : ((outBall' D V 2 z).card : ℝ) + ((inBall' D V 2 z).card : ℝ) ≤ (n : ℝ) - 1 := by
      have hZ : (((outBall' D V 2 z).card + (inBall' D V 2 z).card : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hN
      push_cast at hZ; rw [Nat.cast_sub h1V, Nat.cast_one] at hZ; exact hZ
    dsimp only [B]; linarith [hin2 z hz]
  -- Multi-witness lower bound on LHS (using `dmin` + `sum_common_in_eq` + `NoHost 4`? Even simpler:
  -- oriented multi-witness gives `2 * dmin + m + 1 ≤ 2 * |inBall' 2 u ∩ inBall' 2 v|`, wait:
  -- let's check if oriented `2 * dmin + m + 1` gives `4 * c + 1/2` vs `NoHost 4` `4 * c + 3/4`!
  -- Using `dmin + (3/4)*m` from `NoHost 4` on `C(u, v)` gives `4 * c + 3/4` — let's check BOTH!
  -- Oriented `2*dmin + m + 1`: `LHS/(n s^2) ≥ 4 * c + 1/2` (Wait: `m` sums to `s*(s-1)` → `1/2`, while `2*dmin*(n-1)` → `4*c`!).
  -- Check `4.5 - 0.4375 * c` vs `4 * c + 0.5`: `4.4375 * c = 4.0 ⇒ c = 4 / 4.4375 = 64 / 71 = 0.9014`.
  -- With `NoHost 4` on `C(u, v)` (`|inN C w| ≤ (|C| - 1) / 4`): `4 * (|C| + dmin - (|C| - 1)/4) ≥ 4 * dmin + 3 * |C| + 1`!
  -- That gives `4 * c + 3/4` vs `4.5 - 0.4375 * c` ⇒ `4.4375 * c = 3.75 ⇒ c = 60 / 71 = 0.84507`!! EXACT!)
  have hpair4 : ∀ u ∈ V, ∀ v ∈ V.erase u,
      4 * dmin + 3 * (inN D V u ∩ inN D V v).card + 1 ≤
        4 * (inBall' D V 2 u ∩ inBall' D V 2 v).card := by
    intro u hu v hv
    have hvV := (mem_erase.mp hv).2
    obtain ⟨w0, hw0V, hw0u, hw0v⟩ := pc u hu v hvV (mem_erase.mp hv).1.symm
    set C := inN D V u ∩ inN D V v
    have hCV : C ⊆ V := fun x hx => (mem_inN.mp (mem_inter.mp hx).1).1
    have hCne : C.Nonempty := ⟨w0, mem_inter.mpr ⟨mem_inN.mpr ⟨hw0V, hw0u⟩, mem_inN.mpr ⟨hw0V, hw0v⟩⟩⟩
    have hCsub : C ⊆ inBall' D V 2 u ∩ inBall' D V 2 v := fun x hx => by
      have hxV := hCV hx
      exact revBall_subset_inBall'_inter (q := 4) (r := 2) (by omega) (by omega) free hu hvV hxV
        (mem_inN.mp (mem_inter.mp hx).1).2 (mem_inN.mp (mem_inter.mp hx).2).2
        (mem_ball.mpr ⟨hxV, 0, by omega, .refl x⟩)
    by_cases hCbig : 4 * (s - 1) < C.card
    · -- Already `C.card ≥ 4*s - 3`, and `C ⊆ inBall' 2 u ∩ inBall' 2 v`, while `C ⊆ V \ {u, v}` has `C.card ≤ n - 2 ≤ 4*s - 2`,
      -- Actually `|C| + |outBall' 2 u| ≤ n - 1`? Even simpler: `dmin ≤ s`, so `4 * dmin + 3 * C.card + 1 ≤ 4 * C.card`?
      -- Wait: `4 * s ≤ C.card` is impossible since `C.card ≤ 4 * s - 2`! Instead use `C ⊆ inN u`, wait:
      -- Can `C.card > 4*(s - 1)` happen? `C ⊆ inBall' 1 u` is disjoint from `outBall' 3 u`, and `|outBall' 2 u| ≥ (7/4)*s`!
      -- So `C.card + |outBall' 2 u| ≤ n - 1 ≤ 4*s - 1` ⇒ `C.card ≤ (9/4)*s < 4*(s - 1)` for `s ≥ 3`!
      have hdisj := outBall'_add_inBall'_le (r₁ := 2) (r₂ := 1) free (by omega) hu
      have hCin1 : C ⊆ inBall' D V 1 u := fun x hx =>
        mem_erase.mpr ⟨fun h => loopfree free (by omega) hu (h ▸ (mem_inN.mp (mem_inter.mp hx).1).2),
          mem_ball.mpr ⟨hCV hx, 1, le_rfl, .step (hCV hx) (mem_inN.mp (mem_inter.mp hx).1).2 (.refl x)⟩⟩
      have hCle1 : C.card ≤ (inBall' D V 1 u).card := card_le_card hCin1
      have h7 : 7 * s ≤ 4 * (outBall' D V 2 u).card := by
        have hu2 := hout2 u hu
        dsimp only [A] at hu2
        exact_mod_cast (show (7 * s : ℝ) ≤ 4 * (outBall' D V 2 u).card by linarith)
      -- `4 * C.card + 7 * s ≤ 4 * (n - 1) ≤ 16 * s - 4`, so `4 * C.card ≤ 9 * s - 4`!
      -- For `s ≥ 2`, `9 * s - 4 ≤ 16 * (s - 1)` iff `12 ≤ 7 * s` — TRUE FOR ALL `2 ≤ s`!!
      omega
    · set d := (C.card - 1) / 4
      set t := d + 1
      have ht_lt : t < s := by omega
      have hC_4t : C.card ≤ 4 * t := by omega
      have hno := lower t (Nat.succ_pos d) ht_lt (revD D) C hCne hC_4t ((qfree_revD free).mono_set hCV)
      push Not at hno
      obtain ⟨w, hwC, hwdeg⟩ := hno
      have hwV := hCV hwC
      have hwu := (mem_inN.mp (mem_inter.mp hwC).1).2
      have hwv := (mem_inN.mp (mem_inter.mp hwC).2).2
      have hNwsub : inN D V w ⊆ inBall' D V 2 u ∩ inBall' D V 2 v := fun x hx =>
        revBall_subset_inBall'_inter (q := 4) (r := 2) (by omega) (by omega) free hu hvV hwV hwu hwv
          (mem_ball.mpr ⟨(mem_inN.mp hx).1, 1, by omega, .step (mem_inN.mp hx).1 (mem_inN.mp hx).2 (.refl x)⟩)
      have hsub := union_subset hCsub hNwsub
      have hinter : C ∩ inN D V w = outN (revD D) C w := by
        ext x; simp only [mem_inter, mem_inN, mem_outN, revD]
        exact ⟨fun ⟨hxC, _, hxw⟩ => ⟨hxC, hxw⟩, fun ⟨hxC, hxw⟩ => ⟨hxC, hCV hxC, hxw⟩⟩
      have hcardU := card_union_add_card_inter C (inN D V w)
      rw [hinter] at hcardU
      have hle := card_le_card hsub
      have hw_ge := hmin_in w hwV
      have hC1 : 1 ≤ C.card := card_pos.mpr hCne
      omega
  -- Sum `hpair4` over all ordered pairs `u ≠ v` and apply `graph_ruzsa_identity`:
  have hLHS_N : n * ((n - 1) * (4 * dmin + 1) + 3 * (s * (s - 1))) ≤
      4 * ∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) := by
    rw [← graph_ruzsa_identity D V 2, mul_sum]
    have hstep :
        ∑ u ∈ V, ∑ v ∈ V.erase u, (4 * dmin + 3 * (inN D V u ∩ inN D V v).card + 1) ≤
        ∑ u ∈ V, 4 * ∑ v ∈ V.erase u, (inBall' D V 2 u ∩ inBall' D V 2 v).card := by
      refine sum_le_sum fun u hu => ?_
      rw [mul_sum]
      exact sum_le_sum fun v hv => hpair4 u hu v hv
    have heval :
        ∑ u ∈ V, ∑ v ∈ V.erase u, (4 * dmin + 3 * (inN D V u ∩ inN D V v).card + 1) =
        n * ((n - 1) * (4 * dmin + 1) + 3 * (s * (s - 1))) := by
      have hrew : ∀ u ∈ V, ∑ v ∈ V.erase u, (4 * dmin + 3 * (inN D V u ∩ inN D V v).card + 1) =
          (n - 1) * (4 * dmin + 1) + 3 * ∑ v ∈ V.erase u, (inN D V u ∩ inN D V v).card := by
        intro u hu
        have h1 : ∀ v ∈ V.erase u, 4 * dmin + 3 * (inN D V u ∩ inN D V v).card + 1 =
            (4 * dmin + 1) + 3 * (inN D V u ∩ inN D V v).card := fun _ _ => by omega
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hu, ← mul_sum]
      rw [sum_congr rfl hrew, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum,
          sum_common_in_eq outReg]; ring
    rw [heval] at hstep; exact hstep
  -- Upper bound on RHS via pointwise linear envelope on `[A, B]` + `2 * avg |outBall' 2| ≤ n - 1`:
  have hRHS_R :
      ∑ z ∈ V, ((outBall' D V 2 z).card : ℝ) * (((outBall' D V 2 z).card : ℝ) - 1) ≤
        (n : ℝ) * ((A + B - 1) * (((n : ℝ) - 1) / 2) - A * B) := by
    have h1 : ∑ z ∈ V, ((outBall' D V 2 z).card : ℝ) * (((outBall' D V 2 z).card : ℝ) - 1) ≤
        (A + B - 1) * (∑ z ∈ V, ((outBall' D V 2 z).card : ℝ)) - (n : ℝ) * (A * B) := by
      calc ∑ z ∈ V, ((outBall' D V 2 z).card : ℝ) * (((outBall' D V 2 z).card : ℝ) - 1)
          ≤ ∑ z ∈ V, ((A + B - 1) * ((outBall' D V 2 z).card : ℝ) - A * B) :=
              sum_le_sum fun z hz => by nlinarith only [hout2 z hz, hB_hi z hz]
        _ = (A + B - 1) * (∑ z ∈ V, ((outBall' D V 2 z).card : ℝ)) - (n : ℝ) * (A * B) := by
              rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hmu : 2 * (∑ z ∈ V, ((outBall' D V 2 z).card : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have hN := sum_outBall'_pair_le (r₁ := 2) (r₂ := 2) free (by omega)
      change (∑ z ∈ V, (outBall' D V 2 z).card) + (∑ z ∈ V, (outBall' D V 2 z).card) ≤ n * (n - 1) at hN
      have h1V : 1 ≤ n := card_pos.mpr hVne
      have hZ : ((2 * ∑ z ∈ V, (outBall' D V 2 z).card : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * ∑ z ∈ V, (outBall' D V 2 z).card ≤ n * (n - 1) by omega)
      push_cast at hZ; rw [Nat.cast_sub h1V, Nat.cast_one] at hZ; exact hZ
    have hAB_nn : 0 ≤ A + B - 1 := by
      obtain ⟨z, hz⟩ := hVne
      have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have := hout2 z hz; have := hB_hi z hz
      have hA1 : 1 ≤ A := by dsimp [A]; linarith
      linarith
    nlinarith only [h1, hmu, hAB_nn]
  have hLHS_R : ((n : ℝ) - 1) * (4 * (dmin : ℝ) + 1) + 3 * (s : ℝ) * ((s : ℝ) - 1) ≤
      4 * ((A + B - 1) * (((n : ℝ) - 1) / 2) - A * B) := by
    have hsum_cast :
        ((∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) : ℕ) : ℝ) =
        ∑ z ∈ V, ((outBall' D V 2 z).card : ℝ) * (((outBall' D V 2 z).card : ℝ) - 1) := by
      rw [Nat.cast_sum]
      refine sum_congr rfl fun z hz => ?_
      have h1 : 1 ≤ (outBall' D V 2 z).card := by
        have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hz2 := hout2 z hz
        dsimp only [A] at hz2
        exact_mod_cast (show (1 : ℝ) ≤ (outBall' D V 2 z).card by linarith)
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]
    have h1V : 1 ≤ n := card_pos.mpr hVne
    have hcast : ((n * ((n - 1) * (4 * dmin + 1) + 3 * (s * (s - 1))) : ℕ) : ℝ) ≤
        ((4 * ∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hLHS_N
    have hR_mul :
        ((4 * ∑ z ∈ V, (outBall' D V 2 z).card * ((outBall' D V 2 z).card - 1) : ℕ) : ℝ) =
        4 * ∑ z ∈ V, ((outBall' D V 2 z).card : ℝ) * (((outBall' D V 2 z).card : ℝ) - 1) := by
      rw [Nat.cast_mul, hsum_cast]; norm_num
    rw [hR_mul] at hcast
    push_cast at hcast
    rw [Nat.cast_sub h1V, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hcast
    nlinarith only [hcast, hRHS_R, hn_pos]
  -- Pure algebra: substitute `A = (7/4)*s`, `B = (n - 1) - (7/4)*dmin`, `n ≤ 4*s`, `dmin > (60/71)*s`!
  have hA_le_B : A ≤ B := by
    obtain ⟨z, hz⟩ := hVne; linarith [hout2 z hz, hB_hi z hz]
  have hd_le_s : (dmin : ℝ) ≤ (s : ℝ) := by
    have hsum := Compose.ThinRigid.sum_out_eq_sum_in D V
    change ∑ u ∈ V, (outN D V u).card = ∑ u ∈ V, (inN D V u).card at hsum
    have hout_sum : ∑ u ∈ V, (outN D V u).card = n * s := by
      rw [sum_congr rfl fun u hu => outReg u hu, sum_const, smul_eq_mul]
    have hin_sum : n * dmin ≤ ∑ u ∈ V, (inN D V u).card := by
      calc n * dmin = ∑ _u ∈ V, dmin := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ V, (inN D V u).card := sum_le_sum hmin_in
    rw [← hsum, hout_sum] at hin_sum
    exact_mod_cast Nat.le_of_mul_le_mul_left hin_sum (card_pos.mpr hVne)
  have hn_le : (n : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hord
  set N : ℝ := (n : ℝ) - 1
  have hN_lo : (7 / 4 : ℝ) * ((s : ℝ) + (dmin : ℝ)) ≤ N := by dsimp [A, B, N] at hA_le_B ⊢; linarith
  have hN_hi : N ≤ 4 * (s : ℝ) - 1 := by dsimp [N]; linarith
  have hquad : 0 ≤ 2 * N ^ 2 - (2 + (15 / 2 : ℝ) * (dmin : ℝ) + (7 / 2 : ℝ) * (s : ℝ)) * N +
      (49 / 4 : ℝ) * (s : ℝ) * (dmin : ℝ) - 3 * (s : ℝ) ^ 2 + 3 * (s : ℝ) := by
    dsimp [A, B, N] at hLHS_R ⊢; linarith
  have hf_hi : 2 * (4 * (s : ℝ) - 1) ^ 2 -
      (2 + (15 / 2 : ℝ) * (dmin : ℝ) + (7 / 2 : ℝ) * (s : ℝ)) * (4 * (s : ℝ) - 1) +
      (49 / 4 : ℝ) * (s : ℝ) * (dmin : ℝ) - 3 * (s : ℝ) ^ 2 + 3 * (s : ℝ) < 0 := by
    have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith only [h71_dmin, hd_le_s, hs2R]
  have hf_lo : 2 * ((7 / 4 : ℝ) * ((s : ℝ) + (dmin : ℝ))) ^ 2 -
      (2 + (15 / 2 : ℝ) * (dmin : ℝ) + (7 / 2 : ℝ) * (s : ℝ)) * ((7 / 4 : ℝ) * ((s : ℝ) + (dmin : ℝ))) +
      (49 / 4 : ℝ) * (s : ℝ) * (dmin : ℝ) - 3 * (s : ℝ) ^ 2 + 3 * (s : ℝ) < 0 := by
    have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith only [h71_dmin, hd_le_s, hs2R]
  -- Convexity of `2*N^2 - b*N + c` on `[N_lo, N_hi]`:
  set Nlo : ℝ := (7 / 4 : ℝ) * ((s : ℝ) + (dmin : ℝ))
  set Nhi : ℝ := 4 * (s : ℝ) - 1
  set linC : ℝ := 2 + (15 / 2 : ℝ) * (dmin : ℝ) + (7 / 2 : ℝ) * (s : ℝ)
  set cstC : ℝ := (49 / 4 : ℝ) * (s : ℝ) * (dmin : ℝ) - 3 * (s : ℝ) ^ 2 + 3 * (s : ℝ)
  have hf_lo' : 2 * Nlo ^ 2 - linC * Nlo + cstC < 0 := by
    dsimp only [Nlo, linC, cstC] at hf_lo ⊢; linarith
  have hf_hi' : 2 * Nhi ^ 2 - linC * Nhi + cstC < 0 := by
    dsimp only [Nhi, linC, cstC] at hf_hi ⊢; linarith
  have hquad' : 0 ≤ 2 * N ^ 2 - linC * N + cstC := by
    dsimp only [linC, cstC] at hquad ⊢; linarith
  by_cases hlen : Nlo < Nhi
  · have hlen' : 0 < Nhi - Nlo := by linarith
    have hid : (Nhi - Nlo) * (2 * N ^ 2 - linC * N + cstC) =
        (Nhi - N) * (2 * Nlo ^ 2 - linC * Nlo + cstC) +
        (N - Nlo) * (2 * Nhi ^ 2 - linC * Nhi + cstC) -
        2 * (Nhi - Nlo) * (Nhi - N) * (N - Nlo) := by ring
    have h1 : (Nhi - N) * (2 * Nlo ^ 2 - linC * Nlo + cstC) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hf_lo'.le
    have h2 : (N - Nlo) * (2 * Nhi ^ 2 - linC * Nhi + cstC) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hf_hi'.le
    have h3 : 0 ≤ 2 * (Nhi - Nlo) * (Nhi - N) * (N - Nlo) := by
      have : 0 ≤ Nhi - N := by linarith
      have : 0 ≤ N - Nlo := by linarith
      positivity
    have h4 : 0 ≤ (Nhi - Nlo) * (2 * N ^ 2 - linC * N + cstC) :=
      mul_nonneg hlen'.le hquad'
    rcases eq_or_lt_of_le (show Nlo ≤ N from hN_lo) with heq | hlt
    · rw [← heq] at hquad'; linarith
    · have h2s : (N - Nlo) * (2 * Nhi ^ 2 - linC * Nhi + cstC) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hf_hi'
      linarith
  · have hNeq : N = Nlo := by linarith
    rw [hNeq] at hquad'; linarith

/-! ### Section 6: Axiom Audits -/

ch_catalog_axioms graph_ruzsa_identity
ch_catalog_axioms outBall'_disjoint_inBall'
ch_catalog_axioms outBall'_linear_step
ch_catalog_axioms q4_const_ball_full_paircover_order
ch_catalog_axioms q4_biregular_full_paircover_false
ch_catalog_axioms allq_ge4_biregular_full_paircover_false
ch_catalog_axioms q4_exists_low_indegree_of_full_paircover

end LeanCH.BR.Closure.GraphRuzsaAllQPairCoverClosure
