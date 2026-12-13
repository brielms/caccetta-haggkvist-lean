import checkpoints.direct_capstone.DirectCH.DomPriceStructure

/-! # `2-PATH-LOCK` and Unconditional All-`q` Reduction `STAR+(q) ⇒ ONE-VEC-CH(q) ⇒ CH(q)`

This module establishes two major structural advances on top of `DomPriceStructure`:

1. **`2-PATH-LOCK` (`twoPathLock`, `twoPathLock_sum`, `maxFree_mem_J_fourCycle`):**
   On every maximal 3-free digraph `D`, every nonnegative pair `(x, h)` satisfying even the
   one-sided monotone inequality `E x ≤ A h` obeys
   `∀ b a, (b ≠ a ∧ ¬ D b a ∧ ¬ D a b) → x(O_a ∩ I_b) + h(I_b) + h_b ≤ ∑ h`,
   and every arc `u → b` entering an inclusion-minimal head `b ∈ J` lies on a directed 4-cycle
   `u → b → w → a → u` with `a ∈ E_b` and `u ∈ E_w`.

2. **Unconditional All-`q` Reduction `STAR+(q) ⇒ QuadOneVec(q) ⇒ Literal CH(q)` (`q ≥ 3`):**
   Define the weakened quadratic inequality `QuadOneVec q D`:
   `∀ x ≥ 0, (∀ j, 1 ≤ (Aᵀ x)_j) → (q - 2) (2 ∑ x - (∑ x)² / q) ≤ xᵀ E x`
   (homogeneous `ONE-VEC-CH(q)`).
   We prove unconditionally (requiring ONLY `IsQFree D q` and `MaxFree q D` — NO strong
   connectivity, NO `Rigid`, NO `J = V`, and NO 4-free case split!) that the limiting two-probability
   inequality `StarPlus q D`
   `∀ x ∈ Δ_V, ∃ y ∈ Δ_V, (q - 2) min_j (Aᵀ x)_j + (q - 2) max_{j ∈ J} (Aᵀ y)_j - xᵀ E y ≤ (q - 2) / q`
   (implied in 3 lines by the explicit two-price form `StarPlusYP q D` and equivalent via finite
   minimax `BR.FiniteDual` to the single-vertex dual form `StarPlusDual q D`:
   `∀ x ∈ Δ_V, ∀ h ∈ Δ_J, ∃ a ∈ V, (E x)_a - (q - 2) (A h)_a ≥ (q - 2) (min_j (Aᵀ x)_j - 1/q)`)
   implies `QuadOneVec q D` and hence full literal `CH.CaccettaHaggkvistConjecture`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open scoped BigOperators
open Finset BR.FiniteDual

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  {D : V → V → Prop} [DecidableRel D]

/-! ### Part 1: `2-PATH-LOCK` and Universal 4-Cycle Lemma for `J` -/

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
/-- In any maximal 3-free digraph, every distinct non-edge `(b, a)` has a 2-path `b → w → a`. -/
lemma maxFree3_nonEdge_twoPath (hf3 : IsQFree D 3) (hmax : DomPrices.MaxFree 3 D)
    {b a : V} (hne : b ≠ a) (hba : ¬ D b a) (hab : ¬ D a b) :
    ∃ w : V, D b w ∧ D w a := by
  let H : V → V → Prop := fun x y => D x y ∨ (x = a ∧ y = b)
  have hnot : ¬ IsQFree H 3 := fun hH =>
    hab (hmax H (fun _ _ h => Or.inl h) hH a b (Or.inr ⟨rfl, rfl⟩))
  have hcases : ∀ k u v, hasWalk H k u v →
      hasWalk D k u v ∨ ∃ r₁ r₂, r₁ + r₂ + 1 ≤ k ∧ hasWalk D r₁ u a ∧ hasWalk D r₂ b v := by
    intro k
    induction k with
    | zero => intro u v hw; exact Or.inl hw
    | succ k ih =>
      intro u v ⟨w, huw, hwv⟩
      rcases huw with hD | ⟨hua, hwb⟩
      · rcases ih w v hwv with hrest | ⟨r₁, r₂, hle, h1, h2⟩
        · exact Or.inl ⟨w, hD, hrest⟩
        · exact Or.inr ⟨r₁ + 1, r₂, by omega, ⟨w, hD, h1⟩, h2⟩
      · rw [hwb] at hwv
        rcases ih b v hwv with hrest | ⟨r₁, r₂, hle, _, h2⟩
        · exact Or.inr ⟨0, k, by omega, hua, hrest⟩
        · exact Or.inr ⟨0, r₂, by omega, hua, h2⟩
  have htrans : ∀ m n u v w, hasWalk D m u v → hasWalk D n v w → hasWalk D (m + n) u w := by
    intro m; induction m with
    | zero => intro n u v w h1 h2; rw [zero_add]; exact h1 ▸ h2
    | succ m ih =>
      intro n u v w ⟨x, hux, hxv⟩ h2
      rw [Nat.succ_add]; exact ⟨x, hux, ih n x v w hxv h2⟩
  unfold IsQFree at hnot
  push Not at hnot
  obtain ⟨k, hk1, hk3, u, hcyc⟩ := hnot
  rcases hcases k u u hcyc with hD | ⟨r₁, r₂, hle, h1, h2⟩
  · exact (hf3 k hk1 hk3 u hD).elim
  · have hwalk := htrans r₂ r₁ b u a h2 h1
    have hlen : r₂ + r₁ = 2 := by
      have hne0 : r₂ + r₁ ≠ 0 := by
        intro h0
        have hr1 : r₁ = 0 := by omega
        have hr2 : r₂ = 0 := by omega
        subst hr1; subst hr2
        exact hne (h2.trans h1)
      have hne1 : r₂ + r₁ ≠ 1 := by
        intro h1eq
        rw [h1eq] at hwalk
        obtain ⟨w, hbw, hwa⟩ := hwalk
        exact hba (hwa ▸ hbw)
      omega
    rw [hlen] at hwalk
    obtain ⟨w, hbw, x, hwx, hxa⟩ := hwalk
    exact ⟨w, hbw, hxa ▸ hwx⟩

/-- **`2-PATH-LOCK`:** On every maximal 3-free digraph `D`, if `x, h ≥ 0` satisfy `E x ≤ A h`,
then for every distinct non-edge `(b, a)`,
`x(O_a ∩ I_b) + h(I_b) + h_b ≤ ∑ h`. -/
theorem twoPathLock (hf3 : IsQFree D 3) (hmax : DomPrices.MaxFree 3 D)
    {x h : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 0 ≤ h i)
    (hpay : ∀ i, nonEdgeLoad D x i ≤ outLoad D h i)
    {b a : V} (hne : b ≠ a) (hba : ¬ D b a) (hab : ¬ D a b) :
    (∑ u ∈ outN D a ∩ inN D b, x u) + inLoad D h b + h b ≤ ∑ j : V, h j := by
  obtain ⟨w, hbw, hwa⟩ := maxFree3_nonEdge_twoPath hf3 hmax hne hba hab
  have h1 : (∑ u ∈ outN D a ∩ inN D b, x u) ≤ nonEdgeLoad D x w := by
    unfold nonEdgeLoad
    calc
      (∑ u ∈ outN D a ∩ inN D b, x u) =
          ∑ u ∈ outN D a ∩ inN D b, if w ≠ u ∧ ¬ D w u ∧ ¬ D u w then x u else 0 := by
        refine sum_congr rfl fun u hu => ?_
        have hau : D a u := mem_outN.mp (mem_inter.mp hu).1
        have hub : D u b := mem_inN.mp (mem_inter.mp hu).2
        have hwu_ne : w ≠ u := by
          rintro rfl
          exact hf3 2 (by omega) (by omega) b ⟨w, hbw, ⟨b, hub, rfl⟩⟩
        have hwu : ¬ D w u := fun e =>
          hf3 3 (by omega) (by omega) u ⟨b, hub, ⟨w, hbw, ⟨u, e, rfl⟩⟩⟩
        have huw : ¬ D u w := fun e =>
          hf3 3 (by omega) (by omega) w ⟨a, hwa, ⟨u, hau, ⟨w, e, rfl⟩⟩⟩
        simp [hwu_ne, hwu, huw]
      _ ≤ ∑ u : V, if w ≠ u ∧ ¬ D w u ∧ ¬ D u w then x u else 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by
          split_ifs; exact hx u; exact le_rfl
  have h2 : outLoad D h w + inLoad D h b + h b ≤ ∑ j : V, h j := by
    have hdisj1 : Disjoint (outN D w) (inN D b) := by
      rw [disjoint_left]
      intro u hu1 hu2
      exact hf3 3 (by omega) (by omega) u ⟨b, mem_inN.mp hu2, ⟨w, hbw, ⟨u, mem_outN.mp hu1, rfl⟩⟩⟩
    have hb_out : b ∉ outN D w := fun hb =>
      hf3 2 (by omega) (by omega) b ⟨w, hbw, ⟨b, mem_outN.mp hb, rfl⟩⟩
    have hb_in : b ∉ inN D b := fun hb =>
      hf3 1 (by omega) (by omega) b ⟨b, mem_inN.mp hb, rfl⟩
    have hhb : b ∉ outN D w ∪ inN D b := by simp [hb_out, hb_in]
    have hsub : insert b (outN D w ∪ inN D b) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hh j)
    rw [sum_insert hhb, sum_union hdisj1] at hle
    unfold outLoad inLoad
    linarith
  linarith [hpay w]

/-- Universal maximal-3-free 4-cycle lemma for `J`: every arc `u → b` entering an
inclusion-minimal head `b ∈ J` lies on a directed 4-cycle `u → b → w → a → u` with
`a ∈ E_b` and `u ∈ E_w`. -/
theorem maxFree_mem_J_fourCycle (hf3 : IsQFree D 3) (hmax : DomPrices.MaxFree 3 D)
    {u b : V} (hub : D u b) (hbJ : ¬ DomPrices.ForcedSlack D univ univ b) :
    ∃ w a : V, D b w ∧ D w a ∧ D a u ∧
      (b ≠ a ∧ ¬ D b a ∧ ¬ D a b) ∧ (w ≠ u ∧ ¬ D w u ∧ ¬ D u w) := by
  have hnot_sub : ¬ inN D u ⊆ inN D b := by
    intro hsub
    have hbu_ne : u ≠ b := by
      rintro rfl
      exact hf3 1 (by omega) (by omega) u ⟨u, hub, rfl⟩
    exact hbJ ⟨u, by simpa using hsub, u, mem_univ u, hub, fun huu =>
      hf3 1 (by omega) (by omega) u ⟨u, huu, rfl⟩⟩
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨a, hau_mem, hab_not⟩ := hnot_sub
  have hau : D a u := mem_inN.mp hau_mem
  have hab : ¬ D a b := fun h => hab_not (mem_inN.mpr h)
  have hba_ne : b ≠ a := by
    rintro rfl
    exact hf3 2 (by omega) (by omega) u ⟨b, hub, ⟨u, hau, rfl⟩⟩
  have hba : ¬ D b a := fun h =>
    hf3 3 (by omega) (by omega) u ⟨b, hub, ⟨a, h, ⟨u, hau, rfl⟩⟩⟩
  obtain ⟨w, hbw, hwa⟩ := maxFree3_nonEdge_twoPath hf3 hmax hba_ne hba hab
  have hwu_ne : w ≠ u := by
    rintro rfl
    exact hf3 2 (by omega) (by omega) b ⟨w, hbw, ⟨b, hub, rfl⟩⟩
  have hwu : ¬ D w u := fun e =>
    hf3 3 (by omega) (by omega) u ⟨b, hub, ⟨w, hbw, ⟨u, e, rfl⟩⟩⟩
  have huw : ¬ D u w := fun e =>
    hf3 3 (by omega) (by omega) w ⟨a, hwa, ⟨u, hau, ⟨w, e, rfl⟩⟩⟩
  exact ⟨w, a, hbw, hwa, hau, ⟨hba_ne, hba, hab⟩, ⟨hwu_ne, hwu, huw⟩⟩

/-! ### Part 2: Weakened Quadratic Inequality `QuadOneVec` and Bridge to Literal `CH` -/

/-- Homogeneous `ONE-VEC-CH(q)` / weakened `FDN(q)` inequality:
`∀ x ≥ 0, Aᵀ x ≥ 1 → (q - 2) (2 ∑ x - (∑ x)² / q) ≤ xᵀ E x`. -/
def QuadOneVec (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → (∀ j, 1 ≤ inLoad D x j) →
    ((q : ℝ) - 2) * (2 * (∑ i : V, x i) - (∑ i : V, x i) ^ 2 / (q : ℝ)) ≤ nonEdgeQuad D x

/-- Exact quadratic excess functional whose nonnegativity on `{x ≥ 0 : Aᵀ x ≥ 1}` is `QuadOneVec`. -/
def quadExcess (q : ℕ) (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) : ℝ :=
  nonEdgeQuad D x + (((q : ℝ) - 2) / (q : ℝ)) * (∑ i : V, x i) ^ 2 -
    2 * ((q : ℝ) - 2) * (∑ i : V, x i)

lemma quadExcess_nonneg_iff {q : ℕ} (hq : 3 ≤ q) (x : V → ℝ) :
    0 ≤ quadExcess q D x ↔
      ((q : ℝ) - 2) * (2 * (∑ i : V, x i) - (∑ i : V, x i) ^ 2 / (q : ℝ)) ≤ nonEdgeQuad D x := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hid : quadExcess q D x =
      nonEdgeQuad D x - ((q : ℝ) - 2) * (2 * (∑ i : V, x i) - (∑ i : V, x i) ^ 2 / (q : ℝ)) := by
    unfold quadExcess
    field_simp [hq0]
    ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Any feasible `x ≥ 0` on a nonempty 2-free digraph with `∑ x ≤ q` strictly violates
`QuadOneVec q D` (`quadExcess q D x < 0`). -/
theorem quadExcess_neg_of_sum_le [Nonempty V] {q : ℕ} (hq : 3 ≤ q) (hf2 : IsQFree D 2)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hdom : ∀ j, 1 ≤ inLoad D x j)
    (hle : ∑ i : V, x i ≤ (q : ℝ)) :
    quadExcess q D x < 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let U := ∑ i : V, x i
  have hUpos : 0 < U := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    have h1 : 1 ≤ inLoad D x v0 := hdom v0
    have h2 : inLoad D x v0 ≤ U := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx i
    linarith
  have hsq_pos : 0 < ∑ i : V, (x i) ^ 2 := by
    obtain ⟨i0, _, hi0⟩ : ∃ i ∈ (univ : Finset V), 0 < x i := by
      by_contra hnone
      push Not at hnone
      have hU0 : U ≤ 0 := sum_nonpos fun i hi => hnone i hi
      linarith
    exact sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i0, mem_univ i0, sq_pos_of_pos hi0⟩
  have hpart := oriented_quad_partition hf2 x
  rw [← sum_mul_inLoad_eq_outLoad D x x] at hpart
  have hL : U ≤ ∑ i : V, x i * inLoad D x i := sum_le_sum fun i _ => by
    simpa using mul_le_mul_of_nonneg_left (hdom i) (hx i)
  have hquad_lt : nonEdgeQuad D x < U ^ 2 - 2 * U := by linarith
  have hgap : 0 ≤ (2 * ((q : ℝ) - 1) / (q : ℝ)) * U * ((q : ℝ) - U) := by
    have h1 : 0 ≤ 2 * ((q : ℝ) - 1) / (q : ℝ) := div_nonneg (by linarith) hqpos.le
    exact mul_nonneg (mul_nonneg h1 hUpos.le) (sub_nonneg.mpr hle)
  have hid :
      quadExcess q D x = (nonEdgeQuad D x - (U ^ 2 - 2 * U)) -
        (2 * ((q : ℝ) - 1) / (q : ℝ)) * U * ((q : ℝ) - U) := by
    unfold quadExcess U
    field_simp [hqpos.ne']
    ring
  linarith

/-- Unconditional bridge: `QuadOneVec q D` for all `q ≥ 3` implies full literal
`CH.CaccettaHaggkvistConjecture`. -/
theorem literal_CH_of_quadOneVec
    (hQ : ∀ (q m : ℕ), 3 ≤ q → 0 < m →
      ∀ (D : Fin m → Fin m → Prop) [DecidableRel D], IsQFree D q → QuadOneVec q D) :
    CH.CaccettaHaggkvistConjecture := by
  intro n r G hn hr hloop hmin
  by_cases hle2 : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin hle2
  push Not at hle2
  set q := CH.ceilDiv n r with hq_def
  have hq3 : 3 ≤ q := by
    rw [hq_def]; dsimp [CH.ceilDiv]
    exact (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hnr : n ≤ q * r := by
    rw [hq_def]; dsimp [CH.ceilDiv]
    have h1 := Nat.div_mul_le_self (n + r - 1) r
    have h2 : n + r - 1 < (n + r - 1) / r * r + r := by
      have := Nat.lt_div_mul_add (a := n + r - 1) hr; omega
    omega
  by_contra hno
  have hfree : IsQFree (chAdj G n) q := ch_noCycle_to_isQFree hloop hno
  have hfree_rev : IsQFree (revAdj (chAdj G n)) q := isQFree_revAdj hfree
  have hfree2_rev : IsQFree (revAdj (chAdj G n)) 2 :=
    fun k hk1 hk2 => hfree_rev k hk1 (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbound := hQ q n hq3 hn (revAdj (chAdj G n)) hfree_rev
  let x : Fin n → ℝ := fun _ => (r : ℝ)⁻¹
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hx_nn : ∀ v, 0 ≤ x v := fun _ => inv_nonneg.mpr hr_pos.le
  have hx_dom : ∀ v, 1 ≤ inLoad (revAdj (chAdj G n)) x v := by
    intro v
    have hcard_eq : (inN (revAdj (chAdj G n)) v).card = (outN (chAdj G n) v).card := rfl
    have hdeg : (r : ℝ) ≤ ((inN (revAdj (chAdj G n)) v).card : ℝ) := by
      rw [hcard_eq]; exact_mod_cast ch_minOutdeg_to_finset_card hmin v
    unfold inLoad x
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, one_le_div hr_pos]
    exact hdeg
  have hx_sum : ∑ i : Fin n, x i ≤ (q : ℝ) := by
    have hsum : (∑ i : Fin n, x i) = (n : ℝ) / (r : ℝ) := by
      simp [x, Finset.sum_const, div_eq_mul_inv]
    rw [hsum, div_le_iff₀ hr_pos]
    exact_mod_cast hnr
  have hneg := quadExcess_neg_of_sum_le (D := revAdj (chAdj G n)) hq3 hfree2_rev hx_nn hx_dom hx_sum
  have hnn := (quadExcess_nonneg_iff (D := revAdj (chAdj G n)) hq3 x).mpr (hbound x hx_nn hx_dom)
  linarith

/-! ### Part 3: `STAR+(q)` (Three Forms) and Unconditional Reduction `STAR+(q) ⇒ QuadOneVec(q)` -/

/-- Bilinear Sion form of **`STAR+(q)`** on `D`:
for every probability `x ∈ Δ_V`, there exists `y ∈ Δ_V` such that
`(q - 2) min_j (Aᵀ x)_j + (q - 2) max_{j ∈ J} (Aᵀ y)_j - xᵀ E y ≤ (q - 2) / q`. -/
def StarPlus (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (x : V → ℝ) (c : ℝ), (∀ i, 0 ≤ x i) → (∑ i : V, x i = 1) →
    (∀ j, c ≤ inLoad D x j) →
    ∃ (y : V → ℝ) (M : ℝ), (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
      (∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D y j ≤ M) ∧
      ((q : ℝ) - 2) * c + ((q : ℝ) - 2) * M - (∑ i : V, y i * nonEdgeLoad D x i) ≤
        ((q : ℝ) - 2) / (q : ℝ)

/-- Explicit two-probability primal form of **`STAR+(q)`**:
there exist `y, p ∈ Δ_V` (independent of `x`!) with
`(q - 2) max_{j ∈ J} (Aᵀ y)_j - min_i (E y - (q - 2) A p)_i ≤ (q - 2) / q`. -/
def StarPlusYP (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (y p : V → ℝ) (M m : ℝ),
    (∀ i, 0 ≤ y i) ∧ (∑ i : V, y i = 1) ∧
    (∀ i, 0 ≤ p i) ∧ (∑ i : V, p i = 1) ∧
    (∀ j, ¬ DomPrices.ForcedSlack D univ univ j → inLoad D y j ≤ M) ∧
    (∀ i, m ≤ nonEdgeLoad D y i - ((q : ℝ) - 2) * outLoad D p i) ∧
    ((q : ℝ) - 2) * M - m ≤ ((q : ℝ) - 2) / (q : ℝ)

/-- Single-vertex dual form of **`STAR+(q)`**:
for every `x ∈ Δ_V` and `h ∈ Δ_J`, there exists a vertex `a ∈ V` with
`(E x)_a - (q - 2) (A h)_a ≥ (q - 2) (min_j (Aᵀ x)_j - 1/q)`. -/
def StarPlusDual (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (x h : V → ℝ) (c : ℝ),
    (∀ i, 0 ≤ x i) → (∑ i : V, x i = 1) → (∀ j, c ≤ inLoad D x j) →
    (∀ j, 0 ≤ h j) → (∑ j : V, h j = 1) →
    (∀ j, 0 < h j → ¬ DomPrices.ForcedSlack D univ univ j) →
    ∃ a : V, ((q : ℝ) - 2) * (c - 1 / (q : ℝ)) ≤
      nonEdgeLoad D x a - ((q : ℝ) - 2) * outLoad D h a

/-- The explicit two-probability form `StarPlusYP` immediately implies `StarPlus`. -/
theorem starPlus_of_starPlusYP {q : ℕ} (hq : 3 ≤ q) (h : StarPlusYP q D) : StarPlus q D := by
  obtain ⟨y, p, M, m, hy, hys, hp, hps, hM, hm, hgap⟩ := h
  intro x c hx hxs hc
  refine ⟨y, M, hy, hys, hM, ?_⟩
  have hq2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h1 : m ≤ ∑ i : V, x i * (nonEdgeLoad D y i - ((q : ℝ) - 2) * outLoad D p i) := by
    calc
      m = ∑ i : V, x i * m := by rw [← sum_mul, hxs, one_mul]
      _ ≤ ∑ i : V, x i * (nonEdgeLoad D y i - ((q : ℝ) - 2) * outLoad D p i) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hx i)
  have h2 : (∑ i : V, x i * (nonEdgeLoad D y i - ((q : ℝ) - 2) * outLoad D p i)) =
      (∑ i : V, y i * nonEdgeLoad D x i) - ((q : ℝ) - 2) * (∑ j : V, p j * inLoad D x j) := by
    simp_rw [mul_sub, sum_sub_distrib, ← mul_assoc, mul_comm (x _) ((q : ℝ) - 2),
      mul_assoc, ← mul_sum]
    rw [sum_mul_nonEdgeLoad_symm D y x, sum_mul_inLoad_eq_outLoad D x p]
  have h3 : c ≤ ∑ j : V, p j * inLoad D x j := by
    calc
      c = ∑ j : V, p j * c := by rw [← sum_mul, hps, one_mul]
      _ ≤ ∑ j : V, p j * inLoad D x j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hp j)
  nlinarith

/-- The single-vertex dual form `StarPlusDual` implies `StarPlus` via finite minimax
(`BR.FiniteDual`). -/
theorem starPlus_of_starPlusDual [Nonempty V] {q : ℕ} (hq : 3 ≤ q)
    (h : StarPlusDual q D) : StarPlus q D := by
  classical
  intro x c hx hxs hc
  have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let J : Finset V := univ.filter fun j => ¬ DomPrices.ForcedSlack D univ univ j
  have hJne : J.Nonempty := by
    obtain ⟨j0⟩ := ‹Nonempty V›
    let T := univ.filter fun k => inN D k ⊆ inN D j0
    have hmem : ∀ k, k ∈ T ↔ inN D k ⊆ inN D j0 := fun k => by simp [T]
    obtain ⟨k, hk, hsmall⟩ := exists_min_image T (fun i => (inN D i).card)
      ⟨j0, (hmem j0).mpr Subset.rfl⟩
    refine ⟨k, mem_filter.mpr ⟨mem_univ k, ?_⟩⟩
    rintro ⟨l, hsub, i, _, hik, hil⟩
    rw [inter_univ] at hsub
    have hstrict : inN D l ⊂ inN D k :=
      ⟨hsub, fun hEq => hil (mem_inN.mp (hEq (mem_inN.mpr hik)))⟩
    exact (card_lt_card hstrict).not_ge
      (hsmall l ((hmem l).mpr (hsub.trans ((hmem k).mp hk))))
  obtain ⟨j0, hj0⟩ := hJne
  let proj : V → V := fun j => if j ∈ J then j else j0
  have hproj_mem : ∀ j, proj j ∈ J := fun j => by dsimp only [proj]; split_ifs with h <;> assumption
  let rhs : ℝ := ((q : ℝ) - 2) * (c - 1 / (q : ℝ))
  let M : V → V → ℝ := fun a j =>
    nonEdgeLoad D x a - (if D a (proj j) then ((q : ℝ) - 2) else 0) - rhs
  have hno : ¬ ∃ z ∈ BR.FiniteDual.simplex (V := V), ∀ a : V, row M z a < 0 := by
    rintro ⟨z, hz, hlt⟩
    let h' : V → ℝ := fun k => ∑ j : V, if proj j = k then z j else 0
    have hh_nn : ∀ k, 0 ≤ h' k := fun k =>
      sum_nonneg fun j _ => by split_ifs; exact hz.1 j; exact le_rfl
    have hh_sum : ∑ k : V, h' k = 1 := by
      unfold h'
      rw [sum_comm]
      have hinner : ∀ j : V, (∑ k : V, if proj j = k then z j else 0) = z j := fun j => by simp
      simp_rw [hinner]
      exact hz.2
    have hh_supp : ∀ k, 0 < h' k → ¬ DomPrices.ForcedSlack D univ univ k := by
      intro k hk
      by_cases hkJ : k ∈ J
      · exact (mem_filter.mp hkJ).2
      · have h0 : h' k = 0 := sum_eq_zero fun j _ => by
          split_ifs with hEq
          · exfalso; exact hkJ (hEq ▸ hproj_mem j)
          · rfl
        linarith
    obtain ⟨a, ha⟩ := h x h' c hx hxs hc hh_nn hh_sum hh_supp
    have hrow_a := hlt a
    have hout_eq : outLoad D h' a = ∑ j : V, (if D a (proj j) then z j else 0) := by
      unfold outLoad outN h'
      rw [sum_filter]
      have hswap : (∑ k : V, if D a k then ∑ j : V, if proj j = k then z j else 0 else 0) =
          ∑ j : V, ∑ k : V, if proj j = k then (if D a k then z j else 0) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        split_ifs with hak
        · exact sum_congr rfl fun j _ => by split_ifs <;> simp
        · exact (sum_eq_zero fun j _ => by split_ifs <;> simp).symm
      rw [hswap]
      refine sum_congr rfl fun j _ => by simp
    have hrow_eval : row M z a = nonEdgeLoad D x a - ((q : ℝ) - 2) * outLoad D h' a - rhs := by
      unfold row M
      have hsub : ∀ j : V, ((nonEdgeLoad D x a - if D a (proj j) then ((q : ℝ) - 2) else 0) - rhs) * z j =
          nonEdgeLoad D x a * z j - ((q : ℝ) - 2) * (if D a (proj j) then z j else 0) - rhs * z j := fun j => by
        split_ifs <;> ring
      simp_rw [hsub, sum_sub_distrib, ← mul_sum, hz.2, mul_one]
      rw [hout_eq]
    rw [hrow_eval] at hrow_a
    linarith
  obtain ⟨y, hy, hcol⟩ := fair_of_no_bad M hno
  let K : ℝ := (∑ i : V, y i * nonEdgeLoad D x i) - rhs
  refine ⟨y, K / ((q : ℝ) - 2), hy.1, hy.2, ?_, ?_⟩
  · intro j hj
    have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ j, hj⟩
    have hc_j := hcol j
    have hproj_j : proj j = j := by simp [proj, hjJ]
    have hcol_eval : col M y j = K - ((q : ℝ) - 2) * inLoad D y j := by
      unfold col M K inLoad inN
      rw [hproj_j, sum_filter]
      have hsub : ∀ i : V, y i * ((nonEdgeLoad D x i - if D i j then ((q : ℝ) - 2) else 0) - rhs) =
          y i * nonEdgeLoad D x i - ((q : ℝ) - 2) * (if D i j then y i else 0) - y i * rhs := fun i => by
        split_ifs <;> ring
      simp_rw [hsub, sum_sub_distrib, ← mul_sum, ← sum_mul, hy.2, one_mul]
      ring
    rw [hcol_eval] at hc_j
    rw [le_div_iff₀ hq2]
    linarith
  · have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [mul_div_cancel₀ K hq2.ne']
    dsimp only [K, rhs]
    field_simp [hq0]
    linarith

/-- Existence of a global minimizer for `quadExcess q D` on `{x ≥ 0 : Aᵀ x ≥ 1}`. -/
private theorem quadExcess_minimum_exists {q : ℕ} (hq : 3 ≤ q) {x0 : V → ℝ}
    (hx0 : ∀ i, 0 ≤ x0 i) (hdom0 : ∀ j, 1 ≤ inLoad D x0 j) :
    ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ j, 1 ≤ inLoad D x j) ∧
      ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ j, 1 ≤ inLoad D y j) →
        quadExcess q D x ≤ quadExcess q D y := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2pos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  let α : ℝ := ((q : ℝ) - 2) / (q : ℝ)
  have hα : 0 < α := div_pos hq2pos hqpos
  let R : ℝ := max (∑ i : V, x0 i) (2 * (q : ℝ) + |quadExcess q D x0| / α + 1)
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let K : Set (V → ℝ) :=
    Set.Icc (0 : V → ℝ) (fun _ => R) ∩
      (⋂ j : V, {y : V → ℝ | 1 ≤ inLoad D y j}) ∩
      {y : V → ℝ | ∑ i : V, y i ≤ R}
  have hcomp : IsCompact K := by
    refine (isCompact_Icc.inter_right (isClosed_iInter fun j =>
      isClosed_le continuous_const (by unfold inLoad; fun_prop))).inter_right ?_
    exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hx0_mem : x0 ∈ K := by
    refine ⟨⟨⟨hx0, fun i => ?_⟩, Set.mem_iInter.mpr hdom0⟩,
      show ∑ i : V, x0 i ≤ R from le_max_left _ _⟩
    exact (single_le_sum (fun j _ => hx0 j) (mem_univ i)).trans (le_max_left _ _)
  have hcont : Continuous (quadExcess q D) := by
    unfold quadExcess nonEdgeQuad
    refine ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).add ?_).sub ?_
    · split_ifs <;> fun_prop
    · exact continuous_const.mul ((continuous_finsetSum _ fun i _ => continuous_apply i).pow 2)
    · exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i)
  obtain ⟨x, hxK, hleast⟩ := hcomp.exists_isMinOn ⟨x0, hx0_mem⟩ hcont.continuousOn
  refine ⟨x, hxK.1.1.1, fun j => Set.mem_iInter.mp hxK.1.2 j, fun y hy hdomy => ?_⟩
  by_cases hsum : ∑ i : V, y i ≤ R
  · have hyK : y ∈ K := by
      refine ⟨⟨⟨hy, fun i => (single_le_sum (fun j _ => hy j) (mem_univ i)).trans hsum⟩,
        Set.mem_iInter.mpr hdomy⟩, hsum⟩
    exact hleast hyK
  · push Not at hsum
    have hbig : quadExcess q D x0 ≤ quadExcess q D y := by
      have hY : 2 * (q : ℝ) + |quadExcess q D x0| / α + 1 < ∑ i : V, y i :=
        lt_of_le_of_lt (le_max_right _ _) hsum
      have hne_nn : 0 ≤ nonEdgeQuad D y := nonEdgeQuad_nonneg D hy
      have hquad : quadExcess q D y ≥ α * (∑ i : V, y i) ^ 2 - 2 * ((q : ℝ) - 2) * (∑ i : V, y i) := by
        unfold quadExcess α; linarith
      have hfac : α * (∑ i : V, y i) ^ 2 - 2 * ((q : ℝ) - 2) * (∑ i : V, y i) =
          α * (∑ i : V, y i) * ((∑ i : V, y i) - 2 * (q : ℝ)) := by
        dsimp only [α]; field_simp [hqpos.ne']
      have h1 : |quadExcess q D x0| / α + 1 < (∑ i : V, y i) - 2 * (q : ℝ) := by linarith
      have h2 : 1 < ∑ i : V, y i := by
        have : 0 ≤ |quadExcess q D x0| / α := div_nonneg (abs_nonneg _) hα.le
        linarith
      have h3 : |quadExcess q D x0| < α * (∑ i : V, y i) * ((∑ i : V, y i) - 2 * (q : ℝ)) := by
        have hstep1 : |quadExcess q D x0| = α * (|quadExcess q D x0| / α) := by
          field_simp [hα.ne']
        have hstep2 : α * (|quadExcess q D x0| / α) < α * ((∑ i : V, y i) - 2 * (q : ℝ)) :=
          mul_lt_mul_of_pos_left (by linarith) hα
        have hstep3 : α * ((∑ i : V, y i) - 2 * (q : ℝ)) ≤
            α * (∑ i : V, y i) * ((∑ i : V, y i) - 2 * (q : ℝ)) := by
          have hpos' : 0 < α * ((∑ i : V, y i) - 2 * (q : ℝ)) :=
            mul_pos hα (lt_trans (by positivity) h1)
          nlinarith
        linarith
      linarith [le_abs_self (quadExcess q D x0)]
    exact (hleast hx0_mem).trans hbig

/-- First-order KKT multiplier at a strictly positive global minimizer of `quadExcess q D`. -/
private theorem quadExcess_kkt [Nonempty V] {q : ℕ} (hq : 3 ≤ q) {x : V → ℝ}
    (hpos : ∀ i, 0 < x i) (hdom : ∀ j, 1 ≤ inLoad D x j)
    (hbest : ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ j, 1 ≤ inLoad D y j) →
      quadExcess q D x ≤ quadExcess q D y) :
    ∃ μ : V → ℝ, (∀ j, 0 ≤ μ j) ∧
      (∀ j, 0 < μ j → inLoad D x j = 1) ∧
      (∀ i, nonEdgeLoad D x i + ((q : ℝ) - 2) * ((∑ j : V, x j) / (q : ℝ) - 1) =
        outLoad D μ i) ∧
      ∑ j : V, μ j = quadExcess q D x + ((q : ℝ) - 2) * (∑ i : V, x i) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  let α : ℝ := ((q : ℝ) - 2) / (q : ℝ)
  let X : ℝ := ∑ i : V, x i
  let g : V → ℝ := fun i => nonEdgeLoad D x i + ((q : ℝ) - 2) * (X / (q : ℝ) - 1)
  have hdir : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (∀ j, 1 ≤ inLoad D z j) →
      ∑ i : V, x i * g i ≤ ∑ i : V, z i * g i := by
    intro z hz hdomz
    let a := ∑ i : V, (z i - x i) * g i
    by_contra hlt
    push Not at hlt
    have ha_neg : a < 0 := by
      have : a = (∑ i : V, z i * g i) - ∑ i : V, x i * g i := by
        dsimp only [a]; simp_rw [sub_mul, sum_sub_distrib]
      linarith
    let d : V → ℝ := fun i => z i - x i
    let Q := nonEdgeQuad D d + α * (∑ i : V, d i) ^ 2
    let t : ℝ := min 1 ((-a) / (|Q| + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_bound : t * (|Q| + 1) ≤ -a := by
      have h1 : t ≤ (-a) / (|Q| + 1) := min_le_right _ _
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < |Q| + 1)).mp h1
    let y : V → ℝ := fun i => (1 - t) * x i + t * z i
    have hy_nn : ∀ i, 0 ≤ y i := fun i =>
      add_nonneg (mul_nonneg (by linarith) (hpos i).le) (mul_nonneg ht_pos.le (hz i))
    have hy_dom : ∀ j, 1 ≤ inLoad D y j := by
      intro j
      have : inLoad D y j = (1 - t) * inLoad D x j + t * inLoad D z j := by
        unfold inLoad y; simp_rw [sum_add_distrib, ← mul_sum]
      rw [this]
      nlinarith [hdom j, hdomz j]
    have hy_eq : ∀ i, y i = x i + t * d i := fun i => by unfold y d; ring
    have hexp : quadExcess q D y = quadExcess q D x + 2 * t * a + t ^ 2 * Q := by
      have hne_exp : nonEdgeQuad D y =
          nonEdgeQuad D x + 2 * t * (∑ i : V, d i * nonEdgeLoad D x i) + t ^ 2 * nonEdgeQuad D d := by
        have hlin : ∀ i, nonEdgeLoad D y i = nonEdgeLoad D x i + t * nonEdgeLoad D d i := fun i => by
          unfold nonEdgeLoad
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by split_ifs <;> simp [hy_eq]
        rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
        simp_rw [hlin, hy_eq]
        have h1 : (∑ i : V, (x i + t * d i) * (nonEdgeLoad D x i + t * nonEdgeLoad D d i)) =
            (∑ i : V, x i * nonEdgeLoad D x i) +
            t * (∑ i : V, x i * nonEdgeLoad D d i) +
            t * (∑ i : V, d i * nonEdgeLoad D x i) +
            t ^ 2 * (∑ i : V, d i * nonEdgeLoad D d i) := by
          simp_rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [h1, ← nonEdgeQuad_eq_sum_nonEdgeLoad, ← nonEdgeQuad_eq_sum_nonEdgeLoad,
          sum_mul_nonEdgeLoad_symm D x d]
        ring
      have hsum_y : ∑ i : V, y i = X + t * ∑ i : V, d i := by
        simp_rw [hy_eq, sum_add_distrib, ← mul_sum]; rfl
      have ha_eq : a = (∑ i : V, d i * nonEdgeLoad D x i) +
          ((q : ℝ) - 2) * (X / (q : ℝ) - 1) * (∑ i : V, d i) := by
        dsimp only [a, g, d]
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]
        ring
      unfold quadExcess
      rw [hne_exp, hsum_y]
      dsimp only [Q, α, X] at *
      rw [ha_eq]
      field_simp [hqpos.ne']
      ring
    have hle := hbest y hy_nn hy_dom
    rw [hexp] at hle
    have hQle : t * Q ≤ t * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) ht_pos.le
    nlinarith
  have hg_nn : ∀ i, 0 ≤ g i := by
    intro i
    by_contra hlt
    push Not at hlt
    let z : V → ℝ := fun j => x j + if j = i then 1 else 0
    have hz_nn : ∀ j, 0 ≤ z j := fun j => by
      dsimp only [z]; split_ifs <;> linarith [hpos j]
    have hz_dom : ∀ j, 1 ≤ inLoad D z j := by
      intro j
      refine (hdom j).trans (sum_le_sum fun u _ => ?_)
      dsimp only [z]; split_ifs <;> linarith
    have hd := hdir z hz_nn hz_dom
    have hdiff : (∑ j : V, z j * g j) - (∑ j : V, x j * g j) = g i := by
      rw [← sum_sub_distrib]
      have hp : ∀ j : V, z j * g j - x j * g j = if j = i then g i else 0 := fun j => by
        dsimp only [z]; split_ifs with hj
        · subst hj; ring
        · ring
      simp_rw [hp]; simp
    linarith
  let C0 := ∑ i : V, x i * g i
  have hC0_eq : C0 = quadExcess q D x + ((q : ℝ) - 2) * X := by
    dsimp only [C0, g, X]
    simp_rw [mul_add, sum_add_distrib, ← sum_mul]
    rw [← nonEdgeQuad_eq_sum_nonEdgeLoad]
    unfold quadExcess
    field_simp [hqpos.ne']
    ring
  have hC0_nn : 0 ≤ C0 := sum_nonneg fun i _ => mul_nonneg (hpos i).le (hg_nn i)
  rcases hC0_nn.eq_or_lt with hC0_zero | hC0_pos
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun _ h => (lt_irrefl _ h).elim, ?_, ?_⟩
    · intro i
      have h0 : x i * g i = 0 := by
        have hle := single_le_sum (f := fun j => x j * g j)
          (fun j _ => mul_nonneg (hpos j).le (hg_nn j)) (mem_univ i)
        have hnn := mul_nonneg (hpos i).le (hg_nn i)
        linarith
      have hgi : g i = 0 := (mul_eq_zero.mp h0).resolve_left (hpos i).ne'
      unfold outLoad; simpa [g, X] using hgi
    · simpa [X] using hC0_zero.trans hC0_eq
  · let M : V → V → ℝ := fun i j => g j - if D j i then C0 else 0
    have hno : ¬ ∃ z ∈ BR.FiniteDual.simplex (V := V), ∀ i : V, row M z i < 0 := by
      rintro ⟨z, hz, hbad⟩
      obtain ⟨i, _, hleast⟩ := exists_min_image univ (inLoad D z) univ_nonempty
      let t := inLoad D z i
      have hneg : (∑ j : V, z j * g j) < C0 * t := by
        have r := hbad i
        simp only [row, M, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sub_neg] at r
        rw [show t = ∑ j ∈ inN D i, z j from rfl, inN, sum_filter, mul_sum]
        simpa only [mul_ite, mul_zero, mul_comm (z _) (g _)] using r
      have ht_pos : 0 < t := pos_of_mul_pos_right
        (lt_of_le_of_lt (sum_nonneg fun j _ => mul_nonneg (hz.1 j) (hg_nn j)) hneg) hC0_pos.le
      have hfe := hdir (fun j => t⁻¹ * z j)
        (fun j => mul_nonneg (inv_nonneg.mpr ht_pos.le) (hz.1 j))
        (fun j => by
          rw [inLoad_scale, inv_mul_eq_div, one_le_div ht_pos]
          exact hleast j (mem_univ j))
      have hsc : (∑ j : V, (t⁻¹ * z j) * g j) = t⁻¹ * ∑ j : V, z j * g j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [hsc, inv_mul_eq_div, le_div_iff₀ ht_pos] at hfe
      linarith
    obtain ⟨p, hp, hcol⟩ := fair_of_no_bad M hno
    let μ : V → ℝ := fun i => C0 * p i
    have hμ_nn : ∀ i, 0 ≤ μ i := fun i => mul_nonneg hC0_pos.le (hp.1 i)
    have hμ_sum : ∑ i : V, μ i = C0 := by
      unfold μ; rw [← mul_sum, hp.2, mul_one]
    have hlow : ∀ j, outLoad D μ j ≤ g j := by
      intro j
      have hj := hcol j
      simp only [col, M, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sub_nonneg] at hj
      unfold outLoad outN μ
      rw [sum_filter]
      refine le_trans ?_ hj
      exact le_of_eq (sum_congr rfl fun i _ => by split_ifs <;> ring)
    have hbal : (∑ j : V, x j * g j) = ∑ j : V, x j * outLoad D μ j := by
      apply le_antisymm
      · calc
          C0 = ∑ i : V, μ i := hμ_sum.symm
          _ ≤ ∑ i : V, μ i * inLoad D x i := sum_le_sum fun i _ => by
            simpa using mul_le_mul_of_nonneg_left (hdom i) (hμ_nn i)
          _ = ∑ j : V, x j * outLoad D μ j := sum_mul_inLoad_eq_outLoad D x μ
      · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlow j) (hpos j).le
    have heq : ∀ j, g j = outLoad D μ j := by
      intro j
      by_contra hne
      have hlt : outLoad D μ j < g j := lt_of_le_of_ne (hlow j) (Ne.symm hne)
      have hstrict : (∑ i : V, x i * outLoad D μ i) < ∑ i : V, x i * g i :=
        sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hlow i) (hpos i).le)
          ⟨j, mem_univ j, mul_lt_mul_of_pos_left hlt (hpos j)⟩
      linarith
    have htight : ∀ i, 0 < μ i → inLoad D x i = 1 := by
      intro i hi
      by_contra hne
      have hgt : 1 < inLoad D x i := lt_of_le_of_ne (hdom i) (Ne.symm hne)
      have hstrict : (∑ j : V, μ j) < ∑ j : V, μ j * inLoad D x j :=
        sum_lt_sum (fun j _ => by simpa using mul_le_mul_of_nonneg_left (hdom j) (hμ_nn j))
          ⟨i, mem_univ i, by simpa using mul_lt_mul_of_pos_left hgt hi⟩
      rw [hμ_sum, sum_mul_inLoad_eq_outLoad D x μ] at hstrict
      linarith
    exact ⟨μ, hμ_nn, htight, heq, hμ_sum.trans hC0_eq⟩

/-- **Main Reduction Theorem:** For every `q ≥ 3`, `StarPlus q` on all maximal `q`-free
digraphs implies `QuadOneVec q` on ALL `q`-free digraphs (with ZERO strong-connectivity,
`Rigid`, `J = V`, or 4-free assumptions). -/
theorem quadOneVec_of_starPlus {q : ℕ} (hq : 3 ≤ q)
    (hstar : ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R], IsQFree R q → DomPrices.MaxFree q R → StarPlus q R)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {R : W → W → Prop} [DecidableRel R] (hfree : IsQFree R q) :
    QuadOneVec q R := by
  classical
  induction card : Fintype.card W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro x0 hx0 hdom0
    obtain ⟨H, hinc, hfH, hmaxH⟩ := DomPrices.complete hfree
    have hdomH : ∀ j, 1 ≤ inLoad H x0 j := fun j =>
      (hdom0 j).trans (sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_inN.mpr (hinc i j (mem_inN.mp hi))) fun i _ _ => hx0 i)
    have hle_quad : nonEdgeQuad H x0 ≤ nonEdgeQuad R x0 := by
      unfold nonEdgeQuad
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split_ifs with a b b
      · exact le_rfl
      · exact (b ⟨a.1, fun h => a.2.1 (hinc i j h), fun h => a.2.2 (hinc j i h)⟩).elim
      · exact mul_nonneg (hx0 _) (hx0 _)
      · exact le_rfl
    have hle_ex : quadExcess q H x0 ≤ quadExcess q R x0 := by
      unfold quadExcess; linarith
    rw [← quadExcess_nonneg_iff hq]
    suffices h0 : 0 ≤ quadExcess q H x0 by linarith
    obtain ⟨x, hx, hdom, hbest⟩ := quadExcess_minimum_exists (D := H) hq hx0 hdomH
    refine le_trans ?_ (hbest x0 hx0 hdomH)
    by_contra hneg
    push Not at hneg
    have hsub_contra : ∀ (S : Finset W), S.Nonempty → S.card < Fintype.card W →
        ∀ (w : W → ℝ), (∀ i, 0 ≤ w i) →
          (∀ i : S, 1 ≤ inLoad (fun a b : S => H a.1 b.1) (fun a => w a.1) i) →
          quadExcess q (fun a b : S => H a.1 b.1) (fun a => w a.1) < 0 → False := by
      intro S hSne hSlt w hw hdomS hltS
      let _ : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hQ_S := ih S.card (hSlt.trans_eq card) (isQFree_subtype hfH (fun i => i ∈ S))
        (Fintype.card_coe S)
      have hnn := (quadExcess_nonneg_iff hq (fun a : S => w a.1)).mpr
        (hQ_S (fun a : S => w a.1) (fun a => hw a.1) hdomS)
      linarith
    by_cases hpos : ∀ i, 0 < x i
    · obtain ⟨μ, hμ, htight, heq, htot⟩ := quadExcess_kkt (D := H) hq hpos hdom hbest
      let X := ∑ i : W, x i
      have hXpos : 0 < X := sum_pos (fun i _ => hpos i) univ_nonempty
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hq2pos : (0 : ℝ) < (q : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      let xn : W → ℝ := fun i => X⁻¹ * x i
      have hxn_nn : ∀ i, 0 ≤ xn i := fun i => mul_nonneg (inv_nonneg.mpr hXpos.le) (hpos i).le
      have hxn_sum : ∑ i : W, xn i = 1 := by
        unfold xn; rw [← mul_sum]; exact inv_mul_cancel₀ hXpos.ne'
      have hxn_dom : ∀ j, X⁻¹ ≤ inLoad H xn j := fun j => by
        unfold xn; rw [inLoad_scale]
        simpa using mul_le_mul_of_nonneg_left (hdom j) (inv_nonneg.mpr hXpos.le)
      obtain ⟨y, M, hy, hys, hM, hstar_ineq⟩ := hstar H hfH hmaxH xn X⁻¹ hxn_nn hxn_sum hxn_dom
      have hne_scale : (∑ i : W, y i * nonEdgeLoad H xn i) = X⁻¹ * ∑ i : W, y i * nonEdgeLoad H x i := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        unfold nonEdgeLoad xn
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hne_scale] at hstar_ineq
      have hmul := mul_le_mul_of_nonneg_left hstar_ineq hXpos.le
      have hyEx_ge : ((q : ℝ) - 2) * X * M + ((q : ℝ) - 2) * (1 - X / (q : ℝ)) ≤
          ∑ i : W, y i * nonEdgeLoad H x i := by
        have h1 : X * (((q : ℝ) - 2) * X⁻¹ + ((q : ℝ) - 2) * M -
            X⁻¹ * ∑ i : W, y i * nonEdgeLoad H x i) =
            ((q : ℝ) - 2) + ((q : ℝ) - 2) * X * M - ∑ i : W, y i * nonEdgeLoad H x i := by
          field_simp [hXpos.ne']
        have h2 : X * (((q : ℝ) - 2) / (q : ℝ)) = ((q : ℝ) - 2) * (X / (q : ℝ)) := by ring
        linarith
      have hyEx_eq : (∑ i : W, y i * nonEdgeLoad H x i) =
          (∑ j : W, μ j * inLoad H y j) + ((q : ℝ) - 2) * (1 - X / (q : ℝ)) := by
        have hrow : ∀ i : W, y i * nonEdgeLoad H x i =
            y i * outLoad H μ i + y i * (((q : ℝ) - 2) * (1 - X / (q : ℝ))) := fun i => by
          have := congrArg (y i * ·) (heq i); dsimp only [X] at *; linarith
        simp_rw [hrow, sum_add_distrib, ← sum_mul, hys, one_mul]
        rw [sum_mul_inLoad_eq_outLoad H y μ]
      have hyAμ_le : (∑ j : W, μ j * inLoad H y j) ≤ M * (∑ j : W, μ j) := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rcases (hμ j).eq_or_lt with hz | hp
        · simp [← hz]
        · have hjJ : ¬ DomPrices.ForcedSlack H univ univ j := fun hfs =>
            (hfs.strict hx hdom (fun k _ => hpos k) (fun k _ => mem_univ k)).ne (htight j hp).symm
          have := mul_le_mul_of_nonneg_left (hM j hjJ) hp.le
          linarith
      have hM_nonneg : 0 ≤ M := by
        obtain ⟨j0⟩ := ‹Nonempty W›
        let T := univ.filter fun k => inN H k ⊆ inN H j0
        have hmem : ∀ k, k ∈ T ↔ inN H k ⊆ inN H j0 := fun k => by simp [T]
        obtain ⟨k, hk, hsmall⟩ := exists_min_image T (fun i => (inN H i).card)
          ⟨j0, (hmem j0).mpr Subset.rfl⟩
        have hkJ : ¬ DomPrices.ForcedSlack H univ univ k := by
          rintro ⟨l, hsub, i, _, hik, hil⟩
          rw [inter_univ] at hsub
          have hstrict : inN H l ⊂ inN H k :=
            ⟨hsub, fun hEq => hil (mem_inN.mp (hEq (mem_inN.mpr hik)))⟩
          exact (card_lt_card hstrict).not_ge
            (hsmall l ((hmem l).mpr (hsub.trans ((hmem k).mp hk))))
        exact (sum_nonneg fun i _ => hy i).trans (hM k hkJ)
      have hM0 : M = 0 := by
        have hcomb : ((q : ℝ) - 2) * X * M ≤ M * (quadExcess q H x + ((q : ℝ) - 2) * X) := by
          rw [← htot]; linarith
        have hMneg : M * quadExcess q H x ≥ 0 := by linarith
        by_contra hMne
        have hMpos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hMne)
        nlinarith
      obtain ⟨u, _, hu_pos⟩ : ∃ u ∈ (univ : Finset W), 0 < y u := by
        by_contra hnone; push Not at hnone
        have : ∑ i : W, y i ≤ 0 := sum_nonpos fun i hi => hnone i hi
        linarith
      have hu_noJ : ∀ j, ¬ DomPrices.ForcedSlack H univ univ j → ¬ H u j := by
        intro j hj huj
        have hle0 : inLoad H y j ≤ 0 := hM0 ▸ hM j hj
        have hge : y u ≤ inLoad H y j :=
          single_le_sum (fun i _ => hy i) (mem_inN.mpr huj)
        linarith
      have hout_u : outLoad H μ u = 0 := by
        unfold outLoad outN
        refine sum_eq_zero fun j hj => ?_
        have huj : H u j := (mem_filter.mp hj).2
        by_contra hne0
        have hμp : 0 < μ j := lt_of_le_of_ne (hμ j) (Ne.symm hne0)
        have hjJ : ¬ DomPrices.ForcedSlack H univ univ j := fun hfs =>
          (hfs.strict hx hdom (fun k _ => hpos k) (fun k _ => mem_univ k)).ne (htight j hμp).symm
        exact hu_noJ j hjJ huj
      have hX_le_q : X ≤ (q : ℝ) := by
        have heq_u := heq u
        rw [hout_u] at heq_u
        have hne_u : 0 ≤ nonEdgeLoad H x u := sum_nonneg fun j _ => by
          split_ifs; exact hx j; exact le_rfl
        have h1 : ((q : ℝ) - 2) * (X / (q : ℝ) - 1) ≤ 0 := by linarith
        have h2 : X / (q : ℝ) - 1 ≤ 0 := nonpos_of_mul_nonpos_right h1 hq2pos
        exact (div_le_one hqpos).mp (by linarith)
      let S : Finset W := univ.erase u
      have hSlt : S.card < Fintype.card W := by
        rw [card_erase_of_mem (mem_univ u), card_univ]
        exact Nat.sub_lt (Fintype.card_pos) zero_lt_one
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hall : ∀ i : W, i = u := fun i => by
          by_contra hne
          have hmem' : i ∈ S := mem_erase.mpr ⟨hne, mem_univ i⟩
          rw [hemp] at hmem'
          exact notMem_empty i hmem'
        have hdom_u := hdom u
        have hin_empty : inN H u = ∅ := by
          ext i
          simp only [mem_inN, notMem_empty, iff_false]
          rw [hall i]
          exact fun h => hfH 1 (by omega) (by omega) u ⟨u, h, rfl⟩
        unfold inLoad at hdom_u
        rw [hin_empty, sum_empty] at hdom_u
        linarith
      have hdom_S : ∀ i : S, 1 ≤ inLoad (fun a b : S => H a.1 b.1) (fun a => x a.1) i := by
        intro i
        let T := univ.filter fun k => inN H k ⊆ inN H i.1
        have hmem : ∀ k, k ∈ T ↔ inN H k ⊆ inN H i.1 := fun k => by simp [T]
        obtain ⟨k, hk, hsmall⟩ := exists_min_image T (fun v => (inN H v).card)
          ⟨i.1, (hmem i.1).mpr Subset.rfl⟩
        have hkJ : ¬ DomPrices.ForcedSlack H univ univ k := by
          rintro ⟨l, hsub, a, _, hak, hal⟩
          rw [inter_univ] at hsub
          have hstrict : inN H l ⊂ inN H k :=
            ⟨hsub, fun hEq => hal (mem_inN.mp (hEq (mem_inN.mpr hak)))⟩
          exact (card_lt_card hstrict).not_ge
            (hsmall l ((hmem l).mpr (hsub.trans ((hmem k).mp hk))))
        have hsub_k : inN H k ⊆ inN H i.1 := (hmem k).mp hk
        have hu_notk : u ∉ inN H k := fun huk => hu_noJ k hkJ (mem_inN.mp huk)
        have hle_sum : inLoad H x k ≤ inLoad (fun a b : S => H a.1 b.1) (fun a => x a.1) i := by
          unfold inLoad
          have h1 : (∑ a ∈ inN (fun a b : S => H a.1 b.1) i, x a.1) =
              ∑ a ∈ inN H i.1 ∩ S, x a := by
            refine sum_bij (fun a _ => a.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
            · intro a ha
              exact mem_inter.mpr ⟨mem_inN.mpr ((mem_inN (adj := fun a b : S => H a.1 b.1)).mp ha), a.2⟩
            · intro a ha
              exact ⟨⟨a, (mem_inter.mp ha).2⟩, mem_inN.mpr (mem_inN.mp (mem_inter.mp ha).1), rfl⟩
          rw [h1]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hx a
          intro a ha
          refine mem_inter.mpr ⟨hsub_k ha, mem_erase.mpr ⟨?_, mem_univ a⟩⟩
          rintro rfl; exact hu_notk ha
        exact (hdom k).trans hle_sum
      have hsum_S : ∑ a : S, x a.1 ≤ (q : ℝ) := by
        have h1 : (∑ a : S, x a.1) = ∑ a ∈ S, x a :=
          (sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl) x).symm
        rw [h1]
        have h2 : (∑ a ∈ S, x a) ≤ X :=
          sum_le_sum_of_subset_of_nonneg (subset_univ S) fun a _ _ => hx a
        linarith
      let _ : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hf2_S : IsQFree (fun a b : S => H a.1 b.1) 2 :=
        fun k hk1 hk2 => isQFree_subtype hfH (fun i => i ∈ S) k hk1 (by omega)
      exact hsub_contra S hSne hSlt x hx hdom_S
        (quadExcess_neg_of_sum_le hq hf2_S (fun a => hx a.1) hdom_S hsum_S)
    · push Not at hpos
      obtain ⟨u, hu⟩ := hpos
      let S' : Finset W := univ.filter fun j => 0 < x j
      have hoff : ∀ j, j ∉ S' → x j = 0 := fun j hj =>
        le_antisymm (not_lt.mp fun p => hj (mem_filter.mpr ⟨mem_univ j, p⟩)) (hx j)
      have hS'ne : S'.Nonempty := by
        by_contra hemp
        have h0 : inLoad H x u ≤ 0 := sum_nonpos fun j _ => (hoff j fun hj => hemp ⟨j, hj⟩).le
        linarith [hdom u]
      have hS'lt : S'.card < Fintype.card W :=
        card_lt_univ_of_notMem fun h => hu.not_gt (mem_filter.mp h).2
      have hdomS' : ∀ i : S', 1 ≤ inLoad (fun a b : S' => H a.1 b.1) (fun a => x a.1) i :=
        SquareFreeFDN.floor_on S' hdom (fun _ _ j _ => hoff j)
      have hsum_eq : (∑ a : S', x a.1) = ∑ a : W, x a := by
        rw [(sum_subtype S' (p := fun a => a ∈ S') (fun _ => Iff.rfl) x).symm]
        exact sum_subset (subset_univ S') fun a _ ha => hoff a ha
      have hquad_le : nonEdgeQuad (fun a b : S' => H a.1 b.1) (fun a => x a.1) ≤ nonEdgeQuad H x :=
        SquareFreeFDN.induced hx S'
      have hex_le : quadExcess q (fun a b : S' => H a.1 b.1) (fun a => x a.1) ≤ quadExcess q H x := by
        unfold quadExcess; rw [hsum_eq]; linarith
      exact hsub_contra S' hS'ne hS'lt x hx hdomS' (lt_of_le_of_lt hex_le hneg)

/-- **Master Reduction:** `StarPlus q` on all maximal `q`-free digraphs (`q ≥ 3`) implies
full literal `CH.CaccettaHaggkvistConjecture`. -/
theorem literal_CH_of_starPlus
    (hstar : ∀ q, 3 ≤ q → ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R], IsQFree R q → DomPrices.MaxFree q R → StarPlus q R) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_quadOneVec fun q m hq hm D _ hf => by
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact quadOneVec_of_starPlus hq (hstar q hq) hf

/-- Single-vertex dual version of the Master Reduction:
`∀ maximal q-free D, ∀ x ∈ Δ_V, ∀ h ∈ Δ_J, ∃ a ∈ V, (E x)_a - (q - 2) (A h)_a ≥ (q - 2) (min_j (Aᵀ x)_j - 1/q)`
implies full literal `CH.CaccettaHaggkvistConjecture`. -/
theorem literal_CH_of_starPlusDual
    (hdual : ∀ q, 3 ≤ q → ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R], IsQFree R q → DomPrices.MaxFree q R → StarPlusDual q R) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_starPlus fun q hq _ _ _ _ R _ hf hmax =>
    starPlus_of_starPlusDual hq (hdual q hq R hf hmax)

/-- Explicit two-probability version of the Master Reduction. -/
theorem literal_CH_of_starPlusYP
    (hpy : ∀ q, 3 ≤ q → ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      (R : W → W → Prop) [DecidableRel R], IsQFree R q → DomPrices.MaxFree q R → StarPlusYP q R) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_starPlus fun q hq _ _ _ _ R _ hf hmax =>
    starPlus_of_starPlusYP hq (hpy q hq R hf hmax)

/-! ### Part 4: Immediate Unconditional Closures of `StarPlus` -/

/-- Every digraph with both a source (`inN D s = ∅`) and a sink (`outN D t = ∅`)
unconditionally satisfies `StarPlus q D` for all `q ≥ 3` (including all acyclic digraphs). -/
theorem starPlus_of_source_and_sink {q : ℕ} (hq : 3 ≤ q) {s t : V}
    (hs : inN D s = ∅) (ht : outN D t = ∅) :
    StarPlus q D := by
  intro x c hx _ hc
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hc0 : c ≤ 0 := by
    have := hc s
    unfold inLoad at this
    rw [hs, sum_empty] at this
    exact this
  let y : V → ℝ := fun i => if i = t then 1 else 0
  refine ⟨y, 0, fun i => by dsimp only [y]; split_ifs <;> norm_num, by simp [y], ?_, ?_⟩
  · intro j _
    unfold inLoad
    refine le_of_eq (sum_eq_zero fun i hi => ?_)
    dsimp only [y]
    split_ifs with hit
    · subst hit
      have : j ∈ outN D i := mem_outN.mpr (mem_inN.mp hi)
      simp [ht] at this
    · rfl
  · have hne_nn : 0 ≤ ∑ i : V, y i * nonEdgeLoad D x i :=
      sum_nonneg fun i _ => mul_nonneg (by dsimp only [y]; split_ifs <;> norm_num)
        (sum_nonneg fun j _ => by split_ifs; exact hx j; exact le_rfl)
    have hrhs : 0 ≤ ((q : ℝ) - 2) / (q : ℝ) := div_nonneg hq2 hqpos.le
    nlinarith

/-- Every `d`-diregular `q`-free digraph (`q ≥ 3`) satisfying the Caccetta–Häggkvist degree
floor `q * d + 1 ≤ |V|` unconditionally satisfies `StarPlusDual q D` (and `StarPlus q D`). -/
theorem starPlusDual_of_diregular [Nonempty V] {q d : ℕ} (hq : 3 ≤ q) (hf2 : IsQFree D 2)
    (hout : ∀ i, (outN D i).card = d) (hin : ∀ j, (inN D j).card = d)
    (hch : q * d + 1 ≤ Fintype.card V) :
    StarPlusDual q D := by
  intro x h c hx hxs hc hh hhs _
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hsum_in : ∑ j : V, inLoad D x j = (d : ℝ) := by
    have h1 : (∑ j : V, inLoad D x j) = ∑ j : V, (1 : ℝ) * inLoad D x j := by simp
    rw [h1, sum_mul_inLoad_eq_outLoad]
    have h2 : ∀ i : V, outLoad D (fun _ => (1 : ℝ)) i = (d : ℝ) := fun i => by
      unfold outLoad; simp [hout i]
    simp_rw [h2, ← sum_mul, hxs, one_mul]
  have hc_le : c ≤ (d : ℝ) / (Fintype.card V : ℝ) := by
    have h1 : (Fintype.card V : ℝ) * c ≤ ∑ j : V, inLoad D x j := by
      have := sum_le_sum (s := univ) fun j _ => hc j
      simpa [nsmul_eq_mul] using this
    rw [hsum_in] at h1
    exact (le_div_iff₀ hn_pos).mpr (by linarith)
  have hsum_out : ∑ a : V, outLoad D h a = (d : ℝ) := by
    have h1 : (∑ a : V, outLoad D h a) = ∑ a : V, (1 : ℝ) * outLoad D h a := by simp
    rw [h1, ← sum_mul_inLoad_eq_outLoad]
    have h2 : ∀ j : V, inLoad D (fun _ => (1 : ℝ)) j = (d : ℝ) := fun j => by
      unfold inLoad; simp [hin j]
    simp_rw [h2, ← sum_mul, hhs, one_mul]
  have hsum_ne : ∑ a : V, nonEdgeLoad D x a = (Fintype.card V : ℝ) - 1 - 2 * (d : ℝ) := by
    have hpart : ∀ a : V, nonEdgeLoad D x a =
        1 - x a - outLoad D x a - inLoad D x a := fun a => by
      have := oriented_row_partition hf2 x a
      rw [hxs] at this; linarith
    simp_rw [hpart, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hxs, hsum_in]
    have hsum_outx : ∑ a : V, outLoad D x a = (d : ℝ) := by
      have h1 : (∑ a : V, outLoad D x a) = ∑ a : V, (1 : ℝ) * outLoad D x a := by simp
      rw [h1, ← sum_mul_inLoad_eq_outLoad]
      have h2 : ∀ j : V, inLoad D (fun _ => (1 : ℝ)) j = (d : ℝ) := fun j => by
        unfold inLoad; simp [hin j]
      simp_rw [h2, ← sum_mul, hxs, one_mul]
    linarith
  have htot : (Fintype.card V : ℝ) * (((q : ℝ) - 2) * (c - 1 / (q : ℝ))) ≤
      ∑ a : V, (nonEdgeLoad D x a - ((q : ℝ) - 2) * outLoad D h a) := by
    rw [sum_sub_distrib, ← mul_sum, hsum_ne, hsum_out]
    have hch_r : (q : ℝ) * (d : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hch
    have h1 : (Fintype.card V : ℝ) * c ≤ (d : ℝ) := by
      linarith [(le_div_iff₀ hn_pos).mp hc_le]
    have h2 : (Fintype.card V : ℝ) * (((q : ℝ) - 2) * (c - 1 / (q : ℝ))) ≤
        ((q : ℝ) - 2) * ((d : ℝ) - (Fintype.card V : ℝ) / (q : ℝ)) := by
      have : (Fintype.card V : ℝ) * (c - 1 / (q : ℝ)) ≤ (d : ℝ) - (Fintype.card V : ℝ) / (q : ℝ) := by
        ring_nf; linarith
      nlinarith
    have h3 : ((q : ℝ) - 2) * ((d : ℝ) - (Fintype.card V : ℝ) / (q : ℝ)) ≤
        (Fintype.card V : ℝ) - 1 - 2 * (d : ℝ) - ((q : ℝ) - 2) * (d : ℝ) := by
      have hdiff : ((Fintype.card V : ℝ) - 1 - 2 * (d : ℝ) - ((q : ℝ) - 2) * (d : ℝ)) -
          ((q : ℝ) - 2) * ((d : ℝ) - (Fintype.card V : ℝ) / (q : ℝ)) =
          (2 * ((q : ℝ) - 1) / (q : ℝ)) * ((Fintype.card V : ℝ) - (q : ℝ) * (d : ℝ) - 1) +
            ((q : ℝ) - 2) / (q : ℝ) := by
        field_simp [hqpos.ne']; ring
      have hpos1 : 0 ≤ (2 * ((q : ℝ) - 1) / (q : ℝ)) * ((Fintype.card V : ℝ) - (q : ℝ) * (d : ℝ) - 1) :=
        mul_nonneg (div_nonneg (by linarith) hqpos.le) (by linarith)
      have hpos2 : 0 ≤ ((q : ℝ) - 2) / (q : ℝ) := div_nonneg hq2 hqpos.le
      linarith
    linarith
  by_contra hnone
  push Not at hnone
  have hlt := sum_lt_sum_of_nonempty univ_nonempty fun a _ => hnone a
  rw [sum_const, card_univ, nsmul_eq_mul] at hlt
  linarith

end
end LeanCH.DirectCapstone
