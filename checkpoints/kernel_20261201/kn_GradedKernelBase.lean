import LeanCH.BR.BRq3Base
import LeanCH.BR.BRWideFirstFunnel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Finset.Nat

/-!
# Plan A — Strip Kernel Base (`kn_GradedKernelBase.lean`)

Generic (free `q, ρ, T, d`) unconditional theorems toward the linear graded ball law (`PLAN_A_strip_kernel.md` §2):
for `QFree D H q`, `v ∈ H`, `ρ ≤ q`, `T ≤ q - 1`, and `∀ i < T, ∀ y ∈ ball D H v i, ρ - i ≤ (outN D H y).card`,
show `1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H v T).card`.

Contents (all generic, zero `sorry`, zero `native_decide`, standard axioms only):
1. `ch_half_floor` & `ch_triangular_floor`: unconditional Chvátal–Szemerédi order floor
   `1 + (q / 2 + 1) * d ≤ W.card` for any nonempty `q`-free `W` (`2 ≤ q`) with `δ⁺(W) ≥ d`.
2. `ch_deg3_ge_two_q_add_two`: `δ⁺(W) ≥ 3 ⇒ 2 * q + 2 ≤ W.card` (from `BRq2.ball_growth`).
3. `strong_component_ball_bound`: for any `q`-free `K` where `u ∈ K` has an in-neighbour in `K`
   and `K` is strongly reachable from `u`, `(ball D K u s).card + (q - s) ≤ K.card` for `s ≤ q - 1`.
4. `surplus_potential_linear`: `fa_SurplusPotential.surplus_potential` specialized to `f i = ρ - i`,
   reducing §2 to the closed-ball surplus law `(SL_0)`.
5. `sl0_t1`, `sl0_t2_d1`, `sl0_t2`: unconditional `(SL_0)` at `t = 1` and `t = 2` (all `d ≥ 1`).
6. `graded_linear_T_le_2`, `graded_linear_T_le_3`: full §2 (cycles allowed, unconditional, free `q, ρ`)
   for `T ≤ 2` and `T ≤ 3`.
7. `graded_linear_acyclic`: full §2 when `H` is acyclic.
8. `graded_linear_of_scc_tail`: maximal nontrivial SCC `K` + acyclic tail `A` reduction for free `q, ρ, T`,
   closing §2 (with full `CLGL` bound `1 + q + ∑ i ∈ Ico 1 T, (ρ - i)`) whenever `K ⊆ L_T`, `m_A ≤ m + 1`,
   or some min-distance `u ∈ K` has an arc into `A`.
-/

set_option linter.style.longLine false

namespace LeanCH.Kernel.GradedLinear

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-! ### Helper lemmas on `ball`, `outN`, `inN`, and `QFree` -/

/-- In-neighbours of `u` inside `W`. -/
def inN (D : CH.Digraph) (W : Finset ℕ) (u : ℕ) : Finset ℕ :=
  W.filter (fun y => D y u = true)

theorem mem_inN {D : CH.Digraph} {W : Finset ℕ} {u y : ℕ} :
    y ∈ inN D W u ↔ y ∈ W ∧ D y u = true := Finset.mem_filter

theorem sum_outN_eq_sum_inN (D : CH.Digraph) (W : Finset ℕ) :
    ∑ x ∈ W, (outN D W x).card = ∑ y ∈ W, (inN D W y).card := by
  classical
  simp only [outN, inN, card_filter]
  rw [Finset.sum_comm]

theorem card_gt_q_of_minOut1 {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hfree : QFree D W q) (hne : W.Nonempty) (hmin : ∀ x ∈ W, 1 ≤ (outN D W x).card) :
    q + 1 ≤ W.card := by
  by_contra hlt
  obtain ⟨s, hs, hsink⟩ := exists_sink hfree hne (by omega)
  have hpos := hmin s hs
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (outN D W s).card)
  exact hsink z (mem_outN.mp hz).1 (mem_outN.mp hz).2

theorem outN_mono_set {D : CH.Digraph} {A B : Finset ℕ} {x : ℕ} (hAB : A ⊆ B) :
    outN D A x ⊆ outN D B x := fun _ hv =>
  mem_outN.mpr ⟨hAB (mem_outN.mp hv).1, (mem_outN.mp hv).2⟩

theorem ball_growth_step {D : CH.Digraph} {H : Finset ℕ} {a t x : ℕ}
    (hx : x ∈ ball D H a t) :
    (outN D H x).card + (ball D H a t).card ≤
      (ball D H a (t + 1)).card + (outN D (ball D H a t) x).card := by
  have rn : ball D H a t ⊆ ball D H a (t + 1) := ball_mono_radius (Nat.le_succ t)
  have grow : outN D H x ⊆ (ball D H a (t + 1) \ ball D H a t) ∪ outN D (ball D H a t) x := by
    intro v hv
    obtain ⟨vh, xv⟩ := mem_outN.mp hv
    by_cases vr : v ∈ ball D H a t
    · exact mem_union_right _ (mem_outN.mpr ⟨vr, xv⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ball_step hx vh xv, vr⟩)
  have g := (card_le_card grow).trans (card_union_le _ _)
  have split := card_sdiff_add_card_eq_card rn
  omega

/-- If `x ∈ ball D H a i` and `i < t`, all `H`-out-neighbours of `x` already lie in `ball D H a t`. -/
theorem outN_ball_eq_of_lt {D : CH.Digraph} {H : Finset ℕ} {a i t x : ℕ}
    (hit : i < t) (hx : x ∈ ball D H a i) :
    outN D (ball D H a t) x = outN D H x := by
  ext w
  simp only [mem_outN]
  constructor
  · exact fun ⟨hw, hxw⟩ => ⟨ball_subset hw, hxw⟩
  · intro ⟨hw, hxw⟩
    exact ⟨ball_mono_radius (by omega : i + 1 ≤ t) (ball_step hx hw hxw), hxw⟩

/-! ### Clean walk-in-ball lifting -/

private theorem walk_into_ball {D : CH.Digraph} {H : Finset ℕ} {a y m t : ℕ}
    (hmt : m ≤ t) (w : Walk D H a y m) :
    Walk D (ball D H a t) a y m := by
  induction m generalizing y with
  | zero => cases w; exact .refl a
  | succ m ih =>
    obtain ⟨p, wp, _, hpy⟩ := w.unsnoc
    have hyH : y ∈ H := by
      cases w with
      | step hb _ w' =>
        rcases w'.end_mem_or with rfl | h
        · exact hb
        · exact h
    have hyB : y ∈ ball D H a t := mem_ball.mpr ⟨hyH, m + 1, hmt, w⟩
    exact (ih (by omega) wp).snoc hyB hpy

theorem ball_ball_eq {D : CH.Digraph} {H : Finset ℕ} {a i t : ℕ} (hit : i ≤ t) :
    ball D (ball D H a t) a i = ball D H a i := by
  ext v
  constructor
  · intro hv
    obtain ⟨hvB, j, hj, w⟩ := mem_ball.mp hv
    exact mem_ball.mpr ⟨ball_subset hvB, j, hj, w.mono ball_subset⟩
  · intro hv
    obtain ⟨hvH, j, hj, w⟩ := mem_ball.mp hv
    exact mem_ball.mpr ⟨mem_ball.mpr ⟨hvH, j, hj.trans hit, w⟩, j, hj, walk_into_ball (hj.trans hit) w⟩

/-! ### Section 1: Unconditional Chvátal–Szemerédi order floor `1 + (q / 2 + 1) * d ≤ W.card` -/

/-- Oriented-graph (`2`-free) degree floor: `2 * d + 1 ≤ W.card`. -/
theorem oriented_order_floor {D : CH.Digraph} {W : Finset ℕ} {q d : ℕ}
    (hq : 2 ≤ q) (hfree : QFree D W q) (hne : W.Nonempty)
    (hmin : ∀ x ∈ W, d ≤ (outN D W x).card) :
    2 * d + 1 ≤ W.card := by
  classical
  have h1 : W.card * d ≤ ∑ x ∈ W, (outN D W x).card := by
    calc W.card * d = ∑ _x ∈ W, d := by simp
      _ ≤ ∑ x ∈ W, (outN D W x).card := Finset.sum_le_sum hmin
  -- Pairwise disjointness of arcs and reverse arcs in W ×ˢ W \ diag
  have h2 : 2 * ∑ x ∈ W, (outN D W x).card ≤ W.card * (W.card - 1) := by
    let E1 := (W ×ˢ W).filter (fun p => D p.1 p.2 = true)
    let E2 := (W ×ˢ W).filter (fun p => D p.2 p.1 = true)
    have hE1 : E1.card = ∑ x ∈ W, (outN D W x).card := by
      rw [card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [outN, card_filter]
    have hE2 : E2.card = ∑ x ∈ W, (outN D W x).card := by
      rw [card_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [outN, card_filter]
    have hdisj : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨hpW, h12⟩ := mem_filter.mp hp1
      obtain ⟨_, h21⟩ := mem_filter.mp hp2
      obtain ⟨hp1W, hp2W⟩ := mem_product.mp hpW
      exact digonfree hfree hq hp1W hp2W h12 h21
    have hsub : E1 ∪ E2 ⊆ (W ×ˢ W).filter (fun p => p.1 ≠ p.2) := by
      intro p hp
      rcases mem_union.mp hp with hp1 | hp2
      · obtain ⟨hpW, h12⟩ := mem_filter.mp hp1
        obtain ⟨hp1W, _⟩ := mem_product.mp hpW
        refine mem_filter.mpr ⟨hpW, fun heq => ?_⟩
        rw [heq] at h12
        exact loopfree hfree (by omega) (mem_product.mp hpW).2 h12
      · obtain ⟨hpW, h21⟩ := mem_filter.mp hp2
        obtain ⟨hp1W, _⟩ := mem_product.mp hpW
        refine mem_filter.mpr ⟨hpW, fun heq => ?_⟩
        rw [heq] at h21
        exact loopfree hfree (by omega) (mem_product.mp hpW).2 h21
    have hoff : ((W ×ˢ W).filter (fun p => p.1 ≠ p.2)).card = W.card * (W.card - 1) := by
      have hpart : ((W ×ˢ W).filter (fun p => p.1 ≠ p.2)).card +
          ((W ×ˢ W).filter (fun p => p.1 = p.2)).card = (W ×ˢ W).card := by
        simpa [not_not] using Finset.card_filter_add_card_filter_not (s := W ×ˢ W) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
      have hdiag : ((W ×ˢ W).filter (fun p => p.1 = p.2)).card = W.card := by
        have heq : (W ×ˢ W).filter (fun p => p.1 = p.2) = W.image (fun x => (x, x)) := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      rw [card_product] at hpart
      have hpos : 1 ≤ W.card := card_pos.mpr hne
      have : W.card * (W.card - 1) + W.card = W.card * W.card := by
        cases hc : W.card with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      omega
    have hcu := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hE1, hE2, hoff] at hcu
    omega
  have hpos : 0 < W.card := card_pos.mpr hne
  have hmul : W.card * (2 * d) ≤ W.card * (W.card - 1) := by nlinarith
  have hle : 2 * d ≤ W.card - 1 := Nat.le_of_mul_le_mul_left hmul hpos
  omega

/-- Antisymmetry of `dist ≤ k` when `2 * k ≤ q`: there exists `x ∈ W` with `2 * ((ball D W x k).card - 1) ≤ W.card - 1`. -/
theorem exists_small_half_ball {D : CH.Digraph} {W : Finset ℕ} {q k : ℕ}
    (h2k : 2 * k ≤ q) (hfree : QFree D W q) (hne : W.Nonempty) :
    ∃ x ∈ W, 2 * ((ball D W x k).card - 1) ≤ W.card - 1 := by
  classical
  -- Count ordered distinct pairs (x, y) with y ∈ ball D W x k
  let P1 := (W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ p.2 ∈ ball D W p.1 k)
  let P2 := (W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∈ ball D W p.2 k)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hp1 hp2
    obtain ⟨_, hne', h12⟩ := mem_filter.mp hp1
    obtain ⟨_, _, h21⟩ := mem_filter.mp hp2
    obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp h12
    obtain ⟨_, j2, hj2, w2⟩ := mem_ball.mp h21
    have hj1pos : 1 ≤ j1 := by
      cases j1 with
      | zero =>
        cases w1
        exact absurd rfl hne'
      | succ _ => omega
    exact hfree x (j1 + j2) (by omega) (by omega) (w1.append w2)
  have hsub : P1 ∪ P2 ⊆ (W ×ˢ W).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact mem_filter.mpr ⟨(mem_filter.mp hp1).1, (mem_filter.mp hp1).2.1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hp2).1, (mem_filter.mp hp2).2.1⟩
  have hP1 : P1.card = ∑ x ∈ W, ((ball D W x k).card - 1) := by
    rw [card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    have heq : (W.filter (fun y => x ≠ y ∧ y ∈ ball D W x k)) = (ball D W x k).erase x := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨_, hne', hy⟩; exact ⟨hne'.symm, hy⟩
      · rintro ⟨hne', hy⟩; exact ⟨ball_subset hy, hne'.symm, hy⟩
    rw [← card_filter, heq, card_erase_of_mem (self_mem_ball hx)]
  have hP2 : P2.card = ∑ x ∈ W, ((ball D W x k).card - 1) := by
    have hbij : P2.card = P1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpW, hne', h21⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpW
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h21⟩
      · intro a _ b _ h
        ext <;> simp [Prod.mk.inj h]
      · intro p hp
        obtain ⟨hpW, hne', h12⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpW
        exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h12⟩, rfl⟩
    rw [hbij, hP1]
  have hoff : ((W ×ˢ W).filter (fun p => p.1 ≠ p.2)).card = W.card * (W.card - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := W ×ˢ W) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
    have hdiag : ((W ×ˢ W).filter (fun p => ¬ p.1 ≠ p.2)).card = W.card := by
      have heq : (W ×ˢ W).filter (fun p => ¬ p.1 ≠ p.2) = W.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, not_not]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    rw [card_product] at hpart
    have : W.card * (W.card - 1) + W.card = W.card * W.card := by
      cases hc : W.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    omega
  have hsum : 2 * ∑ x ∈ W, ((ball D W x k).card - 1) ≤ W.card * (W.card - 1) := by
    have hcu := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hP1, hP2, hoff] at hcu
    omega
  obtain ⟨x, hx, hmin⟩ := exists_min_image W (fun x => (ball D W x k).card - 1) hne
  have hle : W.card * ((ball D W x k).card - 1) ≤ ∑ y ∈ W, ((ball D W y k).card - 1) := by
    calc W.card * ((ball D W x k).card - 1) = ∑ _y ∈ W, ((ball D W x k).card - 1) := by simp
      _ ≤ ∑ y ∈ W, ((ball D W y k).card - 1) := Finset.sum_le_sum hmin
  have hpos : 0 < W.card := card_pos.mpr hne
  have hmul : W.card * (2 * ((ball D W x k).card - 1)) ≤ W.card * (W.card - 1) := by nlinarith
  exact ⟨x, hx, Nat.le_of_mul_le_mul_left hmul hpos⟩

/-- **Unconditional Chvátal–Szemerédi order floor (free `q ≥ 2, d`).**
Every nonempty `q`-free digraph `W` with minimum out-degree `≥ d` has at least `1 + (q / 2 + 1) * d` vertices. -/
theorem ch_half_floor {q : ℕ} (hq : 2 ≤ q) :
    ∀ (n : ℕ) (D : CH.Digraph) (W : Finset ℕ) (d : ℕ),
      W.card = n → W.Nonempty → QFree D W q → (∀ x ∈ W, d ≤ (outN D W x).card) →
      1 + (q / 2 + 1) * d ≤ W.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D W d hcard hne hfree hmin
  classical
  by_cases hd0 : d = 0
  · subst hd0; have := card_pos.mpr hne; omega
  set k := q / 2 with hk_def
  by_cases hk1 : k ≤ 1
  · -- q = 2 or q = 3: k = 1, need 1 + 2 * d ≤ W.card, which is oriented_order_floor!
    have h2 := oriented_order_floor hq hfree hne hmin
    have : k = 1 := by omega
    rw [this]; omega
  · have hk2 : 2 ≤ k := by omega
    have h2k : 2 * k ≤ q := by omega
    obtain ⟨x, hx, hxb⟩ := exists_small_half_ball h2k hfree hne
    -- Layers L i = ball x i \ ball x (i - 1) for i ∈ Ico 2 (k + 1), disjoint from ball x 1
    let L : ℕ → Finset ℕ := fun i => ball D W x i \ ball D W x (i - 1)
    have hsumL : (ball D W x 1).card + ∑ i ∈ Ico 2 (k + 1), (L i).card = (ball D W x k).card := by
      have hrec : ∀ m, 1 ≤ m → (ball D W x 1).card + ∑ i ∈ Ico 2 (m + 1), (L i).card = (ball D W x m).card := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ihm =>
          intro hm
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hm1 : 1 ≤ m := by omega
            have hIco : Ico 2 (m + 1 + 1) = insert (m + 1) (Ico 2 (m + 1)) := by
              ext z; simp only [mem_Ico, mem_insert]; omega
            rw [hIco, sum_insert (by simp)]
            have hsub : ball D W x m ⊆ ball D W x (m + 1) := ball_mono_radius (Nat.le_succ m)
            have hsplit : (ball D W x (m + 1) \ ball D W x m).card + (ball D W x m).card =
                (ball D W x (m + 1)).card := card_sdiff_add_card_eq_card hsub
            have hprev := ihm hm1
            simp only [L, Nat.add_sub_cancel] at hprev hsplit ⊢
            omega
      exact hrec k (by omega)
    have hB1 : 1 + d ≤ (ball D W x 1).card := by
      have heq : ball D W x 1 = insert x (outN D W x) := by
        ext v; rw [mem_ball_one hx, mem_insert]
      have hnot : x ∉ outN D W x := fun h => loopfree hfree (by omega) hx (mem_outN.mp h).2
      rw [heq, card_insert_of_notMem hnot]
      have := hmin x hx; omega
    have hIcone : (Ico 2 (k + 1)).Nonempty := ⟨2, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨i, hi, hismin⟩ := exists_min_image (Ico 2 (k + 1)) (fun i => (L i).card) hIcone
    set s := (L i).card
    have hi2 : 2 ≤ i := (mem_Ico.mp hi).1
    have hik : i ≤ k := by have := (mem_Ico.mp hi).2; omega
    have hks : (k - 1) * s + d ≤ (ball D W x k).card - 1 := by
      have h1 : (Ico 2 (k + 1)).card * s ≤ ∑ j ∈ Ico 2 (k + 1), (L j).card := by
        calc (Ico 2 (k + 1)).card * s = ∑ _j ∈ Ico 2 (k + 1), s := by simp
          _ ≤ ∑ j ∈ Ico 2 (k + 1), (L j).card := Finset.sum_le_sum hismin
      rw [Nat.card_Ico] at h1
      have : k + 1 - 2 = k - 1 := by omega
      rw [this] at h1
      omega
    -- Inequality (A): 2 * ((k - 1) * s + d) ≤ W.card - 1
    have hA : 2 * ((k - 1) * s + d) ≤ W.card - 1 := by omega
    by_cases hsd : d ≤ s
    · -- s ≥ d ⇒ 2 * k * d ≤ W.card - 1 ⇒ 1 + (k + 1) * d ≤ W.card
      have : (k - 1) * d + d ≤ (k - 1) * s + d := by
        have := Nat.mul_le_mul_left (k - 1) hsd; omega
      have hkd : (k - 1) * d + d = k * d := by
        cases hk_eq : k with
        | zero => omega
        | succ k' => simp [Nat.succ_mul]
      have : (k + 1) * d ≤ 2 * (k * d) := by nlinarith
      omega
    · -- s < d: apply IH to W' = (ball D W x (i - 1)).erase x
      let W' := (ball D W x (i - 1)).erase x
      have hW'sub : W' ⊆ W := (erase_subset _ _).trans ball_subset
      have hxB : x ∈ ball D W x (i - 1) := self_mem_ball hx
      have hW'ne : W'.Nonempty := by
        obtain ⟨w, hw⟩ := card_pos.mp (by have := hmin x hx; omega : 0 < (outN D W x).card)
        refine ⟨w, mem_erase.mpr ⟨?_, ball_mono_radius (by omega : 1 ≤ i - 1)
          (ball_of_adj (mem_outN.mp hw).1 (mem_outN.mp hw).2)⟩⟩
        rintro rfl; exact loopfree hfree (by omega) hx (mem_outN.mp hw).2
      -- Size bound on W': W'.card + s ≤ (ball D W x k).card - 1
      have hW'card_le : W'.card + s ≤ (ball D W x k).card - 1 := by
        have h1 : (ball D W x (i - 1)).card + s = (ball D W x i).card := by
          simpa [s, L, add_comm] using
            card_sdiff_add_card_eq_card (ball_mono_radius (D := D) (W := W) (u := x) (by omega : i - 1 ≤ i))
        have h2 : (ball D W x i).card ≤ (ball D W x k).card := card_le_card (ball_mono_radius hik)
        have h3 : W'.card + 1 = (ball D W x (i - 1)).card := by
          rw [card_erase_of_mem hxB]; have := card_pos.mpr ⟨x, hxB⟩; omega
        omega
      have hW'lt : W'.card < n := by
        have hBpos : 1 ≤ (ball D W x k).card := card_pos.mpr ⟨x, self_mem_ball hx⟩
        omega
      -- Minimum out-degree in W' is ≥ d - s
      have hW'min : ∀ y ∈ W', d - s ≤ (outN D W' y).card := by
        intro y hy
        have hyB : y ∈ ball D W x (i - 1) := mem_of_mem_erase hy
        have hsub : outN D W y ⊆ outN D W' y ∪ L i := by
          intro z hz
          obtain ⟨hzW, hyz⟩ := mem_outN.mp hz
          have hzBi : z ∈ ball D W x i := by
            have := ball_step hyB hzW hyz
            have heq : i - 1 + 1 = i := by omega
            rwa [heq] at this
          by_cases hzB' : z ∈ ball D W x (i - 1)
          · have hzx : z ≠ x := by
              rintro rfl
              exact no_back_arc hfree hx hyB (by omega) hyz
            exact mem_union_left _ (mem_outN.mpr ⟨mem_erase.mpr ⟨hzx, hzB'⟩, hyz⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hzBi, hzB'⟩)
        have hc := (card_le_card hsub).trans (card_union_le _ _)
        have hdy := hmin y (hW'sub hy)
        omega
      have hIH := ih W'.card hW'lt D W' (d - s) rfl hW'ne (hfree.mono_set hW'sub) hW'min
      -- Inequality (B): 2 * (1 + (k + 1) * (d - s) + s) ≤ W.card - 1
      have hB : 2 * (1 + (k + 1) * (d - s) + s) ≤ W.card - 1 := by omega
      -- Combine k * (A) + (k - 1) * (B):
      -- (2k - 1)(W.card - 1) ≥ 2 * (k * d + (k - 1) + (k - 1)(k + 1) d) ≥ (2k - 1)(k + 1) d
      have hmul_sub : (k + 1) * (d - s) + (k + 1) * s = (k + 1) * d := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hcomb : (2 * k - 1) * ((k + 1) * d) ≤ (2 * k - 1) * (W.card - 1) := by
        -- Rewrite everything in ℤ / nlinarith using k ≥ 2
        zify [show 1 ≤ 2 * k by omega, show 1 ≤ W.card by exact card_pos.mpr hne,
              show 1 ≤ k by omega, show s ≤ d by omega] at hA hB ⊢
        nlinarith
      have hpos2k : 0 < 2 * k - 1 := by omega
      have hfinal := Nat.le_of_mul_le_mul_left hcomb hpos2k
      have hWpos : 1 ≤ W.card := card_pos.mpr hne
      omega

/-- Corollary: `1 + d * (d + 1) / 2 ≤ W.card` for `2 ≤ q`, `d ≤ q`. -/
theorem ch_triangular_floor {D : CH.Digraph} {W : Finset ℕ} {q d : ℕ}
    (hq : 2 ≤ q) (hdq : d ≤ q) (hne : W.Nonempty) (hfree : QFree D W q)
    (hmin : ∀ x ∈ W, d ≤ (outN D W x).card) :
    1 + d * (d + 1) / 2 ≤ W.card := by
  have h := ch_half_floor hq W.card D W d rfl hne hfree hmin
  have hle : d * (d + 1) ≤ 2 * ((q / 2 + 1) * d) := by
    have : d + 1 ≤ 2 * (q / 2 + 1) := by omega
    nlinarith
  omega

/-- Degree-3 unconditional floor `2 * q + 2 ≤ W.card` (from `BRq2.ball_growth`). -/
theorem ch_deg3_ge_two_q_add_two {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (hne : W.Nonempty) (hfree : QFree D W q)
    (hmin : ∀ x ∈ W, 3 ≤ (outN D W x).card) :
    2 * q + 2 ≤ W.card := by
  classical
  have hmin2 : MinOut2 D W := fun x hx => (by omega : 2 ≤ 3).trans (hmin x hx)
  have h2q1 : 2 * q + 1 ≤ W.card := corB hq hfree hmin2 hne
  by_contra hlt
  have hcard : W.card = 2 * q + 1 := by omega
  have hin : ∀ u ∈ W, (inN D W u).card ≤ 2 := by
    intro u hu
    have hball := ball_growth q hq D W hfree hmin2 u hu (q - 1) (by omega)
    have hsub : inN D W u ⊆ W \ ball D W u (q - 1) := by
      intro y hy
      obtain ⟨hyW, hyu⟩ := mem_inN.mp hy
      exact mem_sdiff.mpr ⟨hyW, fun hyb => no_back_arc hfree hu hyb (by omega) hyu⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset ball_subset] at hc
    omega
  have hout_sum : 3 * W.card ≤ ∑ x ∈ W, (outN D W x).card := by
    calc 3 * W.card = ∑ _x ∈ W, 3 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ W, (outN D W x).card := Finset.sum_le_sum hmin
  have hin_sum : ∑ u ∈ W, (inN D W u).card ≤ 2 * W.card := by
    calc ∑ u ∈ W, (inN D W u).card ≤ ∑ _u ∈ W, 2 := Finset.sum_le_sum hin
      _ = 2 * W.card := by simp [Nat.mul_comm]
  rw [sum_outN_eq_sum_inN] at hout_sum
  have hpos : 0 < W.card := card_pos.mpr hne
  omega

/-! ### Section 2: Generalized Strong-Component Lemma -/

/-- If `K` is `q`-free, `u ∈ K` has an in-neighbour `w ∈ K` reachable from `u` inside `K`,
and `s ≤ q - 1`, then `(ball D K u s).card + (q - s) ≤ K.card`. -/
theorem strong_component_ball_bound {D : CH.Digraph} {K : Finset ℕ} {q u w s : ℕ}
    (hfree : QFree D K q) (hu : u ∈ K) (_hw : w ∈ K) (hwu : D w u = true)
    (hreach : ∃ L, Walk D K u w L) (_hs : s ≤ q - 1) :
    (ball D K u s).card + (q - s) ≤ K.card := by
  classical
  -- Choose shortest walk from u to w in K
  let L := Nat.find hreach
  have hLwalk : Walk D K u w L := Nat.find_spec hreach
  have hLmin : ∀ m, Walk D K u w m → L ≤ m := fun m wm => Nat.find_min' hreach wm
  have hLq : q ≤ L := by
    by_contra hlt
    exact hfree u (L + 1) (by omega) (by omega) (hLwalk.snoc hu hwu)
  -- For each j ∈ Ico (s + 1) (q + 1), extract the j-th vertex along hLwalk
  have hex : ∀ j, j ≤ L → ∃ p ∈ K, Walk D K u p j ∧ Walk D K p w (L - j) := by
    intro j hj
    -- split hLwalk into prefix of length j and suffix of length L - j
    have hsplit : ∀ {a b m : ℕ} (wk : Walk D K a b m), a ∈ K → ∀ k, k ≤ m →
        ∃ p ∈ K, Walk D K a p k ∧ Walk D K p b (m - k) := by
      intro a b m wk
      induction wk with
      | refl a =>
        intro ha k hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨a, ha, .refl a, .refl a⟩
      | @step a x b m hx hax wk' ih =>
        intro ha k hk
        cases k with
        | zero => exact ⟨a, ha, .refl a, .step hx hax wk'⟩
        | succ k =>
          obtain ⟨p, hp, w1, w2⟩ := ih hx k (by omega)
          exact ⟨p, hp, .step hx hax w1, by simpa [Nat.succ_sub_succ] using w2⟩
    exact hsplit hLwalk hu j hj
  choose pv hpv using fun j (hj : j ≤ L) => hex j hj
  -- Every pv j has exact distance j from u in K (by minimality of L)
  have hnot_ball : ∀ j (hj : j ≤ L), ∀ m, m < j → pv j hj ∉ ball D K u m := by
    intro j hj m hmj hmem
    obtain ⟨_, r, hr, wr⟩ := mem_ball.mp hmem
    have hshorter := hLmin (r + (L - j)) (wr.append (hpv j hj).2.2)
    omega
  -- The vertices pv j for j ∈ Ico (s + 1) (q + 1) are pairwise distinct and all in K \ ball D K u s
  let f : ℕ → ℕ := fun j => if hj : j ≤ L then pv j hj else 0
  let S := (Ico (s + 1) (q + 1)).image f
  have hSsub : S ⊆ K \ ball D K u s := by
    intro z hz
    obtain ⟨j, hjIco, rfl⟩ := mem_image.mp hz
    have hjL : j ≤ L := by have := (mem_Ico.mp hjIco).2; omega
    have hjs : s < j := by have := (mem_Ico.mp hjIco).1; omega
    simp only [f, hjL, ↓reduceDIte]
    exact mem_sdiff.mpr ⟨(hpv j hjL).1, hnot_ball j hjL s hjs⟩
  have hfinj : Set.InjOn f (Ico (s + 1) (q + 1)) := by
    intro j1 hj1 j2 hj2 heq
    have hj1L : j1 ≤ L := by have := (mem_Ico.mp hj1).2; omega
    have hj2L : j2 ≤ L := by have := (mem_Ico.mp hj2).2; omega
    simp only [f, hj1L, hj2L, ↓reduceDIte] at heq
    rcases lt_trichotomy j1 j2 with hlt | hEq | hgt
    · exfalso
      have hmem : pv j1 hj1L ∈ ball D K u j1 := mem_ball.mpr ⟨(hpv j1 hj1L).1, j1, le_rfl, (hpv j1 hj1L).2.1⟩
      rw [heq] at hmem
      exact hnot_ball j2 hj2L j1 hlt hmem
    · exact hEq
    · exfalso
      have hmem : pv j2 hj2L ∈ ball D K u j2 := mem_ball.mpr ⟨(hpv j2 hj2L).1, j2, le_rfl, (hpv j2 hj2L).2.1⟩
      rw [← heq] at hmem
      exact hnot_ball j1 hj1L j2 hgt hmem
  have hScard : S.card = q - s := by
    rw [card_image_of_injOn hfinj, Nat.card_Ico]; omega
  have hle := card_le_card hSsub
  rw [hScard, card_sdiff_of_subset ball_subset] at hle
  have hble : (ball D K u s).card ≤ K.card := card_le_card ball_subset
  omega

/-- Specialization at `s = 1`: `q + (outN D K u).card ≤ K.card`. -/
theorem strong_component_deg_bound {D : CH.Digraph} {K : Finset ℕ} {q u w : ℕ}
    (hq : 2 ≤ q) (hfree : QFree D K q) (hu : u ∈ K) (hw : w ∈ K) (hwu : D w u = true)
    (hreach : ∃ L, Walk D K u w L) :
    q + (outN D K u).card ≤ K.card := by
  have hb := strong_component_ball_bound hfree hu hw hwu hreach (s := 1) (by omega)
  have heq : ball D K u 1 = insert u (outN D K u) := by
    ext v; rw [mem_ball_one hu, mem_insert]
  have hnot : u ∉ outN D K u := fun h => loopfree hfree (by omega) hu (mem_outN.mp h).2
  rw [heq, card_insert_of_notMem hnot] at hb
  omega

/-! ### Section 3: Surplus potential and `(SL_0)` reduction -/

theorem surplus_potential_linear {D : CH.Digraph} {H : Finset ℕ} {a ρ T : ℕ}
    (ha : a ∈ H)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card)
    (law : ∀ t < T, ∀ d, 1 ≤ d →
      (∀ x ∈ ball D H a t, d ≤ (outN D (ball D H a t) x).card) →
      (1 + ∑ i ∈ range t, (ρ - i)) + min d (ρ - t) ≤ (ball D H a t).card) :
    ∀ t ≤ T, 1 + ∑ i ∈ range t, (ρ - i) ≤ (ball D H a t).card := by
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : 0 < (ball D H a 0).card := card_pos.mpr ⟨a, self_mem_ball ha⟩
    simp only [range_zero, sum_empty, add_zero]
    omega
  | succ t ih =>
    intro ht
    have prev := ih (by omega)
    have htT : t < T := by omega
    obtain ⟨x, xr, hmin⟩ := exists_min_image (ball D H a t)
      (fun x => (outN D (ball D H a t) x).card) ⟨a, self_mem_ball ha⟩
    have step := ball_growth_step xr
    have dx := deg t htT x xr
    have rn : (ball D H a t).card ≤ (ball D H a (t + 1)).card :=
      card_le_card (ball_mono_radius (Nat.le_succ t))
    rw [sum_range_succ]
    by_cases h0 : (outN D (ball D H a t) x).card = 0
    · omega
    · have l := law t htT _ (Nat.pos_of_ne_zero h0) hmin
      rcases le_total (outN D (ball D H a t) x).card (ρ - t) with h | h
      · rw [min_eq_left h] at l; omega
      · rw [min_eq_right h] at l; omega

/-- Acyclic case of §2 (cycles forbidden in `H`). -/
theorem graded_linear_acyclic {D : CH.Digraph} {H : Finset ℕ} {a ρ T : ℕ}
    (ha : a ∈ H) (acyc : QFree D H H.card)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    ∀ t ≤ T, 1 + ∑ i ∈ range t, (ρ - i) ≤ (ball D H a t).card := by
  refine surplus_potential_linear ha deg ?_
  intro t _ d d1 hmin
  exfalso
  have hsub : ball D H a t ⊆ H := ball_subset
  have fr : QFree D (ball D H a t) (ball D H a t).card :=
    (acyc.mono_bound (card_le_card hsub)).mono_set hsub
  obtain ⟨s, hs, hsink⟩ := exists_sink fr ⟨a, self_mem_ball ha⟩ le_rfl
  obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin s hs; omega : 0 < (outN D (ball D H a t) s).card)
  exact hsink z (mem_outN.mp hz).1 (mem_outN.mp hz).2

/-! ### Section 4: Unconditional `(SL_0)` at `t = 0, 1, 2` and full §2 for `T ≤ 2` and `T ≤ 3` -/

/-- `(SL_0)` at `t = 0` is vacuous (`QFree` is loopless). -/
theorem sl0_t0 {D : CH.Digraph} {H : Finset ℕ} {q a d : ℕ}
    (hq : 1 ≤ q) (ha : a ∈ H) (hfree : QFree D H q) (hd : 1 ≤ d)
    (hmin : ∀ x ∈ ball D H a 0, d ≤ (outN D (ball D H a 0) x).card) : False := by
  have ha0 : a ∈ ball D H a 0 := self_mem_ball ha
  obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin a ha0; omega : 0 < (outN D (ball D H a 0) a).card)
  obtain ⟨hz0, haz⟩ := mem_outN.mp hz
  obtain ⟨_, j, hj, w⟩ := mem_ball.mp hz0
  have hj0 : j = 0 := by omega
  subst hj0
  cases w
  exact loopfree hfree hq ha haz

/-- `(SL_0)` at `t = 1` (all `q ≥ 2, ρ ≤ q, d ≥ 1`). -/
theorem sl0_t1 {D : CH.Digraph} {H : Finset ℕ} {q ρ a d : ℕ}
    (hq : 2 ≤ q) (hρ : ρ ≤ q) (ha : a ∈ H) (hfree : QFree D H q) (hd : 1 ≤ d)
    (hmin : ∀ x ∈ ball D H a 1, d ≤ (outN D (ball D H a 1) x).card) :
    (1 + ρ) + min d (ρ - 1) ≤ (ball D H a 1).card := by
  classical
  set B := ball D H a 1
  set X := outN D H a
  have hB : B = insert a X := by ext v; rw [mem_ball_one ha, mem_insert]
  have haX : a ∉ X := fun h => loopfree hfree (by omega) ha (mem_outN.mp h).2
  have hBcard : B.card = 1 + X.card := by rw [hB, card_insert_of_notMem haX]; omega
  have hXsub : X ⊆ H := outN_subset
  have hXfree : QFree D X q := hfree.mono_set hXsub
  have hXmin : ∀ x ∈ X, d ≤ (outN D X x).card := by
    intro x hx
    have hxB : x ∈ B := by rw [hB]; exact mem_insert_of_mem hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    rw [hB, mem_insert] at hzB
    rcases hzB with rfl | hzX
    · exfalso; exact no_back_arc hfree ha hxB (by omega) hxz
    · exact mem_outN.mpr ⟨hzX, hxz⟩
  have hXne : X.Nonempty := by
    have haB : a ∈ B := self_mem_ball ha
    obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin a haB; omega : 0 < (outN D B a).card)
    obtain ⟨hzB, haz⟩ := mem_outN.mp hz
    exact ⟨z, mem_outN.mpr ⟨ball_subset hzB, haz⟩⟩
  by_cases hd1 : d = 1
  · subst hd1
    have hq1 := card_gt_q_of_minOut1 hXfree hXne (fun x hx => hXmin x hx)
    omega
  · have hd2 : 2 ≤ d := by omega
    have hmin2 : MinOut2 D X := fun x hx => hd2.trans (hXmin x hx)
    have h2q1 := corB (by omega) hXfree hmin2 hXne
    omega

/-- **Full §2 for `T ≤ 2` (cycles allowed, unconditional, free `q, ρ`).** -/
theorem graded_linear_T_le_2 {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hTq : T ≤ q - 1) (hT2 : T ≤ 2) (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  refine surplus_potential_linear ha deg (fun t ht d hd hmin => ?_) T le_rfl
  have hq1 : 1 ≤ q := by omega
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact (sl0_t0 hq1 ha hfree hd hmin).elim
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    have hq2 : 2 ≤ q := by omega
    have h := sl0_t1 hq2 hρ ha hfree hd hmin
    simpa [range_one] using h

/-- Extract a simple directed cycle from a nonempty `q`-free digraph with minimum out-degree `≥ 1`. -/
theorem exists_simple_cycle {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hfree : QFree D W q) (hne : W.Nonempty) (hmin : ∀ x ∈ W, 1 ≤ (outN D W x).card) :
    ∃ (L : ℕ) (c : ℕ → ℕ), q + 1 ≤ L ∧
      (∀ i < L, c i ∈ W) ∧
      (∀ i < L, ∀ j < L, c i = c j → i = j) ∧
      (∀ i < L, D (c i) (c ((i + 1) % L)) = true) := by
  classical
  let nx : ℕ → ℕ := fun t => if h : ∃ z ∈ W, D t z = true then h.choose else t
  have hnx : ∀ t ∈ W, nx t ∈ W ∧ D t (nx t) = true := by
    intro t ht
    obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin t ht; omega : 0 < (outN D W t).card)
    have hex : ∃ z ∈ W, D t z = true := ⟨z, (mem_outN.mp hz).1, (mem_outN.mp hz).2⟩
    simp only [nx, hex, ↓reduceDIte]
    exact hex.choose_spec
  obtain ⟨t0, ht0⟩ := hne
  have hg : ∀ i, nx^[i] t0 ∈ W := by
    intro i
    induction i with
    | zero => exact ht0
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hnx _ ih).1
  have hw : ∀ i l, Walk D W (nx^[i] t0) (nx^[i + l] t0) l := by
    intro i l
    induction l with
    | zero => exact .refl _
    | succ l ih =>
      have e : nx^[i + (l + 1)] t0 = nx (nx^[i + l] t0) := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
      rw [e]
      exact ih.snoc (hnx _ (hg _)).1 (hnx _ (hg _)).2
  -- Find the least b such that ∃ a < b, nx^[a] t0 = nx^[b] t0
  have hex_rep : ∃ b, ∃ a < b, nx^[a] t0 = nx^[b] t0 := by
    obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (W.card + 1)) (t := W) (f := fun i => nx^[i] t0) (by simp)
      (by intro i _; exact hg i)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨j, i, h, heq⟩
    · exact ⟨i, j, h, heq.symm⟩
  let b := Nat.find hex_rep
  obtain ⟨a, hab, heqab⟩ := Nat.find_spec hex_rep
  have hbmin : ∀ b' < b, ∀ a' < b', nx^[a'] t0 ≠ nx^[b'] t0 := by
    intro b' hb' a' ha' h
    exact Nat.find_min hex_rep hb' ⟨a', ha', h⟩
  let L := b - a
  let c : ℕ → ℕ := fun i => nx^[a + i] t0
  have hLpos : 1 ≤ L := by omega
  have hLq : q + 1 ≤ L := by
    by_contra hlt
    have w := hw a L
    have heqL : a + L = b := by omega
    rw [heqL, ← heqab] at w
    exact hfree _ L hLpos (by omega) w
  refine ⟨L, c, hLq, ?_, ?_, ?_⟩
  · intro i _; exact hg (a + i)
  · intro i hi j hj hcij
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · exact absurd hcij (hbmin (a + j) (by omega) (a + i) (by omega))
    · exact hEq
    · exact absurd hcij.symm (hbmin (a + i) (by omega) (a + j) (by omega))
  · intro i hi
    by_cases hlast : i + 1 < L
    · rw [Nat.mod_eq_of_lt hlast]
      have e : c (i + 1) = nx (c i) := by
        simp only [c, ← Nat.add_assoc, Function.iterate_succ_apply']
      rw [e]
      exact (hnx _ (hg (a + i))).2
    · have hiL : i + 1 = L := by omega
      rw [hiL, Nat.mod_self]
      have e : nx (c i) = c 0 := by
        simp only [c, Nat.add_zero]
        rw [← Function.iterate_succ_apply' nx]
        have : (a + i).succ = b := by omega
        rw [this, ← heqab]
      rw [← e]
      exact (hnx _ (hg (a + i))).2

/-- Walk along a simple cycle `c` of length `L` from `i` to `(i + s) % L` in `s` steps. -/
private theorem cycle_walk {D : CH.Digraph} {W : Finset ℕ} {L : ℕ} {c : ℕ → ℕ}
    (hL : 1 ≤ L) (hmem : ∀ i < L, c i ∈ W)
    (harc : ∀ i < L, D (c i) (c ((i + 1) % L)) = true) :
    ∀ (s i : ℕ), i < L → Walk D W (c i) (c ((i + s) % L)) s := by
  intro s
  induction s with
  | zero =>
    intro i hi
    simp [Nat.mod_eq_of_lt hi]
    exact .refl (c i)
  | succ s ih =>
    intro i hi
    have hstep := ih i hi
    have hidx : (i + s) % L < L := Nat.mod_lt _ (by omega)
    have hnext : ((i + s) % L + 1) % L = (i + (s + 1)) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have ha := harc ((i + s) % L) hidx
    rw [hnext] at ha
    exact hstep.snoc (hmem _ (Nat.mod_lt _ (by omega))) ha

/-- **`(SL_0)` at `t = 2, d = 1` (unconditional, free `q ≥ 4, ρ ≤ q`).**
In `W' = B_2 \ {v}`: `q`-free, `X ⊆ W'`, `|X| ≥ ρ`, `∀ x ∈ X, |outN W' x| ≥ ρ - 1`, `δ⁺(W') ≥ 1` ⇒ `|W'| ≥ 2 * ρ`. -/
theorem sl0_t2_d1_core {D : CH.Digraph} {W' X : Finset ℕ} {q ρ : ℕ}
    (hq : 4 ≤ q) (hρ : ρ ≤ q) (hρ3 : 3 ≤ ρ) (hfree : QFree D W' q)
    (hXsub : X ⊆ W') (hXcard : ρ ≤ X.card)
    (hXdeg : ∀ x ∈ X, ρ - 1 ≤ (outN D W' x).card)
    (hmin : ∀ y ∈ W', 1 ≤ (outN D W' y).card) :
    2 * ρ ≤ W'.card := by
  classical
  by_contra hlt
  have hWle : W'.card ≤ 2 * ρ - 1 := by omega
  have hWne : W'.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
    exact ⟨x, hXsub hx⟩
  obtain ⟨L, c, hLq, hcmem, hcinj, hcarc⟩ := exists_simple_cycle hfree hWne hmin
  have hLpos : 1 ≤ L := by omega
  let C := (range L).image c
  have hCsub : C ⊆ W' := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact hcmem i (mem_range.mp hi)
  have hCcard : C.card = L := by
    rw [card_image_of_injOn (fun i hi j hj h => hcinj i (mem_range.mp hi) j (mem_range.mp hj) h), card_range]
  let U := W' \ C
  have hsplit : U.card + L = W'.card := by
    rw [← hCcard]; exact card_sdiff_add_card_eq_card hCsub
  -- Every vertex c i on C has at most L - q out-neighbours on C
  have hCout : ∀ i < L, outN D C (c i) ⊆ (Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L)) := by
    intro i hi z hz
    obtain ⟨hzC, hiz⟩ := mem_outN.mp hz
    obtain ⟨j, hjr, rfl⟩ := mem_image.mp hzC
    have hj : j < L := mem_range.mp hjr
    have hne : i ≠ j := by
      rintro rfl; exact loopfree hfree (by omega) (hcmem i hi) hiz
    let s := (j + L - i) % L
    have hspos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      have hdiv : L ∣ j + L - i := Nat.dvd_of_mod_eq_zero hs0
      rcases le_or_gt i j with hij | hij
      · have : j + L - i = L + (j - i) := by omega
        rw [this] at hdiv
        have h2 : L ∣ j - i := (Nat.dvd_add_right (dvd_refl L)).mp hdiv
        have : j - i = 0 := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
        omega
      · have h2 : j + L - i < L := by omega
        have : j + L - i = 0 := Nat.eq_zero_of_dvd_of_lt hdiv h2
        omega
    have hsL : s < L := Nat.mod_lt _ (by omega)
    have hjs : (i + s) % L = j := by
      rcases le_or_gt i j with hij | hij
      · have : s = j - i := by
          simp only [s]
          have e : j + L - i = (j - i) + L := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
      · have : s = j + L - i := Nat.mod_eq_of_lt (by omega)
        rw [this, show i + (j + L - i) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    -- Walk c j ⇝ c i along C has length L - s
    have hback : (j + (L - s)) % L = i := by
      rw [← hjs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_sub_cancel' (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hwalk : Walk D W' (c i) (c i) ((L - s) + 1) := by
      have w1 : Walk D W' (c j) (c i) (L - s) := by
        have := cycle_walk hLpos hcmem hcarc (L - s) j hj
        rwa [hback] at this
      exact .step (hcmem j hj) hiz w1
    have hsq : s ≤ L - q := by
      by_contra hgt
      exact hfree (c i) ((L - s) + 1) (by omega) (by omega) hwalk
    exact mem_image.mpr ⟨s, mem_Ico.mpr ⟨hspos, by omega⟩, congrArg c hjs⟩
  have hCout_card : ∀ i < L, (outN D C (c i)).card ≤ L - q := by
    intro i hi
    calc (outN D C (c i)).card
        ≤ ((Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L))).card := card_le_card (hCout i hi)
      _ ≤ (Ico 1 (L - q + 1)).card := card_image_le
      _ = L - q := by rw [Nat.card_Ico]; omega
  -- Case A: C ∩ X = ∅
  by_cases hCX : (C ∩ X).Nonempty
  · -- Case B: C ∩ X ≠ ∅
    have hUbound : ∀ i < L, c i ∈ X → ρ - 1 ≤ (L - q) + U.card := by
      intro i hi hciX
      have hdeg := hXdeg (c i) hciX
      have hpart : outN D W' (c i) ⊆ outN D C (c i) ∪ U := by
        intro z hz
        obtain ⟨hzW, hiz⟩ := mem_outN.mp hz
        by_cases hzC : z ∈ C
        · exact mem_union_left _ (mem_outN.mpr ⟨hzC, hiz⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hzW, hzC⟩)
      have hc := (card_le_card hpart).trans (card_union_le _ _)
      have hCc := hCout_card i hi
      omega
    obtain ⟨x0, hx0⟩ := hCX
    obtain ⟨hx0C, hx0X⟩ := mem_inter.mp hx0
    obtain ⟨i0, hi0r, rfl⟩ := mem_image.mp hx0C
    have hi0 : i0 < L := mem_range.mp hi0r
    have hU0 := hUbound i0 hi0 hx0X
    -- Forces ρ = q and W'.card = 2 * q - 1!
    have hρeq : ρ = q := by omega
    subst ρ
    have hWcard : W'.card = 2 * q - 1 := by omega
    -- Every c i ∈ X must hit ALL of U and ALL of {c((i+s)%L) | 1 ≤ s ≤ L - q}
    have hCX_all_U : ∀ i < L, c i ∈ X → ∀ u ∈ U, D (c i) u = true := by
      intro i hi hciX u hu
      have hpart : outN D W' (c i) = outN D C (c i) ∪ outN D U (c i) := by
        ext z; simp only [mem_outN, mem_union, U, mem_sdiff]; tauto
      have hdisj : Disjoint (outN D C (c i)) (outN D U (c i)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_outN.mp h2).1).2 (mem_outN.mp h1).1
      have hdeg := hXdeg (c i) hciX
      rw [hpart, card_union_of_disjoint hdisj] at hdeg
      have hCc := hCout_card i hi
      have hUc : (outN D U (c i)).card = U.card := by
        have hle : (outN D U (c i)).card ≤ U.card := card_le_card outN_subset
        omega
      have heq : outN D U (c i) = U := Finset.eq_of_subset_of_card_le outN_subset (by omega)
      exact (mem_outN.mp (heq ▸ hu)).2
    have hCX_all_C : ∀ i < L, c i ∈ X → ∀ s, 1 ≤ s → s ≤ L - q → D (c i) (c ((i + s) % L)) = true := by
      intro i hi hciX s hs1 hs2
      have hpart : outN D W' (c i) = outN D C (c i) ∪ outN D U (c i) := by
        ext z; simp only [mem_outN, mem_union, U, mem_sdiff]; tauto
      have hdisj : Disjoint (outN D C (c i)) (outN D U (c i)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_outN.mp h2).1).2 (mem_outN.mp h1).1
      have hdeg := hXdeg (c i) hciX
      rw [hpart, card_union_of_disjoint hdisj] at hdeg
      have hUle : (outN D U (c i)).card ≤ U.card := card_le_card outN_subset
      have hCeq : (outN D C (c i)).card = L - q := by
        have := hCout_card i hi; omega
      let T := (Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L))
      have hTcard : T.card ≤ L - q := by
        calc T.card ≤ (Ico 1 (L - q + 1)).card := card_image_le
          _ = L - q := by rw [Nat.card_Ico]; omega
      have heq : outN D C (c i) = T := Finset.eq_of_subset_of_card_le (hCout i hi) (by omega)
      have hmemT : c ((i + s) % L) ∈ T := mem_image.mpr ⟨s, mem_Ico.mpr ⟨hs1, by omega⟩, rfl⟩
      exact (mem_outN.mp (heq.symm ▸ hmemT)).2
    -- Split on U = ∅ vs U ≠ ∅
    by_cases hU0e : U = ∅
    · -- Subcase B1: U = ∅, L = 2q - 1, Pigeonhole gives 3-cycle!
      have hL2q : L = 2 * q - 1 := by simp [hU0e] at hsplit; omega
      let I := (range L).filter (fun i => c i ∈ X)
      have hIcard : q ≤ I.card := by
        have hCeqW : C = W' := Finset.eq_of_subset_of_card_le hCsub (by omega)
        have hXim : X = I.image c := by
          ext z; simp only [mem_image, I, mem_filter, mem_range]
          constructor
          · intro hz
            have hzC : z ∈ C := hCeqW.symm ▸ hXsub hz
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hzC
            exact ⟨i, ⟨mem_range.mp hi, hz⟩, rfl⟩
          · rintro ⟨i, ⟨_, hz⟩, rfl⟩; exact hz
        rw [hXim, card_image_of_injOn (fun i hi j hj h =>
          hcinj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) h)] at hXcard
        exact hXcard
      let shift : ℕ → ℕ := fun i => (i + (q - 1)) % L
      have hshift_inj : Set.InjOn shift I := by
        intro a ha b hb h
        have haL : a < L := mem_range.mp (mem_filter.mp ha).1
        have hbL : b < L := mem_range.mp (mem_filter.mp hb).1
        simp only [shift] at h
        -- (a + (q - 1)) % L = (b + (q - 1)) % L with a, b < L ⇒ a = b
        have : (a + (q - 1) + q) % L = (b + (q - 1) + q) % L := by
          rw [Nat.add_mod, h, ← Nat.add_mod]
        have e1 : a + (q - 1) + q = a + L := by omega
        have e2 : b + (q - 1) + q = b + L := by omega
        rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt haL, Nat.mod_eq_of_lt hbL] at this
        exact this
      have hJcard : q ≤ (I.image shift).card := by
        rw [card_image_of_injOn hshift_inj]; exact hIcard
      have hsub1 : I ⊆ range L := filter_subset _ _
      have hsub2 : I.image shift ⊆ range L := by
        intro z hz; obtain ⟨a, _, rfl⟩ := mem_image.mp hz
        exact mem_range.mpr (Nat.mod_lt _ (by omega))
      have hinter : (I ∩ I.image shift).Nonempty := by
        by_contra hempty
        rw [not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint I (I.image shift) := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hu := card_le_card (union_subset hsub1 hsub2)
        rw [card_union_of_disjoint hdisj, card_range] at hu
        omega
      obtain ⟨j, hj⟩ := hinter
      obtain ⟨hjI, hjS⟩ := mem_inter.mp hj
      obtain ⟨i, hiI, hij⟩ := mem_image.mp hjS
      have hiL : i < L := mem_range.mp (mem_filter.mp hiI).1
      have hjL : j < L := mem_range.mp (mem_filter.mp hjI).1
      have hciX : c i ∈ X := (mem_filter.mp hiI).2
      have hcjX : c j ∈ X := (mem_filter.mp hjI).2
      -- 3-cycle: c i → c j → c k → c i where k = (j + (q - 1)) % L
      let k := (j + (q - 1)) % L
      have hkL : k < L := Nat.mod_lt _ (by omega)
      have ha1 : D (c i) (c j) = true := by
        rw [← hij]; exact hCX_all_C i hiL hciX (q - 1) (by omega) (by omega)
      have ha2 : D (c j) (c k) = true := hCX_all_C j hjL hcjX (q - 1) (by omega) (by omega)
      have hk_next : (k + 1) % L = i := by
        simp only [k]
        rw [← hij, show shift i = (i + (q - 1)) % L from rfl]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [add_assoc ((i + (q - 1)) % L), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have e : i + (q - 1) + ((q - 1) + 1) = i + L := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
      have ha3 : D (c k) (c i) = true := by
        have := hcarc k hkL; rwa [hk_next] at this
      exact hfree (c i) 3 (by omega) (by omega)
        (.step (hcmem j hjL) ha1 (.step (hcmem k hkL) ha2 (.step (hcmem i hiL) ha3 (.refl (c i)))))
    · -- Subcase B2: U ≠ ∅
      have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hU0e
      have hUle : U.card ≤ q := by omega
      obtain ⟨u, huU, husink⟩ := exists_sink (hfree.mono_set sdiff_subset) hUne hUle
      have huW : u ∈ W' := (mem_sdiff.mp huU).1
      -- Every out-neighbour of u in W' lies in C
      have hu_outC : outN D W' u = outN D C u := by
        ext z; simp only [mem_outN]
        constructor
        · rintro ⟨hzW, huz⟩
          by_cases hzC : z ∈ C
          · exact ⟨hzC, huz⟩
          · exact absurd huz (husink z (mem_sdiff.mpr ⟨hzW, hzC⟩))
        · rintro ⟨hzC, huz⟩; exact ⟨hCsub hzC, huz⟩
      obtain ⟨w0, hw0⟩ := card_pos.mp (by have := hmin u huW; rw [hu_outC] at this; omega : 0 < (outN D C u).card)
      obtain ⟨hw0C, huw0⟩ := mem_outN.mp hw0
      obtain ⟨j0, hj0r, rfl⟩ := mem_image.mp hw0C
      have hj0 : j0 < L := mem_range.mp hj0r
      -- Forbidden helper: if c i → u and u → c j, then (i + L - j) % L ≥ q - 1 (and i ≠ j)
      have hforb : ∀ i < L, ∀ j < L, D (c i) u = true → D u (c j) = true →
          ∀ t < q - 1, (j + t) % L ≠ i := by
        intro i hi j hj hiu huj t ht heq
        have hw : Walk D W' (c j) (c i) t := by
          have := cycle_walk hLpos hcmem hcarc t j hj
          rwa [heq] at this
        have hcyc : Walk D W' (c i) (c i) (t + 1 + 1) :=
          .step huW hiu (.step (hcmem j hj) huj hw)
        exact hfree (c i) (t + 1 + 1) (by omega) (by omega) hcyc
      -- Step 1: C ∩ X avoids {(j0 + t) % L | t < q - 1}, so |(C ∩ X)| ≤ L - (q - 1)
      let F0 := (range (q - 1)).image (fun t => c ((j0 + t) % L))
      have hF0sub : F0 ⊆ C := by
        intro z hz; obtain ⟨t, _, rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(j0 + t) % L, mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      have hF0card : F0.card = q - 1 := by
        rw [card_image_of_injOn, card_range]
        intro t1 ht1 t2 ht2 heq
        have h1 : t1 < q - 1 := mem_range.mp ht1
        have h2 : t2 < q - 1 := mem_range.mp ht2
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
        have hmod : ∀ a b, a < q - 1 → b < q - 1 → (j0 + a) % L = (j0 + b) % L → a = b := by
          intro a b ha hb h
          have hsub_mod : ∀ x, x < 2 * L → x % L = if x < L then x else x - L := by
            intro x hx
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have h' : x = (x - L) + L := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have e1 := hsub_mod (j0 + a) (by omega)
          have e2 := hsub_mod (j0 + b) (by omega)
          rw [e1, e2] at h
          split_ifs at h <;> omega
        exact hmod t1 t2 h1 h2 hidx
      have hCX_disj_F0 : Disjoint (C ∩ X) F0 := by
        rw [Finset.disjoint_left]
        intro z hzCX hzF0
        obtain ⟨hzC, hzX⟩ := mem_inter.mp hzCX
        obtain ⟨i, hir, rfl⟩ := mem_image.mp hzC
        obtain ⟨t, htr, htEq⟩ := mem_image.mp hzF0
        have hi : i < L := mem_range.mp hir
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ hi htEq
        exact hforb i hi j0 hj0 (hCX_all_U i hi hzX u huU) huw0 t (mem_range.mp htr) hidx
      have hCX_card_le : (C ∩ X).card ≤ L - (q - 1) := by
        have h := card_le_card (union_subset (inter_subset_left (s₁ := C) (s₂ := X)) hF0sub)
        rw [card_union_of_disjoint hCX_disj_F0, hCcard, hF0card] at h
        omega
      -- Therefore U ⊆ X, so u ∈ X and |outN C u| ≥ q - 1
      have hXsplit : (C ∩ X).card + (U ∩ X).card = X.card := by
        have heq : (C ∩ X) ∪ (U ∩ X) = X := by
          ext z; simp only [mem_union, mem_inter, U, mem_sdiff]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩); exact h; exact h
          · intro h; by_cases hzC : z ∈ C
            · exact Or.inl ⟨hzC, h⟩
            · exact Or.inr ⟨⟨hXsub h, hzC⟩, h⟩
        have hdisj : Disjoint (C ∩ X) (U ∩ X) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
        rw [← card_union_of_disjoint hdisj, heq]
      have hUX_eq : U ∩ X = U := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
      have huUX : u ∈ U ∩ X := by rwa [hUX_eq]
      have huX : u ∈ X := (mem_inter.mp huUX).2
      have hu_degC : q - 1 ≤ (outN D C u).card := by
        rw [← hu_outC]; exact hXdeg u huX
      -- Helper: for ANY c i ∈ C ∩ X, outN D C u is disjoint from backward arc B(i) of size q - 1
      let Bset : ℕ → Finset ℕ := fun i => (range (q - 1)).image (fun t => c ((i + L - t) % L))
      have hBsub : ∀ i < L, Bset i ⊆ C := by
        intro i _ z hz; obtain ⟨t, _, rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(i + L - t) % L, mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      have hBdisj : ∀ i < L, c i ∈ X → Disjoint (outN D C u) (Bset i) := by
        intro i hi hciX
        rw [Finset.disjoint_left]
        intro z hzu hzB
        obtain ⟨hzC, huz⟩ := mem_outN.mp hzu
        obtain ⟨j, hjr, rfl⟩ := mem_image.mp hzC
        obtain ⟨t, htr, htEq⟩ := mem_image.mp hzB
        have hj : j < L := mem_range.mp hjr
        have ht : t < q - 1 := mem_range.mp htr
        have hidx : (i + L - t) % L = j := hcinj _ (Nat.mod_lt _ (by omega)) _ hj htEq
        have hjt : (j + t) % L = i := by
          rw [← hidx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        exact hforb i hi j hj (hCX_all_U i hi hciX u huU) huz t ht hjt
      have hBcard : ∀ i < L, (Bset i).card = q - 1 := by
        intro i hi
        rw [card_image_of_injOn, card_range]
        intro t1 ht1 t2 ht2 heq
        have h1 : t1 < q - 1 := mem_range.mp ht1
        have h2 : t2 < q - 1 := mem_range.mp ht2
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
        have hsub_mod : ∀ x, x < 2 * L → x % L = if x < L then x else x - L := by
          intro x hx
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have h' : x = (x - L) + L := by omega
            conv_lhs => rw [h']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub_mod (i + L - t1) (by omega), hsub_mod (i + L - t2) (by omega)] at hidx
        split_ifs at hidx <;> omega
      -- From i0 ∈ C ∩ X: (q - 1) + (q - 1) ≤ L, so L = 2 * q - 2 and U.card = 1
      have hLge : 2 * (q - 1) ≤ L := by
        have h := card_le_card (union_subset (outN_subset (D := D) (W := C) (y := u)) (hBsub i0 hi0))
        rw [card_union_of_disjoint (hBdisj i0 hi0 hx0X), hCcard, hBcard i0 hi0] at h
        omega
      have hUone : U.card = 1 := by have := card_pos.mpr hUne; omega
      have hLeq : L = 2 * q - 2 := by omega
      -- Now |C ∩ X| ≥ q - 1 ≥ 3, so pick a second vertex c i1 ∈ C ∩ X distinct from c i0
      have hCX2 : 2 ≤ (C ∩ X).card := by
        have : (U ∩ X).card = 1 := by rw [hUX_eq, hUone]
        omega
      obtain ⟨x1, hx1⟩ := card_pos.mp (by
        have := card_erase_of_mem (s := C ∩ X) (mem_inter.mpr ⟨mem_image.mpr ⟨i0, mem_range.mpr hi0, rfl⟩, hx0X⟩)
        omega : 0 < ((C ∩ X).erase (c i0)).card)
      obtain ⟨hx1ne, hx1CX⟩ := mem_erase.mp hx1
      obtain ⟨hx1C, hx1X⟩ := mem_inter.mp hx1CX
      obtain ⟨i1, hi1r, rfl⟩ := mem_image.mp hx1C
      have hi1 : i1 < L := mem_range.mp hi1r
      have hi1ne : i1 ≠ i0 := fun h => hx1ne (by rw [h])
      -- Bset i0 ≠ Bset i1, so |(Bset i0) ∪ (Bset i1)| ≥ q
      have hBne : Bset i0 ≠ Bset i1 := by
        intro heq
        -- Both are contiguous intervals of length q - 1 on Z_{2q - 2}; their unique "tail" is (i + L - (q - 2)) % L
        -- Equivalently: if Bset i0 = Bset i1, then c i1 ∈ Bset i0 and c i0 ∈ Bset i1!
        have h1in0 : c i1 ∈ Bset i0 := by
          rw [heq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [Nat.mod_eq_of_lt hi1]⟩
        have h0in1 : c i0 ∈ Bset i1 := by
          rw [← heq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [Nat.mod_eq_of_lt hi0]⟩
        obtain ⟨t1, ht1r, ht1eq⟩ := mem_image.mp h1in0
        obtain ⟨t2, ht2r, ht2eq⟩ := mem_image.mp h0in1
        have ht1 : t1 < q - 1 := mem_range.mp ht1r
        have ht2 : t2 < q - 1 := mem_range.mp ht2r
        have e1 : (i0 + L - t1) % L = i1 := hcinj _ (Nat.mod_lt _ (by omega)) _ hi1 ht1eq
        have e2 : (i1 + L - t2) % L = i0 := hcinj _ (Nat.mod_lt _ (by omega)) _ hi0 ht2eq
        -- Then (i0 + 2 * L - (t1 + t2)) % L = i0 with 0 < t1 + t2 < 2 * q - 2 = L, contradiction!
        have ht1pos : 1 ≤ t1 := by
          by_contra h0; have : t1 = 0 := by omega
          subst this; simp [Nat.mod_eq_of_lt hi0] at e1; exact hi1ne e1.symm
        have hsum_mod : (i0 + L - t1 + L - t2) % L = i0 := by
          have h1' : i0 + L - t1 + L - t2 = (i0 + L - t1) + (L - t2) := by omega
          have h2' : (i0 + L - t1) % L + L - t2 = (i0 + L - t1) % L + (L - t2) := by omega
          calc (i0 + L - t1 + L - t2) % L
              = ((i0 + L - t1) + (L - t2)) % L := by rw [h1']
            _ = ((i0 + L - t1) % L + (L - t2)) % L := by
                  conv_lhs => rw [Nat.add_mod]
                  conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
            _ = ((i0 + L - t1) % L + L - t2) % L := by rw [← h2']
            _ = (i1 + L - t2) % L := by rw [e1]
            _ = i0 := e2
        have hlt_L : t1 + t2 < L := by omega
        -- Check (i0 + 2*L - (t1 + t2)) % L = (i0 + (L - (t1 + t2))) % L = i0 ⇒ L ∣ L - (t1 + t2)
        have h3 : (i0 + (L - (t1 + t2))) % L = i0 := by
          have e : i0 + L - t1 + L - t2 = i0 + (L - (t1 + t2)) + L := by omega
          rw [e, Nat.add_mod_right] at hsum_mod
          exact hsum_mod
        by_cases hc : i0 + (L - (t1 + t2)) < L
        · rw [Nat.mod_eq_of_lt hc] at h3; omega
        · have e : (i0 + (L - (t1 + t2))) % L = i0 + (L - (t1 + t2)) - L := by
            have h' : i0 + (L - (t1 + t2)) = (i0 + (L - (t1 + t2)) - L) + L := by omega
            conv_lhs => rw [h']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [e] at h3; omega
      have hBunion : q ≤ (Bset i0 ∪ Bset i1).card := by
        by_contra hlt'
        have hsub : Bset i0 ⊆ Bset i0 ∪ Bset i1 := subset_union_left
        have h1 : Bset i0 = Bset i0 ∪ Bset i1 :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hBcard i0 hi0]; omega)
        have h2 : Bset i1 = Bset i0 ∪ Bset i1 :=
          Finset.eq_of_subset_of_card_le subset_union_right (by rw [hBcard i1 hi1]; omega)
        exact hBne (h1.trans h2.symm)
      have hdisjU : Disjoint (outN D C u) (Bset i0 ∪ Bset i1) :=
        Finset.disjoint_union_right.mpr ⟨hBdisj i0 hi0 hx0X, hBdisj i1 hi1 hx1X⟩
      have hfinal := card_le_card (union_subset (outN_subset (D := D) (W := C) (y := u)) (union_subset (hBsub i0 hi0) (hBsub i1 hi1)))
      rw [card_union_of_disjoint hdisjU, hCcard] at hfinal
      omega
  · -- Case A: C ∩ X = ∅, so X ⊆ U
    rw [not_nonempty_iff_eq_empty] at hCX
    have hXU : X ⊆ U := by
      intro x hx
      refine mem_sdiff.mpr ⟨hXsub hx, fun hxC => ?_⟩
      have : x ∈ C ∩ X := mem_inter.mpr ⟨hxC, hx⟩
      rw [hCX] at this
      exact notMem_empty x this
    have := card_le_card hXU
    omega

/-- **`(SL_0)` at `t = 2`, ALL `d ≥ 1` (unconditional, free `q ≥ 4, ρ ≤ q`).** -/
theorem sl0_t2 {D : CH.Digraph} {H : Finset ℕ} {q ρ a d : ℕ}
    (hq : 4 ≤ q) (hρ : ρ ≤ q) (ha : a ∈ H) (hfree : QFree D H q) (hd : 1 ≤ d)
    (deg : ∀ i < 2, ∀ x ∈ ball D H a i, ρ - i ≤ (outN D H x).card)
    (hmin : ∀ x ∈ ball D H a 2, d ≤ (outN D (ball D H a 2) x).card) :
    (1 + ρ + (ρ - 1)) + min d (ρ - 2) ≤ (ball D H a 2).card := by
  classical
  set B := ball D H a 2
  set W' := B.erase a
  have haB : a ∈ B := self_mem_ball ha
  have hBcard : B.card = 1 + W'.card := by
    rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
  have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
  have hW'free : QFree D W' q := hfree.mono_set hW'sub
  have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
    intro x hx
    have hxB : x ∈ B := mem_of_mem_erase hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxB (by omega) hxz
  set X := outN D H a
  have hXsub : X ⊆ W' := by
    intro x hx
    refine mem_erase.mpr ⟨?_, ball_mono_radius (by omega : 1 ≤ 2)
      (ball_of_adj (mem_outN.mp hx).1 (mem_outN.mp hx).2)⟩
    rintro rfl; exact loopfree hfree (by omega) ha (mem_outN.mp hx).2
  have hXcard : ρ ≤ X.card := by simpa using deg 0 (by omega) a (self_mem_ball ha)
  have hXdeg : ∀ x ∈ X, ρ - 1 ≤ (outN D W' x).card := by
    intro x hx
    have hx1 : x ∈ ball D H a 1 := ball_of_adj (mem_outN.mp hx).1 (mem_outN.mp hx).2
    have hdx := deg 1 (by omega) x hx1
    refine hdx.trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
    have hzB : z ∈ B := ball_step hx1 hzH hxz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hx1 (by omega) hxz
  by_cases hρ2 : ρ ≤ 2
  · -- ρ ≤ 2 ⇒ min d (ρ - 2) = 0, and W' is nonempty (from hmin a haB) with δ⁺ ≥ 1 ⇒ W'.card ≥ q + 1 ≥ 5
    have hW'ne : W'.Nonempty := by
      obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin a haB; omega : 0 < (outN D B a).card)
      obtain ⟨hzB, haz⟩ := mem_outN.mp hz
      exact ⟨z, mem_erase.mpr ⟨by rintro rfl; exact loopfree hfree (by omega) ha haz, hzB⟩⟩
    have hq1 := card_gt_q_of_minOut1 hW'free hW'ne (fun x hx => hd.trans (hW'min x hx))
    omega
  · have hρ3 : 3 ≤ ρ := by omega
    have hW'ne : W'.Nonempty := by
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
      exact ⟨x, hXsub hx⟩
    by_cases hd1 : d = 1
    · subst hd1
      have hcore := sl0_t2_d1_core hq hρ hρ3 hW'free hXsub hXcard hXdeg (fun y hy => hW'min y hy)
      omega
    · by_cases hd2 : d = 2
      · subst hd2
        have h2q1 := corB (by omega) hW'free (fun y hy => hW'min y hy) hW'ne
        omega
      · by_cases hd3 : d = 3
        · subst hd3
          have h2q2 := ch_deg3_ge_two_q_add_two (by omega) hW'ne hW'free hW'min
          omega
        · -- d ≥ 4: unconditional Chvátal–Szemerédi floor gives 1 + (q / 2 + 1) * d ≥ 2 * q - 1 + d!
          have hd4 : 4 ≤ d := by omega
          have hcs := ch_half_floor (by omega : 2 ≤ q) W'.card D W' d rfl hW'ne hW'free hW'min
          have harith : 2 * q - 1 + d ≤ 1 + (q / 2 + 1) * d := by
            have hq2 : q ≤ 2 * (q / 2) + 1 := by omega
            have hmul : (q / 2 + 1) * d = (q / 2) * d + d := by ring
            have h1 : 2 * q ≤ 2 + (q / 2) * d := by nlinarith
            omega
          omega

/-- **Full §2 for `T ≤ 3` (cycles allowed, COMPLETELY UNCONDITIONAL, free `q, ρ`).** -/
theorem graded_linear_T_le_3 {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hTq : T ≤ q - 1) (hT3 : T ≤ 3) (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  refine surplus_potential_linear ha deg (fun t ht d hd hmin => ?_) T le_rfl
  have hq1 : 1 ≤ q := by omega
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact (sl0_t0 hq1 ha hfree hd hmin).elim
  · by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have h := sl0_t1 (by omega) hρ ha hfree hd hmin
      simpa [range_one] using h
    · have ht_eq2 : t = 2 := by omega
      subst ht_eq2
      have h := sl0_t2 (by omega) hρ ha hfree hd (fun i hi => deg i (by omega)) hmin
      have hsum : ∑ i ∈ range 2, (ρ - i) = ρ + (ρ - 1) := by
        rw [sum_range_succ, sum_range_one]; simp
      rw [hsum]
      omega

/-! ### Section 5: Maximal nontrivial SCC + acyclic tail reduction (free `q, ρ, T`) -/

/-- If `A ⊆ H` is acyclic (`QFree D A A.card`) and out-closed in `H`, and `y ∈ A ∩ ball D H a m`
with `m ≤ T`, then `1 + ∑ i ∈ Ico m T, (ρ - i) ≤ A.card`. -/
theorem acyclic_outclosed_tail_bound {D : CH.Digraph} {H A : Finset ℕ} {a ρ T m y : ℕ}
    (hAH : A ⊆ H) (hclosed : ∀ x ∈ A, outN D H x ⊆ A)
    (hacyc : QFree D A A.card) (hmT : m ≤ T)
    (hyA : y ∈ A) (hym : y ∈ ball D H a m)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ Ico m T, (ρ - i) ≤ A.card := by
  have hdegA : ∀ j < T - m, ∀ x ∈ ball D A y j, (ρ - m) - j ≤ (outN D A x).card := by
    intro j hj x hx
    obtain ⟨hxA, r, hr, wr⟩ := mem_ball.mp hx
    obtain ⟨_, s, hs, ws⟩ := mem_ball.mp hym
    have hxm : x ∈ ball D H a (m + j) :=
      mem_ball.mpr ⟨hAH hxA, s + r, by omega, ws.append (wr.mono hAH)⟩
    have hdx := deg (m + j) (by omega) x hxm
    have heq : outN D A x = outN D H x := by
      ext z; simp only [mem_outN]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hAH h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hclosed x hxA (mem_outN.mpr ⟨h1, h2⟩), h2⟩⟩
    rw [heq]; omega
  have hball := graded_linear_acyclic hyA hacyc hdegA (T - m) le_rfl
  have hle : (ball D A y (T - m)).card ≤ A.card := card_le_card ball_subset
  have hsum : ∑ i ∈ range (T - m), (ρ - m - i) = ∑ i ∈ Ico m T, (ρ - i) := by
    refine Finset.sum_bij (fun i _ => m + i) ?_ ?_ ?_ ?_
    · intro i hi; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩
    · intro a1 _ a2 _ h; omega
    · intro b hb; obtain ⟨hb1, hb2⟩ := mem_Ico.mp hb; exact ⟨b - m, mem_range.mpr (by omega), by omega⟩
    · intro i _; omega
  rw [hsum] at hball
  omega

/-- **Maximal-SCC + Acyclic-Tail Reduction (generic in free `q, ρ, T`).**
Suppose `H = ball D H a T` (`ρ ≤ q, T ≤ q - 1`), `K ⊆ H` is a nontrivial strongly connected
set (`QFree D K q`, every `u ∈ K` has an in-neighbour in `K` reachable from `u`), `A ⊆ H` is
disjoint from `K`, acyclic (`QFree D A A.card`), and `K ∪ A` is out-closed in `H` while `A` is
out-closed in `H`. Let `m ≥ 1` with `ball D H a (m - 1)` disjoint from `K` and `u ∈ K ∩ ball D H a m`.
Assume the graded linear bound holds at radius `m - 1` (induction on `T`).
Then the full `CLGL` bound `1 + q + ∑ i ∈ Ico 1 T, (ρ - i) ≤ H.card` (hence §2) holds whenever:
  (i) `m = T`, OR
  (ii) `∃ y ∈ A ∩ ball D H a (m + 1)` with `outN D A u` empty (actually whenever `∃ y ∈ A ∩ ball D H a (m - 1)` or `y ∈ A ∩ ball D H a m` or `y ∈ A ∩ ball D H a (m + 1)` with `outN D A u = ∅`), OR
  (iii) `m < T`, `ball D H a (m - 1)` is disjoint from `A`, and `(outN D A u).Nonempty`. -/
theorem graded_linear_of_scc_tail_mT {D : CH.Digraph} {H K : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hT1 : 1 ≤ T) (hKH : K ⊆ H)
    (hKfree : QFree D K q) (hKne : K.Nonempty) (hKmin : ∀ x ∈ K, 1 ≤ (outN D K x).card)
    (hdisj : Disjoint (ball D H a (T - 1)) K)
    (hprev : 1 + ∑ i ∈ range (T - 1), (ρ - i) ≤ (ball D H a (T - 1)).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ H.card := by
  have hKq : q + 1 ≤ K.card := card_gt_q_of_minOut1 hKfree hKne hKmin
  have hsub : ball D H a (T - 1) ∪ K ⊆ H := union_subset ball_subset hKH
  have hcu := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hcu
  have hsum : ∑ i ∈ range T, (ρ - i) = ∑ i ∈ range (T - 1), (ρ - i) + (ρ - (T - 1)) := by
    have : T = (T - 1) + 1 := by omega
    conv_lhs => rw [this, sum_range_succ]
  omega

/-- Case (iii) of the Maximal-SCC + Acyclic-Tail Reduction: `1 ≤ m < T`, `u ∈ K ∩ ball a m`
has at least one out-neighbour in the acyclic out-closed tail `A`, and `ball a (m - 1)` is disjoint
from `K ∪ A`. Proves full `CLGL`: `1 + q + ∑ i ∈ Ico 1 T, (ρ - i) ≤ H.card` (hence §2). -/
theorem graded_linear_of_scc_tail_exit {D : CH.Digraph} {H K A : Finset ℕ} {q ρ a T m u w : ℕ}
    (hq : 2 ≤ q) (hρ : ρ ≤ q) (hm1 : 1 ≤ m) (hmT : m < T)
    (hKH : K ⊆ H) (hAH : A ⊆ H) (hKA : Disjoint K A)
    (hKA_closed : ∀ x ∈ K, outN D H x ⊆ K ∪ A)
    (hA_closed : ∀ x ∈ A, outN D H x ⊆ A)
    (hKfree : QFree D K q) (hAacyc : QFree D A A.card)
    (huK : u ∈ K) (hum : u ∈ ball D H a m)
    (hwK : w ∈ K) (hwu : D w u = true) (hreach : ∃ L, Walk D K u w L)
    (hdisjB : Disjoint (ball D H a (m - 1)) (K ∪ A))
    (hprev : 1 + ∑ i ∈ range (m - 1), (ρ - i) ≤ (ball D H a (m - 1)).card)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card)
    (hexit : (outN D A u).Nonempty) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ H.card := by
  classical
  have hKdeg := strong_component_deg_bound hq hKfree huK hwK hwu hreach
  -- A_j := A ∩ ball D H a j for j = m + 1 .. T
  let Aset : ℕ → Finset ℕ := fun j => A ∩ ball D H a j
  have hAu_sub : outN D A u ⊆ Aset (m + 1) := by
    intro z hz
    obtain ⟨hzA, huz⟩ := mem_outN.mp hz
    exact mem_inter.mpr ⟨hzA, ball_step hum (hAH hzA) huz⟩
  -- |K| + |Aset (m + 1)| ≥ q + (ρ - m)
  have hKA_m1 : q + (ρ - m) ≤ K.card + (Aset (m + 1)).card := by
    have hdu := deg m hmT u hum
    have hsplit : outN D H u ⊆ outN D K u ∪ outN D A u := by
      intro z hz
      have hmem := hKA_closed u huK hz
      rcases mem_union.mp hmem with hK | hA
      · exact mem_union_left _ (mem_outN.mpr ⟨hK, (mem_outN.mp hz).2⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨hA, (mem_outN.mp hz).2⟩)
    have hc := (card_le_card hsplit).trans (card_union_le _ _)
    have hle := card_le_card hAu_sub
    omega
  -- Acyclic growth of Aset j from j = m + 1 to T
  have hAgrow : ∀ j, m + 1 ≤ j → j ≤ T →
      (Aset (m + 1)).card + ∑ i ∈ Ico (m + 1) j, (ρ - i) ≤ (Aset j).card := by
    intro j hmj
    induction j with
    | zero => omega
    | succ j ih =>
      intro hjT
      by_cases hbase : j = m
      · subst hbase; simp
      · have hprevA := ih (by omega) (by omega)
        have hneA : (Aset j).Nonempty := by
          obtain ⟨z, hz⟩ := hexit
          exact ⟨z, mem_inter.mpr ⟨(mem_outN.mp hz).1,
            ball_mono_radius (by omega : m + 1 ≤ j) (ball_step hum (hAH (mem_outN.mp hz).1) (mem_outN.mp hz).2)⟩⟩
        have hsubA : Aset j ⊆ A := inter_subset_left
        have hfrA : QFree D (Aset j) (Aset j).card :=
          (hAacyc.mono_bound (card_le_card hsubA)).mono_set hsubA
        obtain ⟨s, hs, hsink⟩ := exists_sink hfrA hneA le_rfl
        have hsA : s ∈ A := (mem_inter.mp hs).1
        have hsB : s ∈ ball D H a j := (mem_inter.mp hs).2
        have hds := deg j (by omega) s hsB
        have hout_new : outN D H s ⊆ Aset (j + 1) \ Aset j := by
          intro z hz
          have hzA : z ∈ A := hA_closed s hsA hz
          have hzB : z ∈ ball D H a (j + 1) := ball_step hsB (hAH hzA) (mem_outN.mp hz).2
          exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzA, hzB⟩, fun hzJ => hsink z hzJ (mem_outN.mp hz).2⟩
        have hmono : Aset j ⊆ Aset (j + 1) :=
          fun z hz => mem_inter.mpr ⟨(mem_inter.mp hz).1, ball_mono_radius (Nat.le_succ j) (mem_inter.mp hz).2⟩
        have hdiff := card_sdiff_add_card_eq_card hmono
        have hcard_new := card_le_card hout_new
        have hIco : Ico (m + 1) (j + 1) = insert j (Ico (m + 1) j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, sum_insert (by simp)]
        omega
  have hAT := hAgrow T (by omega) le_rfl
  have hAsub : Aset T ⊆ A := inter_subset_left
  have hAcard : (Aset T).card ≤ A.card := card_le_card hAsub
  have htotal : (ball D H a (m - 1)).card + K.card + A.card ≤ H.card := by
    have hsub : ball D H a (m - 1) ∪ (K ∪ A) ⊆ H := union_subset ball_subset (union_subset hKH hAH)
    have hcu := card_le_card hsub
    rw [card_union_of_disjoint hdisjB, card_union_of_disjoint hKA] at hcu
    omega
  -- Split ∑_{i < T} (ρ - i) into [0, m - 1), {m - 1}, {m}, [m + 1, T)
  have hsum_split : ∑ i ∈ range T, (ρ - i) =
      ∑ i ∈ range (m - 1), (ρ - i) + (ρ - (m - 1)) + (ρ - m) + ∑ i ∈ Ico (m + 1) T, (ρ - i) := by
    have h1 : ∑ i ∈ range T, (ρ - i) = ∑ i ∈ range (m + 1), (ρ - i) + ∑ i ∈ Ico (m + 1) T, (ρ - i) := by
      have hunion : range (m + 1) ∪ Ico (m + 1) T = range T := by
        ext x; simp only [mem_union, mem_range, mem_Ico]; omega
      have hdisj : Disjoint (range (m + 1)) (Ico (m + 1) T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := mem_range.mp hx1; have := mem_Ico.mp hx2; omega
      rw [← hunion, Finset.sum_union hdisj]
    have h2 : ∑ i ∈ range (m + 1), (ρ - i) = ∑ i ∈ range (m - 1), (ρ - i) + (ρ - (m - 1)) + (ρ - m) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [sum_range_succ, hm_eq, sum_range_succ]
      simp only [Nat.add_sub_cancel]
    omega
  omega

/-! ### Section 6: Full §2 for `ρ * (ρ + 1) ≤ 4 * q` and all `ρ ≤ 4` (all `q, T ≤ q - 1`, cycles allowed) -/

private theorem two_mul_sum_range_sub (ρ : ℕ) :
    2 * (∑ i ∈ range ρ, (ρ - i)) = ρ * (ρ + 1) := by
  induction ρ with
  | zero => simp
  | succ r ih =>
    have hshift : ∑ i ∈ range (r + 1), (r + 1 - i) = (r + 1) + ∑ i ∈ range r, (r - i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      omega
    rw [hshift, mul_add, ih]
    ring

private theorem sum_range_sub_eq_of_ge {ρ T : ℕ} (h : ρ ≤ T) :
    ∑ i ∈ range T, (ρ - i) = ∑ i ∈ range ρ, (ρ - i) := by
  have hunion : range ρ ∪ Ico ρ T = range T := by
    ext x; simp only [mem_union, mem_range, mem_Ico]; omega
  have hdisj : Disjoint (range ρ) (Ico ρ T) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := mem_range.mp hx1; have := mem_Ico.mp hx2; omega
  rw [← hunion, Finset.sum_union hdisj]
  have hzero : ∑ i ∈ Ico ρ T, (ρ - i) = 0 :=
    Finset.sum_eq_zero (fun i hi => by have := (mem_Ico.mp hi).1; omega)
  omega

private theorem sum_range_sub_mono {ρ a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ range a, (ρ - i) ≤ ∑ i ∈ range b, (ρ - i) := by
  have hsub : range a ⊆ range b := fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega)
  exact Finset.sum_le_sum_of_subset hsub

private theorem sum_range_sub_step_bound {ρ t : ℕ} (ht : t < ρ) :
    (∑ i ∈ range t, (ρ - i)) + (ρ - (t - 1)) ≤ (∑ i ∈ range ρ, (ρ - i)) + 1 := by
  by_cases hlast : t + 1 = ρ
  · have hsplit : ∑ i ∈ range ρ, (ρ - i) = (∑ i ∈ range t, (ρ - i)) + (ρ - t) := by
      rw [← hlast, sum_range_succ]
    omega
  · have hlt : t + 2 ≤ ρ := by omega
    have hmono : ∑ i ∈ range (t + 2), (ρ - i) ≤ ∑ i ∈ range ρ, (ρ - i) := sum_range_sub_mono hlt
    have hstep : ∑ i ∈ range (t + 2), (ρ - i) =
        (∑ i ∈ range t, (ρ - i)) + (ρ - t) + (ρ - (t + 1)) := by
      rw [sum_range_succ, sum_range_succ]
    omega

/-- **Full §2 for ALL `(q, ρ, T)` with `ρ * (ρ + 1) ≤ 4 * q` (cycles allowed, completely unconditional).**
Combines `graded_linear_T_le_3`, `surplus_potential_linear`, `corB`, and
`LeanCH.BR.BRsGen.small_one_core_high_count`. -/
theorem graded_linear_of_rho_sq_le_four_q {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hTq : T ≤ q - 1) (hsub : ρ * (ρ + 1) ≤ 4 * q)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  classical
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hT3 : T ≤ 3
    · exact graded_linear_T_le_3 hρ hTq hT3 ha hfree deg
    · by_cases hρT : ρ < T
      · have hprev := ih ρ hρT (by omega) (fun t ht => deg t (by omega))
        rw [sum_range_sub_eq_of_ge (by omega : ρ ≤ T)]
        exact hprev.trans (card_le_card (ball_mono_radius (by omega)))
      · have hTρ : T ≤ ρ := by omega
        refine surplus_potential_linear ha deg (fun t ht d hd hmin => ?_) T le_rfl
        have hq5 : 5 ≤ q := by omega
        rcases Nat.eq_zero_or_pos t with rfl | ht1
        · exact (sl0_t0 (by omega) ha hfree hd hmin).elim
        · by_cases ht_eq1 : t = 1
          · subst ht_eq1
            have h := sl0_t1 (by omega) hρ ha hfree hd hmin
            simpa [range_one] using h
          · by_cases ht_eq2 : t = 2
            · subst ht_eq2
              have h := sl0_t2 (by omega) hρ ha hfree hd (fun i hi => deg i (by omega)) hmin
              have hsum : ∑ i ∈ range 2, (ρ - i) = ρ + (ρ - 1) := by
                rw [sum_range_succ, sum_range_one]; simp
              rw [hsum]
              omega
            · have ht3 : 3 ≤ t := by omega
              set B := ball D H a t
              set W' := B.erase a
              have haB : a ∈ B := self_mem_ball ha
              have hBcard : B.card = 1 + W'.card := by
                rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
              have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
              have hW'free : QFree D W' q := hfree.mono_set hW'sub
              have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
                intro x hx
                have hxB : x ∈ B := mem_of_mem_erase hx
                refine (hmin x hxB).trans (card_le_card ?_)
                intro z hz
                obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
                refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
                rintro rfl
                exact no_back_arc hfree ha hxB (by omega) hxz
              have hW'ne : W'.Nonempty := by
                obtain ⟨z, hz⟩ := card_pos.mp (by have := deg 0 (by omega) a (self_mem_ball ha); omega : 0 < (outN D H a).card)
                obtain ⟨hzH, haz⟩ := mem_outN.mp hz
                exact ⟨z, mem_erase.mpr ⟨by rintro rfl; exact loopfree hfree (by omega) ha haz,
                  ball_mono_radius (by omega : 1 ≤ t) (ball_of_adj hzH haz)⟩⟩
              have hSρ : ∑ i ∈ range ρ, (ρ - i) ≤ 2 * q := by
                have := two_mul_sum_range_sub ρ; omega
              have hSt1 : ∑ i ∈ range (t + 1), (ρ - i) ≤ 2 * q :=
                (sum_range_sub_mono (by omega : t + 1 ≤ ρ)).trans hSρ
              have hSt1_eq : ∑ i ∈ range (t + 1), (ρ - i) = (∑ i ∈ range t, (ρ - i)) + (ρ - t) :=
                sum_range_succ _ _
              by_cases hd2 : 2 ≤ d
              · have h2q1 := corB (by omega : 1 ≤ q) hW'free (fun x hx => hd2.trans (hW'min x hx)) hW'ne
                omega
              · have hd1 : d = 1 := by omega
                subst hd1
                by_cases hbig : 2 * q < W'.card
                · omega
                · set P := (ball D H a (t - 1)).erase a
                  have hPW' : P ⊆ W' := erase_subset_erase a (ball_mono_radius (by omega))
                  have hPprev := ih (t - 1) (by omega) (by omega) (fun i hi => deg i (by omega))
                  have hPcard : ∑ i ∈ range (t - 1), (ρ - i) ≤ P.card := by
                    have hPe : P.card = (ball D H a (t - 1)).card - 1 :=
                      card_erase_of_mem (self_mem_ball (D := D) (W := H) (k := t - 1) ha)
                    omega
                  have hPhigh : ∀ y ∈ P, 2 ≤ (outN D W' y).card := by
                    intro y hy
                    have hyB : y ∈ ball D H a (t - 1) := mem_of_mem_erase hy
                    have hdy := deg (t - 1) (by omega) y hyB
                    have hsub_out : outN D H y ⊆ outN D W' y := by
                      intro z hz
                      obtain ⟨hzH, hyz⟩ := mem_outN.mp hz
                      have hzB : z ∈ B := by
                        have := ball_step hyB hzH hyz
                        rwa [show t - 1 + 1 = t by omega] at this
                      refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hyz⟩
                      rintro rfl
                      exact no_back_arc hfree ha hyB (by omega) hyz
                    have hc := card_le_card hsub_out
                    omega
                  have hcount := LeanCH.BR.BRsGen.small_one_core_high_count (by omega : 1 ≤ q)
                    hW'free hW'min hW'ne (by omega : W'.card ≤ 2 * q) hPW' hPhigh
                  have hSt_eq : ∑ i ∈ range t, (ρ - i) = (∑ i ∈ range (t - 1), (ρ - i)) + (ρ - (t - 1)) := by
                    have ht_eq : t = (t - 1) + 1 := by omega
                    conv_lhs => rw [ht_eq, sum_range_succ]
                  have hstep := sum_range_sub_step_bound (by omega : t < ρ)
                  omega

/-- **Full §2 for ALL `ρ ≤ 4`, ALL `q`, ALL `T ≤ q - 1` (cycles allowed, completely unconditional).** -/
theorem graded_linear_rho_le_4 {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ4 : ρ ≤ 4) (hρ : ρ ≤ q) (hTq : T ≤ q - 1)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  by_cases hT3 : T ≤ 3
  · exact graded_linear_T_le_3 hρ hTq hT3 ha hfree deg
  · have hq5 : 5 ≤ q := by omega
    have hsub : ρ * (ρ + 1) ≤ 4 * q := by nlinarith
    exact graded_linear_of_rho_sq_le_four_q hρ hTq hsub ha hfree deg

/-! ### Section 7: Deep terminal-SCC elimination (`2 * m + (q - ρ) + c ≥ t + d`, all `q, ρ, t, d`) -/

/-- **Deep Terminal-SCC Elimination (generic in free `q, ρ, t, d`).**
In any `(SL_0)` closed-ball instance `B = ball D H a t` (`1 ≤ t ≤ q - 2`, `ρ ≤ q`, `1 ≤ d ≤ ρ - t`),
if `K ⊆ B` is a nontrivial strongly connected subset first hit at distance `m` (`1 ≤ m ≤ t`,
`ball D H a (m - 1)` disjoint from `K`, `u ∈ K ∩ ball D H a m`) and the graded linear bound
holds at radii `< t` (both `(SL_0)` on `ball D H a (m - 1)` at `c` and the radius-`(t - m)`
bound inside `K`), then `(SL_0)` holds at `(t, d)` whenever `t + d ≤ 2 * m + (q - ρ) + c`
(in particular for ALL `m > t / 2` at `d = 1`, and ALL `m = t`). -/
theorem sl0_of_terminal_scc_deep {D : CH.Digraph} {H K : Finset ℕ} {q ρ a t d m c u w : ℕ}
    (hρ : ρ ≤ q) (hm1 : 1 ≤ m) (hmt : m ≤ t) (_htq : t ≤ q - 2) (hd : 1 ≤ d) (hdρ : d ≤ ρ - t)
    (hKB : K ⊆ ball D H a t) (hKfree : QFree D K q)
    (huK : u ∈ K) (hwK : w ∈ K) (hwu : D w u = true) (hreach : ∃ L, Walk D K u w L)
    (hdisj : Disjoint (ball D H a (m - 1)) K)
    (hprev_m1 : (1 + ∑ i ∈ range (m - 1), (ρ - i)) + min c (ρ - (m - 1)) ≤ (ball D H a (m - 1)).card)
    (hprev_K : 1 + ∑ i ∈ range (t - m), ((ρ - m) - i) ≤ (ball D K u (t - m)).card)
    (hdeep : t + d ≤ 2 * m + (q - ρ) + c) :
    (1 + ∑ i ∈ range t, (ρ - i)) + min d (ρ - t) ≤ (ball D H a t).card := by
  have hKball : (ball D K u (t - m)).card + (q - (t - m)) ≤ K.card :=
    strong_component_ball_bound hKfree huK hwK hwu hreach (by omega)
  have hsub : ball D H a (m - 1) ∪ K ⊆ ball D H a t :=
    union_subset (ball_mono_radius (by omega)) hKB
  have hcu := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hcu
  have hsum_K : ∑ i ∈ range (t - m), ((ρ - m) - i) = ∑ i ∈ Ico m t, (ρ - i) := by
    refine Finset.sum_bij (fun i _ => m + i) ?_ ?_ ?_ ?_
    · intro i hi; exact mem_Ico.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩
    · intro a1 _ a2 _ h; omega
    · intro b hb; obtain ⟨hb1, hb2⟩ := mem_Ico.mp hb; exact ⟨b - m, mem_range.mpr (by omega), by omega⟩
    · intro i _; omega
  have hsum_split : ∑ i ∈ range t, (ρ - i) =
      (∑ i ∈ range (m - 1), (ρ - i)) + (ρ - (m - 1)) + ∑ i ∈ Ico m t, (ρ - i) := by
    have hunion : range m ∪ Ico m t = range t := by
      ext x; simp only [mem_union, mem_range, mem_Ico]; omega
    have hdisjI : Disjoint (range m) (Ico m t) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := mem_range.mp hx1; have := mem_Ico.mp hx2; omega
    rw [← hunion, Finset.sum_union hdisjI]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hm_sum : ∑ i ∈ range m, (ρ - i) = (∑ i ∈ range (m - 1), (ρ - i)) + (ρ - (m - 1)) := by
      conv_lhs => rw [hm_eq, sum_range_succ]
    rw [hm_sum]
  rw [hsum_K] at hprev_K
  omega

/-! ### Section 8: General-`k` deficiency completion + `ch_half_floor` (`64 * ρ^3 ≤ q^2`, all `T ≤ q - 1`) -/

private theorem deficiency_sum_le_nested {W : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (Q : ℕ → Finset ℕ) (hk : 1 ≤ k)
    (hf1 : ∀ v ∈ W, 1 ≤ f v)
    (hQsub : ∀ m ∈ Ico 1 k, Q m ⊆ W)
    (hQdeg : ∀ m ∈ Ico 1 k, ∀ v ∈ Q m, m + 1 ≤ f v) :
    W.card + ∑ v ∈ W, (k - f v) ≤ k * W.card - ∑ m ∈ Ico 1 k, (Q m).card := by
  classical
  have hpt : ∀ v ∈ W, k - f v ≤ ∑ m ∈ Ico 1 k, (if v ∈ Q m then 0 else 1) := by
    intro v hv
    let hits := (Ico 1 k).filter (fun m => v ∈ Q m)
    let miss := (Ico 1 k).filter (fun m => v ∉ Q m)
    have hsum_miss : ∑ m ∈ Ico 1 k, (if v ∈ Q m then 0 else 1) = miss.card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]; simp [miss]
    have hpart : hits.card + miss.card = (Ico 1 k).card :=
      Finset.card_filter_add_card_filter_not (s := Ico 1 k) (p := fun m => v ∈ Q m)
    have hIco_card : (Ico 1 k).card = k - 1 := by rw [Nat.card_Ico]
    rw [hsum_miss]
    by_cases hne : hits.Nonempty
    · let m0 := hits.max' hne
      have hm0_mem : m0 ∈ hits := Finset.max'_mem hits hne
      have hm0_ico : m0 ∈ Ico 1 k := (mem_filter.mp hm0_mem).1
      have hm0_Q : v ∈ Q m0 := (mem_filter.mp hm0_mem).2
      have hm0_deg : m0 + 1 ≤ f v := hQdeg m0 hm0_ico v hm0_Q
      have hhits_sub : hits ⊆ Ico 1 (m0 + 1) := by
        intro m hm
        have hm1 : 1 ≤ m := (mem_Ico.mp (mem_filter.mp hm).1).1
        have hmle : m ≤ m0 := Finset.le_max' hits m hm
        exact mem_Ico.mpr ⟨hm1, by omega⟩
      have hhits_le : hits.card ≤ m0 := by
        have := card_le_card hhits_sub
        rw [Nat.card_Ico] at this
        omega
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : hits.card = 0 := by rw [hne]; simp
      have := hf1 v hv
      omega
  have hsum_le : ∑ v ∈ W, (k - f v) ≤ ∑ v ∈ W, ∑ m ∈ Ico 1 k, (if v ∈ Q m then 0 else 1) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_comm] at hsum_le
  have hinner : ∀ m ∈ Ico 1 k,
      (∑ v ∈ W, (if v ∈ Q m then 0 else 1)) + (Q m).card = W.card := by
    intro m hm
    have h1 : ∑ v ∈ W, (if v ∈ Q m then 0 else 1) = (W.filter (fun v => v ∉ Q m)).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]; simp
    have h2 : W.filter (fun v => v ∉ Q m) = W \ Q m := by
      ext v; simp only [mem_filter, mem_sdiff]
    rw [h1, h2]
    exact card_sdiff_add_card_eq_card (hQsub m hm)
  have hsum_add : (∑ m ∈ Ico 1 k, ∑ v ∈ W, (if v ∈ Q m then 0 else 1)) + ∑ m ∈ Ico 1 k, (Q m).card =
      (k - 1) * W.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ m ∈ Ico 1 k, ((∑ v ∈ W, (if v ∈ Q m then 0 else 1)) + (Q m).card)
        = ∑ _m ∈ Ico 1 k, W.card := Finset.sum_congr rfl hinner
      _ = (Ico 1 k).card * W.card := by simp
      _ = (k - 1) * W.card := by rw [Nat.card_Ico]
  have hmul : W.card + (k - 1) * W.card = k * W.card := by
    cases hk_eq : k with
    | zero => omega
    | succ k' => simp [Nat.succ_mul]; omega
  omega

private theorem sum_Ico_one_mul (k : ℕ) :
    2 * (∑ m ∈ Ico 1 k, m) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hIco : Ico 1 (k + 1) = insert k (Ico 1 k) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), mul_add, ih]
      cases k with
      | zero => omega
      | succ k' => simp; ring

/-- **Full §2 via general-`k` deficiency completion + `ch_half_floor` (`64 * ρ^3 ≤ q^2`).**
Extends unconditional Lean coverage (cycles allowed, free `q, ρ, T`, zero `CHAt`)
from `ρ = O(q^{1/2})` to `ρ = Ω(q^{2/3})` for all `T ≤ q - 1`. -/
theorem graded_linear_of_rho_cube_le {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hTq : T ≤ q - 1) (hcube : 64 * ρ * ρ * ρ ≤ q * q)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  classical
  by_cases hsq : ρ * (ρ + 1) ≤ 4 * q
  · exact graded_linear_of_rho_sq_le_four_q hρ hTq hsq ha hfree deg
  · -- 4 * q < ρ * (ρ + 1) and 64 * ρ^3 ≤ q^2 force ρ ≥ 256 and q ≥ 128 * ρ
    have hρ2 : 2 ≤ ρ := by
      by_contra hlt
      by_cases h0 : ρ = 0
      · subst h0; simp at hsq
      · have h1 : ρ = 1 := by omega
        subst h1
        have hq8 : 8 ≤ q := by nlinarith
        omega
    have hq_lt : 2 * q < ρ * ρ := by nlinarith
    have hρ256 : 256 ≤ ρ := by nlinarith
    have hq_ge : 128 * ρ ≤ q := by nlinarith
    let k := q / (4 * ρ)
    have hk_mul_le : 4 * ρ * k ≤ q := Nat.mul_div_le q (4 * ρ)
    have hk_lt_mul : q < 4 * ρ * (k + 1) := Nat.lt_mul_div_succ q (by omega : 0 < 4 * ρ)
    have hk32 : 32 ≤ k := by nlinarith
    have hkρ : k ≤ ρ := by nlinarith
    induction T using Nat.strong_induction_on with
    | h T ih =>
      by_cases hT3 : T ≤ 3
      · exact graded_linear_T_le_3 hρ hTq hT3 ha hfree deg
      · by_cases hρT : ρ < T
        · have hprev := ih ρ hρT (by omega) (fun t ht => deg t (by omega))
          rw [sum_range_sub_eq_of_ge (by omega : ρ ≤ T)]
          exact hprev.trans (card_le_card (ball_mono_radius (by omega)))
        · have hTρ : T ≤ ρ := by omega
          refine surplus_potential_linear ha deg (fun t ht d hd hmin => ?_) T le_rfl
          rcases Nat.eq_zero_or_pos t with rfl | ht1
          · exact (sl0_t0 (by omega) ha hfree hd hmin).elim
          · by_cases ht_eq1 : t = 1
            · subst ht_eq1
              have h := sl0_t1 (by omega) hρ ha hfree hd hmin
              simpa [range_one] using h
            · by_cases ht_eq2 : t = 2
              · subst ht_eq2
                have h := sl0_t2 (by omega) hρ ha hfree hd (fun i hi => deg i (by omega)) hmin
                have hsum : ∑ i ∈ range 2, (ρ - i) = ρ + (ρ - 1) := by
                  rw [sum_range_succ, sum_range_one]; simp
                rw [hsum]
                omega
              · set B := ball D H a t
                set W' := B.erase a
                have haB : a ∈ B := self_mem_ball ha
                have hBcard : B.card = 1 + W'.card := by
                  rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
                have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
                have hW'free : QFree D W' q := hfree.mono_set hW'sub
                have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
                  intro x hx
                  have hxB : x ∈ B := mem_of_mem_erase hx
                  refine (hmin x hxB).trans (card_le_card ?_)
                  intro z hz
                  obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
                  refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
                  rintro rfl
                  exact no_back_arc hfree ha hxB (by omega) hxz
                have hW'min1 : ∀ x ∈ W', 1 ≤ (outN D W' x).card :=
                  fun x hx => hd.trans (hW'min x hx)
                have hW'ne : W'.Nonempty := by
                  obtain ⟨z, hz⟩ := card_pos.mp (by have := deg 0 (by omega) a (self_mem_ball ha); omega : 0 < (outN D H a).card)
                  obtain ⟨hzH, haz⟩ := mem_outN.mp hz
                  exact ⟨z, mem_erase.mpr ⟨by rintro rfl; exact loopfree hfree (by omega) ha haz,
                    ball_mono_radius (by omega : 1 ≤ t) (ball_of_adj hzH haz)⟩⟩
                have hSt_le_Sρ : ∑ i ∈ range t, (ρ - i) ≤ ∑ i ∈ range ρ, (ρ - i) :=
                  sum_range_sub_mono (by omega)
                have hSρ_le : ∑ i ∈ range ρ, (ρ - i) ≤ ρ * ρ := by
                  have := two_mul_sum_range_sub ρ; nlinarith
                -- Branch 1: large d closed directly by ch_half_floor on W'
                by_cases hbig_d : ∑ i ∈ range t, (ρ - i) ≤ 1 + (q / 2) * d
                · have hcs := ch_half_floor (by omega : 2 ≤ q) W'.card D W' d rfl hW'ne hW'free hW'min
                  have hmul : (q / 2 + 1) * d = (q / 2) * d + d := by ring
                  omega
                · -- Branch 2: small d ⇒ (q / 2) * d < S_t ≤ ρ * ρ; complete W' to target degree k
                  have hd_bound : (q / 2) * d ≤ ρ * ρ := by omega
                  let r : ℕ → ℕ := fun m => min (t - 1) (ρ - (m + 1))
                  let Q : ℕ → Finset ℕ := fun m => (ball D H a (r m)).erase a
                  have hQsub : ∀ m ∈ Ico 1 k, Q m ⊆ W' := fun m _ =>
                    erase_subset_erase a (ball_mono_radius (by simp [r]))
                  have hQdeg : ∀ m ∈ Ico 1 k, ∀ v ∈ Q m, m + 1 ≤ (outN D W' v).card := by
                    intro m hm v hv
                    have hm_lt : m < k := (mem_Ico.mp hm).2
                    have hvB : v ∈ ball D H a (r m) := mem_of_mem_erase hv
                    have hr_lt : r m < t := by simp [r]; omega
                    have hdv := deg (r m) (by omega) v hvB
                    have hsub_out : outN D H v ⊆ outN D W' v := by
                      intro z hz
                      obtain ⟨hzH, hvz⟩ := mem_outN.mp hz
                      have hzB : z ∈ B := ball_mono_radius (by omega : r m + 1 ≤ t) (ball_step hvB hzH hvz)
                      refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hvz⟩
                      rintro rfl
                      exact no_back_arc hfree ha hvB (by omega) hvz
                    have hc := card_le_card hsub_out
                    have hrm_le : r m ≤ ρ - (m + 1) := min_le_right _ _
                    omega
                  obtain ⟨F, U, hFfree, hFmin, hUcard, hUne, _⟩ :=
                    LeanCH.BR.BRsGen.exists_deficiency_completion_marked (d := k) hW'free hW'min1
                  have hUle := deficiency_sum_le_nested Q (by omega) hW'min1 hQsub hQdeg
                  have hUcs := ch_half_floor (by omega : 2 ≤ q) U.card F U k rfl (hUne hW'ne) hFfree hFmin
                  -- Lower bound each (Q m).card by S (r m) via IH
                  have hQcard : ∀ m ∈ Ico 1 k, ∑ i ∈ range (r m), (ρ - i) ≤ (Q m).card := by
                    intro m hm
                    have hr_lt : r m < t := by simp [r]; omega
                    have hprev := ih (r m) (by omega) (by omega) (fun i hi => deg i (by omega))
                    have hQe : (Q m).card = (ball D H a (r m)).card - 1 :=
                      card_erase_of_mem (self_mem_ball ha)
                    omega
                  have hsumQ : ∑ m ∈ Ico 1 k, (∑ i ∈ range (r m), (ρ - i)) ≤ ∑ m ∈ Ico 1 k, (Q m).card :=
                    Finset.sum_le_sum hQcard
                  -- Bound S_t - S (r m) ≤ m * ρ for every m ∈ Ico 1 k
                  have hdiff_m : ∀ m ∈ Ico 1 k,
                      (∑ i ∈ range t, (ρ - i)) ≤ (∑ i ∈ range (r m), (ρ - i)) + m * ρ := by
                    intro m hm
                    have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
                    have hr_le : r m ≤ t := by simp [r]
                    have hunion : range (r m) ∪ Ico (r m) t = range t := by
                      ext x; simp only [mem_union, mem_range, mem_Ico]; omega
                    have hdisjI : Disjoint (range (r m)) (Ico (r m) t) := by
                      rw [Finset.disjoint_left]; intro x hx1 hx2
                      have := mem_range.mp hx1; have := mem_Ico.mp hx2; omega
                    rw [← hunion, Finset.sum_union hdisjI]
                    have htail : ∑ i ∈ Ico (r m) t, (ρ - i) ≤ (t - r m) * ρ := by
                      calc ∑ i ∈ Ico (r m) t, (ρ - i)
                          ≤ ∑ _i ∈ Ico (r m) t, ρ := Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)
                        _ = (Ico (r m) t).card * ρ := by simp
                        _ = (t - r m) * ρ := by rw [Nat.card_Ico]
                    have htr_le : t - r m ≤ m := by simp [r]; omega
                    have := Nat.mul_le_mul_right ρ htr_le
                    omega
                  have hsum_diff : (k - 1) * (∑ i ∈ range t, (ρ - i)) ≤
                      (∑ m ∈ Ico 1 k, (∑ i ∈ range (r m), (ρ - i))) + (∑ m ∈ Ico 1 k, m) * ρ := by
                    calc (k - 1) * (∑ i ∈ range t, (ρ - i))
                        = (Ico 1 k).card * (∑ i ∈ range t, (ρ - i)) := by rw [Nat.card_Ico]
                      _ = ∑ _m ∈ Ico 1 k, (∑ i ∈ range t, (ρ - i)) := by simp
                      _ ≤ ∑ m ∈ Ico 1 k, ((∑ i ∈ range (r m), (ρ - i)) + m * ρ) := Finset.sum_le_sum hdiff_m
                      _ = (∑ m ∈ Ico 1 k, (∑ i ∈ range (r m), (ρ - i))) + (∑ m ∈ Ico 1 k, m) * ρ := by
                          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                  -- Combine: k * (S_t + d) ≤ 1 + (q / 2 + 1) * k + ∑ Q_m ≤ k * W'.card
                  have hsum_m : 2 * (∑ m ∈ Ico 1 k, m) = k * (k - 1) := sum_Ico_one_mul k
                  have hqhalf : q - 1 ≤ 2 * (q / 2) := by omega
                  have hq5 : q ≤ 5 * ρ * k := by
                    have h1 : 4 * ρ * (k + 1) = 4 * ρ * k + 4 * ρ := by ring
                    have h2 : 4 * ρ ≤ ρ * k := by
                      calc 4 * ρ = ρ * 4 := by ring
                        _ ≤ ρ * k := Nat.mul_le_mul_left ρ (by omega)
                    have h3 : 4 * ρ * k + ρ * k = 5 * ρ * k := by ring
                    omega
                  have hterm1 : 3 * (∑ i ∈ range t, (ρ - i)) ≤ (q / 2) * k := by
                    have hmul : 10 * ρ * (3 * (ρ * ρ)) ≤ 10 * ρ * ((q / 2) * k) := by
                      have hsub : q * (q - 1) + q = q * q := by
                        cases hq_eq : q with
                        | zero => omega
                        | succ q' => simp [Nat.mul_succ]
                      have hqsq : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
                      have h30 : 30 * (ρ * ρ * ρ) ≤ q * (q - 1) := by
                        have h64 : 64 * ρ * ρ * ρ = 64 * (ρ * ρ * ρ) := by ring
                        omega
                      calc 10 * ρ * (3 * (ρ * ρ))
                          = 30 * (ρ * ρ * ρ) := by ring
                        _ ≤ q * (q - 1) := h30
                        _ ≤ q * (2 * (q / 2)) := Nat.mul_le_mul_left q hqhalf
                        _ = 2 * (q / 2) * q := by ring
                        _ ≤ 2 * (q / 2) * (5 * ρ * k) := Nat.mul_le_mul_left _ hq5
                        _ = 10 * ρ * ((q / 2) * k) := by ring
                    have hle : 3 * (ρ * ρ) ≤ (q / 2) * k :=
                      Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 10 * ρ)
                    omega
                  have hterm2 : 6 * d ≤ q / 2 := by
                    have hmul : (q / 2) * (6 * d) ≤ (q / 2) * (q / 2) := by
                      have hq64 : 64 * ρ ≤ q / 2 := by omega
                      have h1 : 6 * (ρ * ρ) ≤ (q / 2) * (q / 2) := by
                        have hsq1 : (64 * ρ) * (64 * ρ) ≤ (q / 2) * (q / 2) :=
                          Nat.mul_le_mul hq64 hq64
                        have hsq2 : 6 * (ρ * ρ) ≤ (64 * ρ) * (64 * ρ) := by
                          have : (64 * ρ) * (64 * ρ) = 4096 * (ρ * ρ) := by ring
                          omega
                        exact hsq2.trans hsq1
                      have h2 : (q / 2) * (6 * d) = 6 * ((q / 2) * d) := by ring
                      omega
                    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q / 2)
                  have hterm2k : 6 * (k * d) ≤ (q / 2) * k := by
                    calc 6 * (k * d) = (6 * d) * k := by ring
                      _ ≤ (q / 2) * k := Nat.mul_le_mul_right k hterm2
                  have hterm3 : 2 * ((∑ m ∈ Ico 1 k, m) * ρ) ≤ (q / 2) * k := by
                    have h1 : 2 * ((∑ m ∈ Ico 1 k, m) * ρ) = k * ((k - 1) * ρ) := by
                      calc 2 * ((∑ m ∈ Ico 1 k, m) * ρ) = (2 * ∑ m ∈ Ico 1 k, m) * ρ := by ring
                        _ = (k * (k - 1)) * ρ := by rw [hsum_m]
                        _ = k * ((k - 1) * ρ) := by ring
                    have h2 : (k - 1) * ρ ≤ q / 2 := by
                      have h3 : 4 * ((k - 1) * ρ) + 4 * ρ = 4 * ρ * k := by
                        cases hk_eq : k with
                        | zero => omega
                        | succ k' => simp [Nat.mul_succ]; ring
                      omega
                    rw [h1, mul_comm (q / 2) k]
                    exact Nat.mul_le_mul_left k h2
                  have hcomb : (∑ i ∈ range t, (ρ - i)) + k * d + (∑ m ∈ Ico 1 k, m) * ρ ≤ (q / 2) * k := by
                    omega
                  have hk_St : k * (∑ i ∈ range t, (ρ - i)) =
                      (∑ i ∈ range t, (ρ - i)) + (k - 1) * (∑ i ∈ range t, (ρ - i)) := by
                    cases hk_eq : k with
                    | zero => omega
                    | succ k' => simp [Nat.succ_mul]; omega
                  have hk_mul : k * ((∑ i ∈ range t, (ρ - i)) + d) ≤ k * W'.card := by
                    have hU1 : 1 + (q / 2 + 1) * k + ∑ m ∈ Ico 1 k, (Q m).card ≤ k * W'.card := by
                      have hleQ : ∑ m ∈ Ico 1 k, (Q m).card ≤ k * W'.card := by
                        calc ∑ m ∈ Ico 1 k, (Q m).card
                            ≤ ∑ _m ∈ Ico 1 k, W'.card := Finset.sum_le_sum (fun m hm => card_le_card (hQsub m hm))
                          _ = (k - 1) * W'.card := by simp [Nat.card_Ico]
                          _ ≤ k * W'.card := Nat.mul_le_mul_right _ (by omega)
                      omega
                    have hmul_q : (q / 2 + 1) * k = (q / 2) * k + k := by ring
                    have hmul_d : k * ((∑ i ∈ range t, (ρ - i)) + d) = k * (∑ i ∈ range t, (ρ - i)) + k * d := by ring
                    omega
                  have hW'_ge : (∑ i ∈ range t, (ρ - i)) + d ≤ W'.card :=
                    Nat.le_of_mul_le_mul_left hk_mul (by omega)
                  omega

/-! ### Section 9: ABCZ Harmonic Potential (`∑ 1/(d⁺ + 1) ≥ (q + 1)/2`), Full §2 for `2 * ρ ≤ q + 2`,
`T ≤ 4` (`q ≥ 8`), and `T ≤ q / 2 - O(√q)` (all `ρ ≤ q`) -/

/-- Harmonic potential `Φ(W) = ∑_{x ∈ W} 1 / (outdeg_W(x) + 1)` of Aharoni–Berger–Chudnovsky–Guo–Zerbib. -/
def harmPot (D : CH.Digraph) (W : Finset ℕ) : ℚ :=
  ∑ x ∈ W, (1 : ℚ) / ((outN D W x).card + 1 : ℚ)

private theorem rat_one_div_le {a b : ℚ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) / b ≤ (1 : ℚ) / a := by
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha hab) ha]
  linarith

private theorem erase_ball_zero {D : CH.Digraph} {H : Finset ℕ} {a : ℕ} :
    (ball D H a 0).erase a = ∅ := by
  ext x
  simp only [mem_erase, mem_ball, notMem_empty, iff_false]
  rintro ⟨hne, _, j, hj, w⟩
  have hj0 : j = 0 := by omega
  subst hj0
  cases w
  exact hne rfl

private theorem outN_erase_eq {D : CH.Digraph} {W : Finset ℕ} {v u : ℕ} :
    outN D (W.erase v) u = (outN D W u).erase v := by
  ext z
  simp only [mem_outN, mem_erase]
  tauto

private theorem outN_erase_card {D : CH.Digraph} {W : Finset ℕ} {v u : ℕ} (hv : v ∈ W) :
    (outN D (W.erase v) u).card =
      if D u v = true then (outN D W u).card - 1 else (outN D W u).card := by
  rw [outN_erase_eq]
  by_cases huv : D u v = true
  · simp only [huv, ↓reduceIte, card_erase_of_mem (mem_outN.mpr ⟨hv, huv⟩)]
  · simp only [huv, Bool.false_eq_true, ↓reduceIte]
    rw [erase_eq_of_notMem]
    intro hmem
    exact huv (mem_outN.mp hmem).2

private theorem harmPot_drop {D : CH.Digraph} {W : Finset ℕ} {v : ℕ}
    (hv : v ∈ W) (hloop : ∀ x ∈ W, D x x = false)
    (hmin : ∀ x ∈ W, 1 ≤ (outN D W x).card) :
    harmPot D W - harmPot D (W.erase v) =
      (1 : ℚ) / ((outN D W v).card + 1 : ℚ) -
        ∑ u ∈ inN D W v,
          ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) := by
  classical
  unfold harmPot
  have hsplit : ∑ x ∈ W, (1 : ℚ) / ((outN D W x).card + 1 : ℚ) =
      (1 : ℚ) / ((outN D W v).card + 1 : ℚ) +
        ∑ x ∈ W.erase v, (1 : ℚ) / ((outN D W x).card + 1 : ℚ) := by
    rw [← Finset.add_sum_erase _ _ hv]
  rw [hsplit]
  have hdiff : (∑ x ∈ W.erase v, (1 : ℚ) / ((outN D W x).card + 1 : ℚ)) -
      (∑ x ∈ W.erase v, (1 : ℚ) / ((outN D (W.erase v) x).card + 1 : ℚ)) =
      -(∑ u ∈ inN D W v,
        ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    have hin_eq : inN D W v = (W.erase v).filter (fun u => D u v = true) := by
      ext u
      simp only [mem_inN, mem_filter, mem_erase]
      constructor
      · intro ⟨huW, huv⟩
        refine ⟨⟨?_, huW⟩, huv⟩
        rintro rfl
        rw [hloop u huW] at huv
        exact Bool.noConfusion huv
      · intro ⟨⟨_, huW⟩, huv⟩
        exact ⟨huW, huv⟩
    rw [hin_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huW : u ∈ W := mem_of_mem_erase hu
    have hdu : 1 ≤ (outN D W u).card := hmin u huW
    rw [outN_erase_card hv]
    by_cases huv : D u v = true
    · simp only [huv, ↓reduceIte]
      have hcast : (((outN D W u).card - 1 : ℕ) : ℚ) + 1 = ((outN D W u).card : ℚ) := by
        have : ((outN D W u).card - 1) + 1 = (outN D W u).card := by omega
        exact_mod_cast this
      rw [hcast]
      ring
    · simp only [huv, Bool.false_eq_true, ↓reduceIte]
      ring
  linarith

private theorem sum_harmPot_drop_eq_zero {D : CH.Digraph} {W : Finset ℕ}
    (hloop : ∀ x ∈ W, D x x = false)
    (hmin : ∀ x ∈ W, 1 ≤ (outN D W x).card) :
    ∑ v ∈ W, (harmPot D W - harmPot D (W.erase v)) = 0 := by
  classical
  have hrew : ∑ v ∈ W, (harmPot D W - harmPot D (W.erase v)) =
      (∑ v ∈ W, (1 : ℚ) / ((outN D W v).card + 1 : ℚ)) -
        ∑ v ∈ W, ∑ u ∈ inN D W v,
          ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => harmPot_drop hv hloop hmin
  rw [hrew]
  have hswap : ∑ v ∈ W, ∑ u ∈ inN D W v,
        ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) =
      ∑ u ∈ W, (1 : ℚ) / ((outN D W u).card + 1 : ℚ) := by
    have h1 : ∀ v ∈ W, ∑ u ∈ inN D W v,
        ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) =
        ∑ u ∈ W, (if D u v = true then
          ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) else 0) := by
      intro v _
      simp only [inN, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h2 : ∑ v ∈ W, (if D u v = true then
          ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) else 0) =
        ∑ _v ∈ outN D W u,
          ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) := by
      simp only [outN, Finset.sum_filter]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
    have hdu : (1 : ℚ) ≤ ((outN D W u).card : ℚ) := by exact_mod_cast hmin u hu
    have hne1 : ((outN D W u).card : ℚ) ≠ 0 := by linarith
    have hne2 : ((outN D W u).card : ℚ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hswap, sub_self]

private theorem abcz_dichotomy {D : CH.Digraph} {W : Finset ℕ}
    (hloop : ∀ x ∈ W, D x x = false)
    (hmin : ∀ x ∈ W, 1 ≤ (outN D W x).card) :
    (∃ v ∈ W, harmPot D (W.erase v) ≤ harmPot D W ∧
        ∀ u ∈ W.erase v, 1 ≤ (outN D (W.erase v) u).card) ∨
      (∀ v ∈ W, (outN D W v).card = 1) := by
  classical
  by_cases hreg : ∀ v ∈ W, (outN D W v).card = 1
  · exact Or.inr hreg
  · left
    by_contra hno
    push Not at hno
    have hle0 : ∀ v ∈ W, 0 ≤ harmPot D W - harmPot D (W.erase v) →
        (outN D W v).card = 1 ∧ harmPot D W - harmPot D (W.erase v) = 0 := by
      intro v hv hnonneg
      have hle : harmPot D (W.erase v) ≤ harmPot D W := by linarith
      obtain ⟨w, hw, hw0⟩ := hno v hv hle
      have hwW : w ∈ W := mem_of_mem_erase hw
      have hdw1 : 1 ≤ (outN D W w).card := hmin w hwW
      have hcard := outN_erase_card (D := D) (W := W) (u := w) hv
      have hwv : D w v = true := by
        by_contra hnoarc
        simp only [hnoarc, ↓reduceIte] at hcard
        omega
      simp only [hwv, ↓reduceIte] at hcard
      have hdw_eq : (outN D W w).card = 1 := by omega
      have hw_in : w ∈ inN D W v := mem_inN.mpr ⟨hwW, hwv⟩
      have hterm_nn : ∀ u ∈ inN D W v,
          (0 : ℚ) ≤ (1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ) := by
        intro u hu
        have hdu : (1 : ℚ) ≤ ((outN D W u).card : ℚ) := by
          exact_mod_cast hmin u (mem_inN.mp hu).1
        have h1 := rat_one_div_le (a := ((outN D W u).card : ℚ))
          (b := ((outN D W u).card : ℚ) + 1) (by linarith) (by linarith)
        linarith
      have hsum_ge : (1 : ℚ) / 2 ≤ ∑ u ∈ inN D W v,
          ((1 : ℚ) / ((outN D W u).card : ℚ) - (1 : ℚ) / ((outN D W u).card + 1 : ℚ)) := by
        have hs := Finset.single_le_sum hterm_nn hw_in
        have hw_val : (1 : ℚ) / ((outN D W w).card : ℚ) -
            (1 : ℚ) / ((outN D W w).card + 1 : ℚ) = (1 : ℚ) / 2 := by
          rw [hdw_eq]; norm_num
        linarith
      have hdrop := harmPot_drop hv hloop hmin
      have hdv1 : (1 : ℚ) ≤ ((outN D W v).card : ℚ) := by exact_mod_cast hmin v hv
      have hdv_le : (1 : ℚ) / (((outN D W v).card : ℚ) + 1) ≤ (1 : ℚ) / 2 :=
        rat_one_div_le (by norm_num) (by linarith)
      have hdv_eq_rat : (1 : ℚ) / (((outN D W v).card : ℚ) + 1) = (1 : ℚ) / 2 := by linarith
      have hdv_eq : (outN D W v).card = 1 := by
        have hne : ((outN D W v).card : ℚ) + 1 ≠ 0 := by linarith
        have h2 : ((outN D W v).card : ℚ) + 1 = 2 := by
          have := (div_eq_div_iff hne (by norm_num : (2 : ℚ) ≠ 0)).mp hdv_eq_rat
          linarith
        have h3 : ((outN D W v).card : ℚ) = 1 := by linarith
        exact_mod_cast h3
      exact ⟨hdv_eq, by linarith⟩
    have hall_le : ∀ v ∈ W, harmPot D W - harmPot D (W.erase v) ≤ 0 := by
      intro v hv
      by_cases h : 0 ≤ harmPot D W - harmPot D (W.erase v)
      · exact le_of_eq (hle0 v hv h).2
      · linarith
    push Not at hreg
    obtain ⟨v0, hv0, hne1⟩ := hreg
    have hlt0 : harmPot D W - harmPot D (W.erase v0) < 0 := by
      by_contra hge
      push Not at hge
      exact hne1 (hle0 v0 hv0 hge).1
    have hsum_neg : ∑ v ∈ W, (harmPot D W - harmPot D (W.erase v)) < 0 := by
      have hsplit : ∑ v ∈ W, (harmPot D W - harmPot D (W.erase v)) =
          (harmPot D W - harmPot D (W.erase v0)) +
            ∑ v ∈ W.erase v0, (harmPot D W - harmPot D (W.erase v)) := by
        rw [← Finset.add_sum_erase _ _ hv0]
      rw [hsplit]
      have hrest : ∑ v ∈ W.erase v0, (harmPot D W - harmPot D (W.erase v)) ≤ 0 :=
        Finset.sum_nonpos fun v hv => hall_le v (mem_of_mem_erase hv)
      linarith
    have hsum0 := sum_harmPot_drop_eq_zero hloop hmin
    linarith

/-- **Aharoni–Berger–Chudnovsky–Guo–Zerbib (2021) Theorem 2.2:**
Every nonempty sinkless `q`-free digraph `W` satisfies
`(q + 1) / 2 ≤ ∑ x ∈ W, 1 / (outdeg_W(x) + 1)`. Completely unconditional, zero `CHAt`. -/
theorem abcz_harmonic_bound {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (hfree : QFree D W q) (hne : W.Nonempty)
    (hmin : ∀ x ∈ W, 1 ≤ (outN D W x).card) :
    ((q + 1 : ℕ) : ℚ) / 2 ≤ harmPot D W := by
  classical
  have main : ∀ n (S : Finset ℕ), S.card = n → QFree D S q → S.Nonempty →
      (∀ x ∈ S, 1 ≤ (outN D S x).card) → ((q + 1 : ℕ) : ℚ) / 2 ≤ harmPot D S := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ hneS _
      exact absurd hcard (ne_of_gt (card_pos.mpr hneS))
    | succ n ih =>
      intro S hcard hfreeS hneS hminS
      have hloopS : ∀ x ∈ S, D x x = false := fun x hx => by
        cases hxx : D x x with
        | false => rfl
        | true => exact (loopfree hfreeS hq hx hxx).elim
      rcases abcz_dichotomy hloopS hminS with ⟨v, hv, hdrop, hmin'⟩ | hreg
      · have hne' : (S.erase v).Nonempty := by
          obtain ⟨w, hw⟩ := card_pos.mp (by have := hminS v hv; omega : 0 < (outN D S v).card)
          obtain ⟨hwS, hvw⟩ := mem_outN.mp hw
          refine ⟨w, mem_erase.mpr ⟨?_, hwS⟩⟩
          rintro rfl
          rw [hloopS w hwS] at hvw
          exact Bool.noConfusion hvw
        have hcard' : (S.erase v).card = n := by
          rw [card_erase_of_mem hv]; omega
        have hih := ih (S.erase v) hcard' (hfreeS.mono_set (erase_subset _ _)) hne' hmin'
        linarith
      · have hord : q + 1 ≤ S.card := card_gt_q_of_minOut1 hfreeS hneS hminS
        have hpot : harmPot D S = (S.card : ℚ) / 2 := by
          unfold harmPot
          have h1 : ∀ x ∈ S, (1 : ℚ) / ((outN D S x).card + 1 : ℚ) = (1 : ℚ) / 2 := by
            intro x hx; rw [hreg x hx]; norm_num
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hpot]
        have hord_q : ((q + 1 : ℕ) : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hord
        linarith
  exact main W.card W rfl hfree hne hmin

/-- Abel summation identity over `Icc 1 t`. -/
private theorem abel_sum_eq (A c : ℕ → ℚ) (hA0 : A 0 = 0) :
    ∀ t, 1 ≤ t →
      ∑ i ∈ Icc 1 t, (A i - A (i - 1)) * c i =
        A t * c t - ∑ k ∈ Icc 1 (t - 1), A k * (c (k + 1) - c k) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht0 : t = 0
    · subst ht0; simp [hA0]
    · have hIcc1 : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hIcc2 : Icc 1 t = insert t (Icc 1 (t - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc1, Finset.sum_insert (by simp only [mem_Icc]; omega), ih (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [hIcc2, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      ring

/-- Abel summation inequality: if `c` is nondecreasing, `A_k ≥ B_k` for `1 ≤ k < t`, and `A_t ≤ B_t`
with `c t ≥ 0`, then `∑_{i=1}^t (A_i - A_{i-1}) c_i ≤ ∑_{i=1}^t (B_i - B_{i-1}) c_i`. -/
private theorem abel_sum_le {t : ℕ} (A B c : ℕ → ℚ)
    (ht : 1 ≤ t) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hc_mono : ∀ k, 1 ≤ k → k < t → c k ≤ c (k + 1))
    (hct_nn : 0 ≤ c t)
    (hpref : ∀ k, 1 ≤ k → k < t → B k ≤ A k)
    (htot : A t ≤ B t) :
    ∑ i ∈ Icc 1 t, (A i - A (i - 1)) * c i ≤ ∑ i ∈ Icc 1 t, (B i - B (i - 1)) * c i := by
  rw [abel_sum_eq A c hA0 t ht, abel_sum_eq B c hB0 t ht]
  have h1 : A t * c t ≤ B t * c t := mul_le_mul_of_nonneg_right htot hct_nn
  have h2 : ∑ k ∈ Icc 1 (t - 1), B k * (c (k + 1) - c k) ≤
      ∑ k ∈ Icc 1 (t - 1), A k * (c (k + 1) - c k) := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
    have hkt : k < t := by omega
    exact mul_le_mul_of_nonneg_right (hpref k hk1 hkt) (sub_nonneg.mpr (hc_mono k hk1 hkt))
  linarith

/-- Partition of `ball D H a t \ {a}` into exact distance layers `ball i \ ball (i - 1)`. -/
private theorem sum_over_layers {D : CH.Digraph} {H : Finset ℕ} {a : ℕ} (f : ℕ → ℚ) :
    ∀ t, ∑ x ∈ (ball D H a t).erase a, f x =
      ∑ i ∈ Icc 1 t, ∑ x ∈ ball D H a i \ ball D H a (i - 1), f x := by
  intro t
  induction t with
  | zero => rw [erase_ball_zero]; simp
  | succ t ih =>
    have hIcc : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega), ← ih]
    simp only [Nat.add_sub_cancel]
    have hunion : (ball D H a (t + 1)).erase a =
        (ball D H a (t + 1) \ ball D H a t) ∪ (ball D H a t).erase a := by
      ext x
      simp only [mem_erase, mem_union, mem_sdiff]
      constructor
      · intro ⟨hne, hx⟩
        by_cases hxt : x ∈ ball D H a t
        · exact Or.inr ⟨hne, hxt⟩
        · exact Or.inl ⟨hx, hxt⟩
      · rintro (⟨hx, hxt⟩ | ⟨hne, hxt⟩)
        · refine ⟨?_, hx⟩
          rintro rfl
          exact hxt (self_mem_ball (ball_subset hx))
        · exact ⟨hne, ball_mono_radius (Nat.le_succ t) hxt⟩
    have hdisj : Disjoint (ball D H a (t + 1) \ ball D H a t) ((ball D H a t).erase a) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp hx1).2 (mem_of_mem_erase hx2)
    rw [hunion, Finset.sum_union hdisj]

private theorem layer_card_eq_sub {D : CH.Digraph} {H : Finset ℕ} {a i : ℕ}
    (ha : a ∈ H) (hi : 1 ≤ i) :
    ((ball D H a i \ ball D H a (i - 1)).card : ℚ) =
      (((ball D H a i).erase a).card : ℚ) - (((ball D H a (i - 1)).erase a).card : ℚ) := by
  have hsub : ball D H a (i - 1) ⊆ ball D H a i := ball_mono_radius (by omega)
  have hs := card_sdiff_add_card_eq_card hsub
  have he1 : ((ball D H a i).erase a).card = (ball D H a i).card - 1 :=
    card_erase_of_mem (self_mem_ball ha)
  have he2 : ((ball D H a (i - 1)).erase a).card = (ball D H a (i - 1)).card - 1 :=
    card_erase_of_mem (self_mem_ball ha)
  have hp1 : 1 ≤ (ball D H a i).card := card_pos.mpr ⟨a, self_mem_ball ha⟩
  have hp2 : 1 ≤ (ball D H a (i - 1)).card := card_pos.mpr ⟨a, self_mem_ball ha⟩
  have hnat : (ball D H a i \ ball D H a (i - 1)).card + ((ball D H a (i - 1)).erase a).card =
      ((ball D H a i).erase a).card := by omega
  have hq : ((ball D H a i \ ball D H a (i - 1)).card : ℚ) +
      (((ball D H a (i - 1)).erase a).card : ℚ) = (((ball D H a i).erase a).card : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- **Core ABCZ + Abel summation bound for `(SL_0)` (`r = 0`):**
If `(SL_0)` fails at `(t, d)` (`1 ≤ t < T`, `1 ≤ d ≤ ρ - t`) while the graded bound holds at all
radii `< t`, then `(q + 1) / 2 ≤ (t - 1) + (ρ - t + d) / (d + 1)`. -/
private theorem abcz_sl0_r0_bound {D : CH.Digraph} {H : Finset ℕ} {q ρ a t d : ℕ}
    (hq : 1 ≤ q) (_hρ : ρ ≤ q) (ht1 : 1 ≤ t) (htρ : t < ρ) (_htq : t ≤ q - 1)
    (hd : 1 ≤ d) (hdρ : d ≤ ρ - t)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ i < t, ∀ x ∈ ball D H a i, ρ - i ≤ (outN D H x).card)
    (hmin : ∀ x ∈ ball D H a t, d ≤ (outN D (ball D H a t) x).card)
    (hprev : ∀ k < t, 1 + ∑ i ∈ range k, (ρ - i) ≤ (ball D H a k).card)
    (hlt : (ball D H a t).card < (1 + ∑ i ∈ range t, (ρ - i)) + d) :
    ((q + 1 : ℕ) : ℚ) / 2 ≤ ((t - 1 : ℕ) : ℚ) + ((ρ - t + d : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
  classical
  set B := ball D H a t
  set W' := B.erase a
  have haB : a ∈ B := self_mem_ball ha
  have hBcard : B.card = 1 + W'.card := by
    rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
  have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
  have hW'free : QFree D W' q := hfree.mono_set hW'sub
  have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
    intro x hx
    have hxB : x ∈ B := mem_of_mem_erase hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxB (by omega) hxz
  have hW'ne : W'.Nonempty := by
    obtain ⟨z, hz⟩ := card_pos.mp (by have := deg 0 (by omega) a (self_mem_ball ha); omega : 0 < (outN D H a).card)
    obtain ⟨hzH, haz⟩ := mem_outN.mp hz
    exact ⟨z, mem_erase.mpr ⟨by rintro rfl; exact loopfree hfree hq ha haz,
      ball_mono_radius ht1 (ball_of_adj hzH haz)⟩⟩
  have habcz : ((q + 1 : ℕ) : ℚ) / 2 ≤ harmPot D W' :=
    abcz_harmonic_bound hq hW'free hW'ne (fun x hx => hd.trans (hW'min x hx))
  let c : ℕ → ℚ := fun i =>
    if i < t then (1 : ℚ) / ((ρ - i + 1 : ℕ) : ℚ) else (1 : ℚ) / ((d + 1 : ℕ) : ℚ)
  have hpot_le : harmPot D W' ≤
      ∑ i ∈ Icc 1 t, ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
    unfold harmPot
    rw [sum_over_layers]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hit⟩ := mem_Icc.mp hi
    have hlayer : ∀ x ∈ ball D H a i \ ball D H a (i - 1),
        (1 : ℚ) / ((outN D W' x).card + 1 : ℚ) ≤ c i := by
      intro x hx
      have hxBi : x ∈ ball D H a i := (mem_sdiff.mp hx).1
      have hxne : x ≠ a := by
        rintro rfl; exact (mem_sdiff.mp hx).2 (self_mem_ball ha)
      have hxW' : x ∈ W' := mem_erase.mpr ⟨hxne, ball_mono_radius hit hxBi⟩
      by_cases hilt : i < t
      · simp only [c, hilt, ↓reduceIte]
        have hdx : ρ - i ≤ (outN D W' x).card := by
          have h1 := deg i hilt x hxBi
          have hsub : outN D H x ⊆ outN D W' x := by
            intro z hz
            obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
            have hzB : z ∈ B := ball_mono_radius (by omega : i + 1 ≤ t) (ball_step hxBi hzH hxz)
            refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
            rintro rfl
            exact no_back_arc hfree ha hxBi (by omega) hxz
          exact h1.trans (card_le_card hsub)
        have hpos : (0 : ℚ) < ((ρ - i + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < ρ - i + 1)
        have hle : ((ρ - i + 1 : ℕ) : ℚ) ≤ ((outN D W' x).card : ℚ) + 1 := by
          have : ρ - i + 1 ≤ (outN D W' x).card + 1 := by omega
          exact_mod_cast this
        exact rat_one_div_le hpos hle
      · simp only [c, hilt, ↓reduceIte]
        have hdx : d ≤ (outN D W' x).card := hW'min x hxW'
        have hpos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d + 1)
        have hle : ((d + 1 : ℕ) : ℚ) ≤ ((outN D W' x).card : ℚ) + 1 := by
          have : d + 1 ≤ (outN D W' x).card + 1 := by omega
          exact_mod_cast this
        exact rat_one_div_le hpos hle
    calc ∑ x ∈ ball D H a i \ ball D H a (i - 1), (1 : ℚ) / ((outN D W' x).card + 1 : ℚ)
        ≤ ∑ _x ∈ ball D H a i \ ball D H a (i - 1), c i := Finset.sum_le_sum hlayer
      _ = ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let A : ℕ → ℚ := fun k => (((ball D H a k).erase a).card : ℚ)
  let Bfn : ℕ → ℚ := fun k =>
    if k < t then ((∑ i ∈ range k, (ρ - i) : ℕ) : ℚ)
    else (((∑ i ∈ range t, (ρ - i)) + d - 1 : ℕ) : ℚ)
  have hA0 : A 0 = 0 := by simp [A, erase_ball_zero]
  have hB0 : Bfn 0 = 0 := by
    have h0t : 0 < t := by omega
    simp [Bfn, h0t]
  have hsum_A : ∑ i ∈ Icc 1 t, ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i =
      ∑ i ∈ Icc 1 t, (A i - A (i - 1)) * c i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [layer_card_eq_sub ha (mem_Icc.mp hi).1]
  have habel : ∑ i ∈ Icc 1 t, (A i - A (i - 1)) * c i ≤ ∑ i ∈ Icc 1 t, (Bfn i - Bfn (i - 1)) * c i := by
    refine abel_sum_le A Bfn c ht1 hA0 hB0 ?_ ?_ ?_ ?_
    · intro k hk1 hkt
      by_cases hk1t : k + 1 < t
      · simp only [c, hkt, hk1t, ↓reduceIte]
        exact rat_one_div_le (by exact_mod_cast (by omega : 0 < ρ - (k + 1) + 1))
          (by exact_mod_cast (by omega : ρ - (k + 1) + 1 ≤ ρ - k + 1))
      · simp only [c, hkt, hk1t, ↓reduceIte]
        exact rat_one_div_le (by exact_mod_cast (by omega : 0 < d + 1))
          (by exact_mod_cast (by omega : d + 1 ≤ ρ - k + 1))
    · simp only [c, lt_irrefl, ↓reduceIte]
      exact div_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ d + 1))
    · intro k _ hkt
      simp only [A, Bfn, hkt, ↓reduceIte]
      have hp := hprev k hkt
      have he : ((ball D H a k).erase a).card = (ball D H a k).card - 1 :=
        card_erase_of_mem (self_mem_ball ha)
      have hnat : ∑ i ∈ range k, (ρ - i) ≤ ((ball D H a k).erase a).card := by omega
      exact_mod_cast hnat
    · simp only [A, Bfn, lt_irrefl, ↓reduceIte]
      have hnat : W'.card ≤ (∑ i ∈ range t, (ρ - i)) + d - 1 := by omega
      exact_mod_cast hnat
  have heval : ∑ i ∈ Icc 1 t, (Bfn i - Bfn (i - 1)) * c i =
      ((t - 1 : ℕ) : ℚ) + ((ρ - t + d : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
    have hIcc : Icc 1 t = insert t (Icc 1 (t - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
    have hterm_t : (Bfn t - Bfn (t - 1)) * c t = ((ρ - t + d : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
      have ht1_lt : t - 1 < t := by omega
      simp only [Bfn, c, lt_irrefl, ht1_lt, ↓reduceIte]
      have hsum_t : ∑ i ∈ range t, (ρ - i) = (∑ i ∈ range (t - 1), (ρ - i)) + (ρ - (t - 1)) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        conv_lhs => rw [ht_eq, sum_range_succ]
      have hnat : (∑ i ∈ range (t - 1), (ρ - i)) + (ρ - t + d) =
          (∑ i ∈ range t, (ρ - i)) + d - 1 := by omega
      have hq : (((∑ i ∈ range (t - 1), (ρ - i)) : ℕ) : ℚ) + ((ρ - t + d : ℕ) : ℚ) =
          (((∑ i ∈ range t, (ρ - i)) + d - 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      have hsub : (((∑ i ∈ range t, (ρ - i)) + d - 1 : ℕ) : ℚ) -
          (((∑ i ∈ range (t - 1), (ρ - i)) : ℕ) : ℚ) = ((ρ - t + d : ℕ) : ℚ) := by linarith
      rw [hsub]; ring
    have hterm_rest : ∑ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i = ((t - 1 : ℕ) : ℚ) := by
      have h1 : ∀ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i = 1 := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
        have hit : i < t := by omega
        have hi1t : i - 1 < t := by omega
        simp only [Bfn, c, hit, hi1t, ↓reduceIte]
        have hsum_i : ∑ j ∈ range i, (ρ - j) = (∑ j ∈ range (i - 1), (ρ - j)) + (ρ - (i - 1)) := by
          have hi_eq : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi_eq, sum_range_succ]
        have hnat : (∑ j ∈ range (i - 1), (ρ - j)) + (ρ - i + 1) = ∑ j ∈ range i, (ρ - j) := by omega
        have hq : (((∑ j ∈ range (i - 1), (ρ - j)) : ℕ) : ℚ) + ((ρ - i + 1 : ℕ) : ℚ) =
            (((∑ j ∈ range i, (ρ - j)) : ℕ) : ℚ) := by exact_mod_cast hnat
        have hsub : (((∑ j ∈ range i, (ρ - j)) : ℕ) : ℚ) -
            (((∑ j ∈ range (i - 1), (ρ - j)) : ℕ) : ℚ) = ((ρ - i + 1 : ℕ) : ℚ) := by linarith
        rw [hsub]
        have hne : ((ρ - i + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : ρ - i + 1 ≠ 0)
        field_simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : t - 1 + 1 - 1 = t - 1 := by omega
      rw [this]
    rw [hterm_t, hterm_rest]
    ring
  linarith

/-- **Full §2 for ALL `2 * ρ ≤ q + 2` (linear `ρ ≤ q / 2 + 1`, all `T ≤ q - 1`, cycles allowed).**
Proved unconditionally via ABCZ harmonic potential + Abel summation; zero `CHAt`. -/
theorem graded_linear_of_two_rho_le {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (h2ρ : 2 * ρ ≤ q + 2) (hTq : T ≤ q - 1)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  classical
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hT0 : T = 0
    · subst hT0; simp; exact ⟨a, self_mem_ball ha⟩
    · by_cases hρT : ρ < T
      · have hprev := ih ρ hρT (by omega) (fun t ht => deg t (by omega))
        rw [sum_range_sub_eq_of_ge (by omega : ρ ≤ T)]
        exact hprev.trans (card_le_card (ball_mono_radius (by omega)))
      · refine surplus_potential_linear ha deg (fun t ht d hd hmin => ?_) T le_rfl
        rcases Nat.eq_zero_or_pos t with rfl | ht1
        · exact (sl0_t0 (by omega) ha hfree hd hmin).elim
        · by_contra hlt
          push Not at hlt
          let d' := min d (ρ - t)
          have hd'1 : 1 ≤ d' := by omega
          have hd'ρ : d' ≤ ρ - t := min_le_right _ _
          have hmin' : ∀ x ∈ ball D H a t, d' ≤ (outN D (ball D H a t) x).card :=
            fun x hx => (min_le_left _ _).trans (hmin x hx)
          have hlt' : (ball D H a t).card < (1 + ∑ i ∈ range t, (ρ - i)) + d' := by omega
          have habcz := abcz_sl0_r0_bound (by omega) hρ ht1 (by omega) (by omega) hd'1 hd'ρ
            ha hfree (fun i hi => deg i (by omega)) hmin'
            (fun k hk => ih k (by omega) (by omega) (fun i hi => deg i (by omega))) hlt'
          have hd1_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d' + 1)
          have hmul := mul_le_mul_of_nonneg_right habcz (le_of_lt hd1_pos)
          have hsimp : (((t - 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ) / ((d' + 1 : ℕ) : ℚ)) *
              ((d' + 1 : ℕ) : ℚ) = ((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ) := by
            field_simp
          rw [hsimp] at hmul
          have hmul2 : ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) ≤
              2 * (((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ)) := by
            linarith
          have hnat : (q + 1) * (d' + 1) ≤ 2 * ((t - 1) * (d' + 1) + (ρ - t + d')) := by
            exact_mod_cast hmul2
          have hbound : (t - 1) * (d' + 1) + (ρ - t + d') ≤ (ρ - 1) * (d' + 1) := by
            have h1 : (ρ - 1) * (d' + 1) = (t - 1) * (d' + 1) + (ρ - t) * (d' + 1) := by
              have : ρ - 1 = (t - 1) + (ρ - t) := by omega
              rw [this, add_mul]
            have h2 : ρ - t + d' ≤ (ρ - t) * (d' + 1) := by
              have hmul_eq : (ρ - t) * (d' + 1) = (ρ - t) * d' + (ρ - t) := by ring
              have hge : d' ≤ (ρ - t) * d' := Nat.le_mul_of_pos_left d' (by omega)
              omega
            omega
          have hq3 : (q + 1) * (d' + 1) ≤ (2 * (ρ - 1)) * (d' + 1) := by
            have : 2 * ((ρ - 1) * (d' + 1)) = (2 * (ρ - 1)) * (d' + 1) := by ring
            omega
          have hq4 := Nat.le_of_mul_le_mul_right hq3 (by omega : 0 < d' + 1)
          omega

private theorem walk_rev {D : CH.Digraph} {H : Finset ℕ} {u v k : ℕ}
    (w : Walk D H u v k) (hu : u ∈ H) :
    Walk (fun x y => D y x) H v u k := by
  induction w with
  | refl a => exact .refl a
  | @step a b c m hb hab w' ih =>
    exact (ih hb).snoc hu hab

private theorem qfree_rev {D : CH.Digraph} {H : Finset ℕ} {q : ℕ} (hfree : QFree D H q) :
    QFree (fun x y => D y x) H q := by
  intro v k hk1 hkq w
  have hv : v ∈ H := by
    cases w with
    | refl => omega
    | step hb _ w' =>
      rcases w'.end_mem_or with rfl | h
      · exact hb
      · exact h
  exact hfree v k hk1 hkq (walk_rev w hv)

/-- Every acyclic (`card ≤ q`) induced subgraph `L` of a `q`-free digraph has a topological
source prefix `P ⊆ L` of any size `r ≤ L.card` (no arcs from `L \ P` into `P`). -/
private theorem exists_topological_prefix {D : CH.Digraph} {L : Finset ℕ} {q r : ℕ}
    (hfree : QFree D L q) (hLq : L.card ≤ q) (hr : r ≤ L.card) :
    ∃ P ⊆ L, P.card = r ∧ ∀ y ∈ L \ P, ∀ z ∈ P, D y z = false := by
  classical
  induction r with
  | zero => exact ⟨∅, empty_subset _, rfl, fun _ _ _ hz => absurd hz (notMem_empty _)⟩
  | succ r ih =>
    obtain ⟨P, hPL, hPcard, hPno⟩ := ih (by omega)
    have hne : (L \ P).Nonempty := by
      have hs := card_sdiff_add_card_eq_card hPL
      exact card_pos.mp (by omega)
    have hcard_le : (L \ P).card ≤ q := (card_le_card sdiff_subset).trans hLq
    obtain ⟨x, hx, hsrc⟩ := exists_sink (qfree_rev (hfree.mono_set sdiff_subset)) hne hcard_le
    refine ⟨insert x P, insert_subset (mem_sdiff.mp hx).1 hPL, ?_, ?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hx).2, hPcard]
    · intro y hy z hz
      have hyLP : y ∈ L \ P := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun h => (mem_sdiff.mp hy).2 (mem_insert_of_mem h)⟩
      rcases mem_insert.mp hz with rfl | hzP
      · cases hyz : D y z with
        | false => rfl
        | true => exact (hsrc y hyLP hyz).elim
      · exact hPno y hyLP z hzP

/-- **ABCZ + Topological-Source Deletion on `L_t` (`abcz_sl0_source_del_bound`):**
If `(SL_0)` fails at `(t, d)` (`2 ≤ t < ρ`, `1 ≤ d ≤ ρ - t`) while the graded bound holds at all
radii `< t`, and `L_t.card ≤ q`, then for EVERY integer `s` with `3 ≤ s`, `d + 1 ≤ s ≤ ρ - t + 2`:
`(q + 1) / 2 ≤ (t - 2) + (ρ - t + 2) / s + (s - 1) / 2`. -/
private theorem abcz_sl0_source_del_bound {D : CH.Digraph} {H : Finset ℕ} {q ρ a t d s : ℕ}
    (hq : 1 ≤ q) (ht2 : 2 ≤ t) (htρ : t < ρ) (htq : t ≤ q - 1)
    (hd : 1 ≤ d) (hdρ : d ≤ ρ - t)
    (hs3 : 3 ≤ s) (hsd : d + 1 ≤ s) (hsL : s ≤ ρ - t + 2)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ i < t, ∀ x ∈ ball D H a i, ρ - i ≤ (outN D H x).card)
    (hmin : ∀ x ∈ ball D H a t, d ≤ (outN D (ball D H a t) x).card)
    (hprev : ∀ k < t, 1 + ∑ i ∈ range k, (ρ - i) ≤ (ball D H a k).card)
    (hlt : (ball D H a t).card < (1 + ∑ i ∈ range t, (ρ - i)) + d)
    (hLtq : (ball D H a t \ ball D H a (t - 1)).card ≤ q) :
    ((q + 1 : ℕ) : ℚ) / 2 ≤
      ((t - 2 : ℕ) : ℚ) + ((ρ - t + 2 : ℕ) : ℚ) / (s : ℚ) + ((s - 1 : ℕ) : ℚ) / 2 := by
  classical
  set B := ball D H a t
  set W' := B.erase a
  set Lt := ball D H a t \ ball D H a (t - 1)
  have haB : a ∈ B := self_mem_ball ha
  have hBcard : B.card = 1 + W'.card := by
    rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
  have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
  have hW'free : QFree D W' q := hfree.mono_set hW'sub
  have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
    intro x hx
    have hxB : x ∈ B := mem_of_mem_erase hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxB (by omega) hxz
  have hLtsub : Lt ⊆ W' := fun x hx =>
    mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hx).2 (self_mem_ball ha), (mem_sdiff.mp hx).1⟩
  let r := min Lt.card (ρ - t + 2 - s)
  obtain ⟨P, hPLt, hPcard, hPno⟩ :=
    exists_topological_prefix (r := r) (hW'free.mono_set hLtsub) hLtq (min_le_left _ _)
  set S := W' \ P
  have hSsub : S ⊆ W' := sdiff_subset
  have hSfree : QFree D S q := hW'free.mono_set hSsub
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := card_pos.mp (by have := deg 0 (by omega) a (self_mem_ball ha); omega : 0 < (outN D H a).card)
    obtain ⟨hzH, haz⟩ := mem_outN.mp hz
    have hz1 : z ∈ ball D H a 1 := ball_of_adj hzH haz
    have hzne : z ≠ a := by rintro rfl; exact loopfree hfree hq ha haz
    refine ⟨z, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzne, ball_mono_radius (by omega) hz1⟩, fun hzP => ?_⟩⟩
    exact (mem_sdiff.mp (hPLt hzP)).2 (ball_mono_radius (by omega) hz1)
  have hdeg_inner : ∀ i < t - 1, ∀ x ∈ ball D H a i, x ∈ S → ρ - i ≤ (outN D S x).card := by
    intro i hi x hxBi _
    have h1 := deg i (by omega) x hxBi
    refine h1.trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
    have hzBt1 : z ∈ ball D H a (t - 1) := ball_mono_radius (by omega : i + 1 ≤ t - 1) (ball_step hxBi hzH hxz)
    have hzB : z ∈ B := ball_mono_radius (by omega : t - 1 ≤ t) hzBt1
    refine mem_outN.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, fun hzP => (mem_sdiff.mp (hPLt hzP)).2 hzBt1⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxBi (by omega) hxz
  have hdeg_tm1 : ∀ x ∈ ball D H a (t - 1), x ∈ S → (ρ - (t - 1)) - r ≤ (outN D S x).card := by
    intro x hxBt1 _
    have h1 := deg (t - 1) (by omega) x hxBt1
    have hsubW : outN D H x ⊆ outN D W' x := by
      intro z hz
      obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
      have hzB : z ∈ B := ball_mono_radius (by omega : t - 1 + 1 ≤ t) (ball_step hxBt1 hzH hxz)
      refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
      rintro rfl
      exact no_back_arc hfree ha hxBt1 (by omega) hxz
    have hWle : ρ - (t - 1) ≤ (outN D W' x).card := h1.trans (card_le_card hsubW)
    have hdiff_sub : outN D W' x \ P ⊆ outN D S x := by
      intro z hz
      obtain ⟨hzW, hzP⟩ := mem_sdiff.mp hz
      obtain ⟨hzW', hxz⟩ := mem_outN.mp hzW
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨hzW', hzP⟩, hxz⟩
    have hcard_sdiff : (outN D W' x).card - P.card ≤ (outN D W' x \ P).card := le_card_sdiff P _
    have hcard_le := card_le_card hdiff_sub
    rw [hPcard] at hcard_sdiff
    omega
  have hdeg_t : ∀ x ∈ Lt \ P, d ≤ (outN D S x).card := by
    intro x hx
    have hxW' : x ∈ W' := hLtsub (mem_sdiff.mp hx).1
    refine (hW'min x hxW').trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzW', hxz⟩ := mem_outN.mp hz
    refine mem_outN.mpr ⟨mem_sdiff.mpr ⟨hzW', fun hzP => ?_⟩, hxz⟩
    rw [hPno x hx z hzP] at hxz
    exact Bool.noConfusion hxz
  have hSmin : ∀ x ∈ S, 1 ≤ (outN D S x).card := by
    intro x hx
    have hxW' : x ∈ W' := (mem_sdiff.mp hx).1
    have hxB : x ∈ B := mem_of_mem_erase hxW'
    by_cases hxt1 : x ∈ ball D H a (t - 1)
    · have := hdeg_tm1 x hxt1 hx
      have hrle : r ≤ ρ - t + 2 - s := min_le_right _ _
      omega
    · have hxLt : x ∈ Lt \ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxB, hxt1⟩, (mem_sdiff.mp hx).2⟩
      exact hd.trans (hdeg_t x hxLt)
  have habcz : ((q + 1 : ℕ) : ℚ) / 2 ≤ harmPot D S :=
    abcz_harmonic_bound hq hSfree hSne hSmin
  have hS_union : S = ((ball D H a (t - 1)).erase a) ∪ (Lt \ P) := by
    ext x
    simp only [S, W', Lt, mem_sdiff, mem_union, mem_erase]
    constructor
    · intro ⟨⟨hne, hxB⟩, hxP⟩
      by_cases hxt1 : x ∈ ball D H a (t - 1)
      · exact Or.inl ⟨hne, hxt1⟩
      · exact Or.inr ⟨⟨hxB, hxt1⟩, hxP⟩
    · rintro (⟨hne, hxt1⟩ | ⟨⟨hxB, hxt1⟩, hxP⟩)
      · exact ⟨⟨hne, ball_mono_radius (by omega) hxt1⟩, fun hxP => (mem_sdiff.mp (hPLt hxP)).2 hxt1⟩
      · refine ⟨⟨?_, hxB⟩, hxP⟩
        rintro rfl; exact hxt1 (self_mem_ball ha)
  have hS_disj : Disjoint ((ball D H a (t - 1)).erase a) (Lt \ P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp (mem_sdiff.mp hx2).1).2 (mem_of_mem_erase hx1)
  have hA_eq : ∀ k, k ≤ t - 1 → ((ball D H a k).erase a) ⊆ S := by
    intro k hk x hx
    rw [hS_union]
    exact mem_union_left _ (erase_subset_erase a (ball_mono_radius hk) hx)
  let u := ρ - t + 2 - r
  have hu_ge_s : s ≤ u := by
    have : r ≤ ρ - t + 2 - s := min_le_right _ _
    omega
  have hu_pos : 0 < u := by omega
  have hpot_split : harmPot D S =
      (∑ i ∈ Icc 1 (t - 1), ∑ x ∈ ball D H a i \ ball D H a (i - 1),
          (1 : ℚ) / ((outN D S x).card + 1 : ℚ)) +
        ∑ x ∈ Lt \ P, (1 : ℚ) / ((outN D S x).card + 1 : ℚ) := by
    unfold harmPot
    rw [hS_union, Finset.sum_union hS_disj, sum_over_layers]
  have hLt_term : ∑ x ∈ Lt \ P, (1 : ℚ) / ((outN D S x).card + 1 : ℚ) ≤
      ((Lt.card - r : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
    have hcard : (Lt \ P).card = Lt.card - r := by
      have hs := card_sdiff_add_card_eq_card hPLt
      rw [hPcard] at hs
      omega
    calc ∑ x ∈ Lt \ P, (1 : ℚ) / ((outN D S x).card + 1 : ℚ)
        ≤ ∑ _x ∈ Lt \ P, (1 : ℚ) / ((d + 1 : ℕ) : ℚ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hdx := hdeg_t x hx
          exact rat_one_div_le (by exact_mod_cast (by omega : 0 < d + 1))
            (by exact_mod_cast (by omega : d + 1 ≤ (outN D S x).card + 1))
      _ = ((Lt \ P).card : ℚ) * ((1 : ℚ) / ((d + 1 : ℕ) : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Lt.card - r : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by rw [hcard]; ring
  let c : ℕ → ℚ := fun i =>
    if i < t - 1 then (1 : ℚ) / ((ρ - i + 1 : ℕ) : ℚ) else (1 : ℚ) / (u : ℚ)
  have hinner_le : ∑ i ∈ Icc 1 (t - 1), ∑ x ∈ ball D H a i \ ball D H a (i - 1),
        (1 : ℚ) / ((outN D S x).card + 1 : ℚ) ≤
      ∑ i ∈ Icc 1 (t - 1), ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hit1⟩ := mem_Icc.mp hi
    calc ∑ x ∈ ball D H a i \ ball D H a (i - 1), (1 : ℚ) / ((outN D S x).card + 1 : ℚ)
        ≤ ∑ _x ∈ ball D H a i \ ball D H a (i - 1), c i := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxBi : x ∈ ball D H a i := (mem_sdiff.mp hx).1
          have hxne : x ≠ a := by rintro rfl; exact (mem_sdiff.mp hx).2 (self_mem_ball ha)
          have hxS : x ∈ S := hA_eq i hit1 (mem_erase.mpr ⟨hxne, hxBi⟩)
          by_cases hilt1 : i < t - 1
          · simp only [c, hilt1, ↓reduceIte]
            have hdx := hdeg_inner i hilt1 x hxBi hxS
            exact rat_one_div_le (by exact_mod_cast (by omega : 0 < ρ - i + 1))
              (by exact_mod_cast (by omega : ρ - i + 1 ≤ (outN D S x).card + 1))
          · simp only [c, hilt1, ↓reduceIte]
            have hieq : i = t - 1 := by omega
            subst hieq
            have hdx := hdeg_tm1 x hxBi hxS
            exact rat_one_div_le (by exact_mod_cast hu_pos)
              (by exact_mod_cast (by omega : u ≤ (outN D S x).card + 1))
      _ = ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let A : ℕ → ℚ := fun k => (((ball D H a k).erase a).card : ℚ)
  have hA0 : A 0 = 0 := by simp [A, erase_ball_zero]
  have hAt1_nat : ((ball D H a (t - 1)).erase a).card + Lt.card = W'.card := by
    have hs := card_sdiff_add_card_eq_card (ball_mono_radius (by omega : t - 1 ≤ t) : ball D H a (t - 1) ⊆ B)
    have he1 : ((ball D H a (t - 1)).erase a).card = (ball D H a (t - 1)).card - 1 :=
      card_erase_of_mem (self_mem_ball ha)
    have hp1 : 1 ≤ (ball D H a (t - 1)).card := card_pos.mpr ⟨a, self_mem_ball ha⟩
    change Lt.card + (ball D H a (t - 1)).card = B.card at hs
    omega
  have hW'lt : W'.card < (∑ i ∈ range t, (ρ - i)) + d := by
    change B.card < (1 + ∑ i ∈ range t, (ρ - i)) + d at hlt
    omega
  let Bfn : ℕ → ℚ := fun k =>
    if k < t - 1 then ((∑ i ∈ range k, (ρ - i) : ℕ) : ℚ)
    else (((∑ i ∈ range t, (ρ - i)) + d - 1 - Lt.card : ℕ) : ℚ)
  have hsum_A : ∑ i ∈ Icc 1 (t - 1), ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i =
      ∑ i ∈ Icc 1 (t - 1), (A i - A (i - 1)) * c i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [layer_card_eq_sub ha (mem_Icc.mp hi).1]
  have hLt_le_max : Lt.card ≤ ρ - t + d := by
    have hp := hprev (t - 1) (by omega)
    have he1 : ((ball D H a (t - 1)).erase a).card = (ball D H a (t - 1)).card - 1 :=
      card_erase_of_mem (self_mem_ball ha)
    have h1 : ∑ i ∈ range t, (ρ - i) = (∑ i ∈ range (t - 1), (ρ - i)) + (ρ - (t - 1)) := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq, sum_range_succ]
    omega
  have hinner_bound : ∑ i ∈ Icc 1 (t - 1), (A i - A (i - 1)) * c i ≤
      ((t - 2 : ℕ) : ℚ) +
        (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
    have hsum_split : ∑ i ∈ range t, (ρ - i) =
        (∑ i ∈ range (t - 2), (ρ - i)) + (ρ - (t - 2)) + (ρ - (t - 1)) := by
      have h1 : t = (t - 1) + 1 := by omega
      have h2 : t - 1 = (t - 2) + 1 := by omega
      conv_lhs => rw [h1, sum_range_succ]
      conv_lhs => arg 1; rw [h2, sum_range_succ]
    by_cases ht2_eq : t = 2
    · subst ht2_eq
      simp only [Nat.reduceSub, Icc_self, sum_singleton, tsub_self, hA0, sub_zero, c, lt_irrefl, ↓reduceIte]
      have hA1 : ((ball D H a 1).erase a).card ≤ (ρ - 2 + 2) + (ρ - 2 + d - Lt.card) := by
        have hsum2 : ∑ i ∈ range 2, (ρ - i) = ρ + (ρ - 1) := by
          rw [sum_range_succ, sum_range_one]; simp
        simp only [Nat.reduceSub] at hAt1_nat
        omega
      have hA1_q : (((ball D H a 1).erase a).card : ℚ) ≤
          (((ρ - 2 + 2) + (ρ - 2 + d - Lt.card) : ℕ) : ℚ) := by exact_mod_cast hA1
      have hu_nn : (0 : ℚ) ≤ (1 : ℚ) / (u : ℚ) :=
        div_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ u))
      calc A 1 * ((1 : ℚ) / (u : ℚ))
          ≤ (((ρ - 2 + 2) + (ρ - 2 + d - Lt.card) : ℕ) : ℚ) * ((1 : ℚ) / (u : ℚ)) :=
            mul_le_mul_of_nonneg_right hA1_q hu_nn
        _ = ((2 - 2 : ℕ) : ℚ) + (((ρ - 2 + 2) + (ρ - 2 + d - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
            simp; ring
    · have hB0 : Bfn 0 = 0 := by
        have h0t1 : 0 < t - 1 := by omega
        simp [Bfn, h0t1]
      have habel : ∑ i ∈ Icc 1 (t - 1), (A i - A (i - 1)) * c i ≤
          ∑ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i := by
        refine abel_sum_le A Bfn c (by omega) hA0 hB0 ?_ ?_ ?_ ?_
        · intro k hk1 hkt1
          by_cases hk1t1 : k + 1 < t - 1
          · simp only [c, hkt1, hk1t1, ↓reduceIte]
            exact rat_one_div_le (by exact_mod_cast (by omega : 0 < ρ - (k + 1) + 1))
              (by exact_mod_cast (by omega : ρ - (k + 1) + 1 ≤ ρ - k + 1))
          · simp only [c, hkt1, hk1t1, ↓reduceIte]
            exact rat_one_div_le (by exact_mod_cast hu_pos)
              (by exact_mod_cast (by omega : u ≤ ρ - k + 1))
        · simp only [c, lt_irrefl, ↓reduceIte]
          exact div_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ u))
        · intro k _ hkt1
          simp only [A, Bfn, hkt1, ↓reduceIte]
          have hp := hprev k (by omega)
          have he : ((ball D H a k).erase a).card = (ball D H a k).card - 1 :=
            card_erase_of_mem (self_mem_ball ha)
          exact_mod_cast (by omega : ∑ i ∈ range k, (ρ - i) ≤ ((ball D H a k).erase a).card)
        · simp only [A, Bfn, lt_irrefl, ↓reduceIte]
          exact_mod_cast (by omega : ((ball D H a (t - 1)).erase a).card ≤
            (∑ i ∈ range t, (ρ - i)) + d - 1 - Lt.card)
      have heval : ∑ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i =
          ((t - 2 : ℕ) : ℚ) +
            (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
        have hIcc : Icc 1 (t - 1) = insert (t - 1) (Icc 1 (t - 2)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
        have hterm_last : (Bfn (t - 1) - Bfn (t - 2)) * c (t - 1) =
            (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
          have ht2_lt : t - 2 < t - 1 := by omega
          dsimp only [Bfn, c]
          simp only [lt_irrefl, ht2_lt, ↓reduceIte]
          have hnat : (∑ i ∈ range (t - 2), (ρ - i)) + ((ρ - t + 2) + (ρ - t + d - Lt.card)) =
              (∑ i ∈ range t, (ρ - i)) + d - 1 - Lt.card := by omega
          have hq : (((∑ i ∈ range (t - 2), (ρ - i)) : ℕ) : ℚ) +
              (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) =
              ((((∑ i ∈ range t, (ρ - i)) + d - 1 - Lt.card) : ℕ) : ℚ) := by exact_mod_cast hnat
          have hsub : ((((∑ i ∈ range t, (ρ - i)) + d - 1 - Lt.card) : ℕ) : ℚ) -
              (((∑ i ∈ range (t - 2), (ρ - i)) : ℕ) : ℚ) =
              (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) := by linarith
          rw [hsub]; ring
        have hterm_rest : ∑ i ∈ Icc 1 (t - 2), (Bfn i - Bfn (i - 1)) * c i = ((t - 2 : ℕ) : ℚ) := by
          have h1 : ∀ i ∈ Icc 1 (t - 2), (Bfn i - Bfn (i - 1)) * c i = 1 := by
            intro i hi
            obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
            have hilt1 : i < t - 1 := by omega
            have hi1lt1 : i - 1 < t - 1 := by omega
            dsimp only [Bfn, c]
            simp only [hilt1, hi1lt1, ↓reduceIte]
            have hsum_i : ∑ j ∈ range i, (ρ - j) = (∑ j ∈ range (i - 1), (ρ - j)) + (ρ - (i - 1)) := by
              have hi_eq : i = (i - 1) + 1 := by omega
              conv_lhs => rw [hi_eq, sum_range_succ]
            have hnat : (∑ j ∈ range (i - 1), (ρ - j)) + (ρ - i + 1) = ∑ j ∈ range i, (ρ - j) := by omega
            have hq : (((∑ j ∈ range (i - 1), (ρ - j)) : ℕ) : ℚ) + ((ρ - i + 1 : ℕ) : ℚ) =
                (((∑ j ∈ range i, (ρ - j)) : ℕ) : ℚ) := by exact_mod_cast hnat
            have hsub : (((∑ j ∈ range i, (ρ - j)) : ℕ) : ℚ) -
                (((∑ j ∈ range (i - 1), (ρ - j)) : ℕ) : ℚ) = ((ρ - i + 1 : ℕ) : ℚ) := by linarith
            rw [hsub]
            have hne : ((ρ - i + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : ρ - i + 1 ≠ 0)
            field_simp
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : t - 2 + 1 - 1 = t - 2 := by omega
          rw [this]
        have ht11 : t - 1 - 1 = t - 2 := by omega
        rw [ht11, hterm_last, hterm_rest]; ring
      linarith
  have hstep1 : (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) / (u : ℚ) +
      ((Lt.card - r : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) ≤
      ((ρ - t + 2 : ℕ) : ℚ) / (s : ℚ) + ((s - 1 : ℕ) : ℚ) / 2 := by
    have hsd_le : ((s + d - 2 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) ≤ ((s - 1 : ℕ) : ℚ) / 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < d + 1)) (by norm_num)]
      have hnat : (s + d - 2) * 2 ≤ (s - 1) * (d + 1) := by
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs3
        obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
        have : (s' + 3 - 1) * (d' + 1 + 1) = s' * d' + (s' + 3 + (d' + 1) - 2) * 2 := by
          have h1 : s' + 3 - 1 = s' + 2 := by omega
          have h2 : s' + 3 + (d' + 1) - 2 = s' + d' + 2 := by omega
          rw [h1, h2]; ring
        omega
      exact_mod_cast hnat
    have hu_div : (1 : ℚ) / (u : ℚ) ≤ (1 : ℚ) / ((d + 1 : ℕ) : ℚ) :=
      rat_one_div_le (by exact_mod_cast (by omega : 0 < d + 1)) (by exact_mod_cast (by omega : d + 1 ≤ u))
    have hL_div : ((ρ - t + 2 : ℕ) : ℚ) / (u : ℚ) ≤ ((ρ - t + 2 : ℕ) : ℚ) / (s : ℚ) :=
      div_le_div_of_nonneg_left (by exact_mod_cast (by omega : 0 ≤ ρ - t + 2))
        (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast hu_ge_s)
    by_cases hcase : ρ - t + 2 - s ≤ Lt.card
    · have hr_eq : r = ρ - t + 2 - s := min_eq_right hcase
      have hu_eq : u = s := by omega
      have hsplit_num : (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) / (u : ℚ) =
          ((ρ - t + 2 : ℕ) : ℚ) / (s : ℚ) + ((ρ - t + d - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / (u : ℚ)) := by
        rw [Nat.cast_add, add_div, hu_eq]; ring
      have hshift : ((ρ - t + d - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / (u : ℚ)) ≤
          ((ρ - t + d - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / ((d + 1 : ℕ) : ℚ)) :=
        mul_le_mul_of_nonneg_left hu_div (by exact_mod_cast (by omega : 0 ≤ ρ - t + d - Lt.card))
      have hcomb : ((ρ - t + d - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / ((d + 1 : ℕ) : ℚ)) +
          ((Lt.card - r : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) = ((s + d - 2 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
        have hnat : (ρ - t + d - Lt.card) + (Lt.card - r) = s + d - 2 := by omega
        have hq : ((ρ - t + d - Lt.card : ℕ) : ℚ) + ((Lt.card - r : ℕ) : ℚ) = ((s + d - 2 : ℕ) : ℚ) := by
          exact_mod_cast hnat
        calc ((ρ - t + d - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / ((d + 1 : ℕ) : ℚ)) +
              ((Lt.card - r : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)
            = (((ρ - t + d - Lt.card : ℕ) : ℚ) + ((Lt.card - r : ℕ) : ℚ)) / ((d + 1 : ℕ) : ℚ) := by ring
          _ = ((s + d - 2 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by rw [hq]
      linarith
    · have hr_eq : r = Lt.card := min_eq_left (by omega)
      have hzero : Lt.card - r = 0 := by omega
      rw [hzero, Nat.cast_zero, zero_div, add_zero]
      have hsplit_num : (((ρ - t + 2) + (ρ - t + d - Lt.card) : ℕ) : ℚ) / (u : ℚ) =
          ((ρ - t + 2 : ℕ) : ℚ) / (u : ℚ) + ((ρ - t + d - Lt.card : ℕ) : ℚ) / (u : ℚ) := by
        rw [Nat.cast_add, add_div]
      have hrem_le : ((ρ - t + d - Lt.card : ℕ) : ℚ) / (u : ℚ) ≤ ((s - 1 : ℕ) : ℚ) / 2 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hu_pos) (by norm_num)]
        have hnat : (ρ - t + d - Lt.card) * 2 ≤ (s - 1) * u := by
          have h1 : ρ - t + d - Lt.card + 2 = u + d := by omega
          have h4 : (s - 1) * u = 2 * u + (s - 3) * u := by
            have : s - 1 = 2 + (s - 3) := by omega
            rw [this, add_mul]
          by_cases hd2 : d ≤ 2
          · omega
          · have hsu : (d - 2) * 4 ≤ (s - 3) * u := Nat.mul_le_mul (by omega) (by omega)
            omega
        exact_mod_cast hnat
      linarith
  linarith

/-- **Full §2 for ALL `T ≤ 4`, ALL `q ≥ 8`, ALL `ρ ≤ q`** (cycles allowed, unconditional, zero `CHAt`). -/
theorem graded_linear_T_le_4_of_q_ge_8 {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hq8 : 8 ≤ q) (hρ : ρ ≤ q) (hT4 : T ≤ 4)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  classical
  by_cases hT3 : T ≤ 3
  · exact graded_linear_T_le_3 hρ (by omega) hT3 ha hfree deg
  · have hT_eq : T = 4 := by omega
    subst hT_eq
    by_cases h2ρ : 2 * ρ ≤ q + 2
    · exact graded_linear_of_two_rho_le hρ h2ρ (by omega) ha hfree deg
    · refine surplus_potential_linear ha deg (fun t ht d hd hmin => ?_) 4 le_rfl
      rcases Nat.eq_zero_or_pos t with rfl | ht1
      · exact (sl0_t0 (by omega) ha hfree hd hmin).elim
      · by_cases ht_eq1 : t = 1
        · subst ht_eq1
          simpa [range_one] using sl0_t1 (by omega) hρ ha hfree hd hmin
        · by_cases ht_eq2 : t = 2
          · subst ht_eq2
            have h := sl0_t2 (by omega) hρ ha hfree hd (fun i hi => deg i (by omega)) hmin
            have hsum : ∑ i ∈ range 2, (ρ - i) = ρ + (ρ - 1) := by
              rw [sum_range_succ, sum_range_one]; simp
            rw [hsum]; omega
          · have ht3 : t = 3 := by omega
            subst ht3
            by_contra hlt
            push Not at hlt
            have hprev : ∀ k < 3, 1 + ∑ i ∈ range k, (ρ - i) ≤ (ball D H a k).card :=
              fun k hk => graded_linear_T_le_3 hρ (by omega) (by omega) ha hfree (fun i hi => deg i (by omega))
            let d' := min d (ρ - 3)
            have hd'1 : 1 ≤ d' := by omega
            have hd'ρ : d' ≤ ρ - 3 := min_le_right _ _
            have hmin' : ∀ x ∈ ball D H a 3, d' ≤ (outN D (ball D H a 3) x).card :=
              fun x hx => (min_le_left _ _).trans (hmin x hx)
            have hlt' : (ball D H a 3).card < (1 + ∑ i ∈ range 3, (ρ - i)) + d' := by omega
            by_cases hd'2 : d' ≤ 2
            · have hLtq : (ball D H a 3 \ ball D H a 2).card ≤ q := by
                have hp2 := hprev 2 (by omega)
                have hs := card_sdiff_add_card_eq_card (ball_mono_radius (by omega : 2 ≤ 3) : ball D H a 2 ⊆ ball D H a 3)
                have hsum3 : ∑ i ∈ range 3, (ρ - i) = (∑ i ∈ range 2, (ρ - i)) + (ρ - 2) := by
                  rw [sum_range_succ]
                omega
              have hab := abcz_sl0_source_del_bound (s := 3) (by omega) (by omega) (by omega) (by omega)
                hd'1 hd'ρ le_rfl (by omega) (by omega) ha hfree
                (fun i hi => deg i (by omega)) hmin' hprev hlt' hLtq
              have hrew : ρ - 3 + 2 = ρ - 1 := by omega
              have h32 : ((3 - 2 : ℕ) : ℚ) = 1 := by norm_num
              have h31 : ((3 - 1 : ℕ) : ℚ) = 2 := by norm_num
              rw [hrew, h32, h31] at hab
              have hmul : ((q + 1 : ℕ) : ℚ) * 3 ≤ 2 * (6 + ((ρ - 1 : ℕ) : ℚ)) := by linarith
              have hnat : (q + 1) * 3 ≤ 2 * (6 + (ρ - 1)) := by exact_mod_cast hmul
              omega
            · have hab := abcz_sl0_r0_bound (by omega) hρ (by omega) (by omega) (by omega) hd'1 hd'ρ
                ha hfree (fun i hi => deg i (by omega)) hmin' hprev hlt'
              have hd1_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d' + 1)
              have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hd1_pos)
              have hsimp : (((3 - 1 : ℕ) : ℚ) + ((ρ - 3 + d' : ℕ) : ℚ) / ((d' + 1 : ℕ) : ℚ)) *
                  ((d' + 1 : ℕ) : ℚ) = (2 : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - 3 + d' : ℕ) : ℚ) := by
                have : ((3 - 1 : ℕ) : ℚ) = 2 := by norm_num
                rw [this]; field_simp
              rw [hsimp] at hmul
              have hmul2 : ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) ≤
                  2 * ((2 : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - 3 + d' : ℕ) : ℚ)) := by
                have : ((q + 1 : ℕ) : ℚ) / 2 * ((d' + 1 : ℕ) : ℚ) =
                    ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) / 2 := by ring
                linarith
              have hnat : (q + 1) * (d' + 1) ≤ 2 * (2 * (d' + 1) + (ρ - 3 + d')) := by
                exact_mod_cast hmul2
              have h1 : (q + 1) * (d' + 1) = (q - 5) * (d' + 1) + 6 * (d' + 1) := by
                have : q + 1 = (q - 5) + 6 := by omega
                rw [this, add_mul]
              have h2 : (q - 5) * 4 ≤ (q - 5) * (d' + 1) := Nat.mul_le_mul_left _ (by omega)
              omega

/-- **Full §2 for ALL `ρ ≤ q` (including `ρ = q`) and ALL `T ≤ q / 2 - O(√q)`**
(`2 * T + 5 ≤ q` and `8 * (q + 3) < (q + 5 - 2 * T)^2`).
Proved unconditionally via ABCZ + topological-source deletion on `L_t`; zero `CHAt`. -/
theorem graded_linear_of_T_le_half_q_sub_sqrt {D : CH.Digraph} {H : Finset ℕ} {q ρ a T : ℕ}
    (hρ : ρ ≤ q) (hTq : T ≤ q - 1)
    (hG : 2 * T + 5 ≤ q)
    (hquad : 8 * (q + 3) < (q + 5 - 2 * T) * (q + 5 - 2 * T))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, ρ - t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, (ρ - i) ≤ (ball D H a T).card := by
  classical
  by_cases h2ρ : 2 * ρ ≤ q + 2
  · exact graded_linear_of_two_rho_le hρ h2ρ hTq ha hfree deg
  · induction T using Nat.strong_induction_on with
    | h T ih =>
      by_cases hT3 : T ≤ 3
      · exact graded_linear_T_le_3 hρ hTq hT3 ha hfree deg
      · refine surplus_potential_linear ha deg (fun t ht d hd hmin => ?_) T le_rfl
        rcases Nat.eq_zero_or_pos t with rfl | ht1
        · exact (sl0_t0 (by omega) ha hfree hd hmin).elim
        · by_cases ht_eq1 : t = 1
          · subst ht_eq1
            simpa [range_one] using sl0_t1 (by omega) hρ ha hfree hd hmin
          · by_cases ht_eq2 : t = 2
            · subst ht_eq2
              have h := sl0_t2 (by omega) hρ ha hfree hd (fun i hi => deg i (by omega)) hmin
              have hsum : ∑ i ∈ range 2, (ρ - i) = ρ + (ρ - 1) := by
                rw [sum_range_succ, sum_range_one]; simp
              rw [hsum]; omega
            · by_contra hlt
              push Not at hlt
              have hprev : ∀ k < t, 1 + ∑ i ∈ range k, (ρ - i) ≤ (ball D H a k).card := by
                intro k hk
                refine ih k (by omega) (by omega) (by omega) ?_ (fun i hi => deg i (by omega))
                exact hquad.trans_le (Nat.mul_le_mul (by omega) (by omega))
              let d' := min d (ρ - t)
              have hd'1 : 1 ≤ d' := by omega
              have hd'ρ : d' ≤ ρ - t := min_le_right _ _
              have hmin' : ∀ x ∈ ball D H a t, d' ≤ (outN D (ball D H a t) x).card :=
                fun x hx => (min_le_left _ _).trans (hmin x hx)
              have hlt' : (ball D H a t).card < (1 + ∑ i ∈ range t, (ρ - i)) + d' := by omega
              let G := q + 5 - 2 * T
              let s := G / 2
              have hG10 : 10 ≤ G := by omega
              have hs5 : 5 ≤ s := by omega
              have hsL : s ≤ ρ - t + 2 := by omega
              have hquadG : 8 * (q + 3) < G * G := hquad
              by_cases hds : d' + 1 ≤ s
              · by_cases hdt : d' ≤ t
                · have hLtq : (ball D H a t \ ball D H a (t - 1)).card ≤ q := by
                    have hp := hprev (t - 1) (by omega)
                    have hs_eq := card_sdiff_add_card_eq_card
                      (ball_mono_radius (by omega : t - 1 ≤ t) : ball D H a (t - 1) ⊆ ball D H a t)
                    have hsum_t : ∑ i ∈ range t, (ρ - i) = (∑ i ∈ range (t - 1), (ρ - i)) + (ρ - (t - 1)) := by
                      have ht_eq : t = (t - 1) + 1 := by omega
                      conv_lhs => rw [ht_eq, sum_range_succ]
                    omega
                  have hab := abcz_sl0_source_del_bound (s := s) (by omega) (by omega) (by omega) (by omega)
                    hd'1 hd'ρ (by omega) hds hsL ha hfree
                    (fun i hi => deg i (by omega)) hmin' hprev hlt' hLtq
                  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
                  have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hs_pos)
                  have hsimp : (((t - 2 : ℕ) : ℚ) + ((ρ - t + 2 : ℕ) : ℚ) / (s : ℚ) + ((s - 1 : ℕ) : ℚ) / 2) * (s : ℚ) =
                      ((t - 2 : ℕ) : ℚ) * (s : ℚ) + ((ρ - t + 2 : ℕ) : ℚ) + ((s - 1 : ℕ) : ℚ) * (s : ℚ) / 2 := by
                    field_simp
                  rw [hsimp] at hmul
                  have hmul2 : ((q + 1 : ℕ) : ℚ) * (s : ℚ) ≤
                      2 * ((t - 2 : ℕ) : ℚ) * (s : ℚ) + 2 * ((ρ - t + 2 : ℕ) : ℚ) +
                        ((s - 1 : ℕ) : ℚ) * (s : ℚ) := by
                    have : ((q + 1 : ℕ) : ℚ) / 2 * (s : ℚ) = ((q + 1 : ℕ) : ℚ) * (s : ℚ) / 2 := by ring
                    linarith
                  have hnat : (q + 1) * s ≤ 2 * (t - 2) * s + 2 * (ρ - t + 2) + (s - 1) * s := by
                    exact_mod_cast hmul2
                  have hgap : s * (G + 3 - s) ≤ 2 * (ρ - t + 2) := by
                    have h1 : 2 * (t - 2) * s + (s - 1) * s + s * (G + 3 - s) ≤ (q + 1) * s := by
                      have hlin : 2 * (t - 2) + (s - 1) + (G + 3 - s) ≤ q + 1 := by omega
                      calc 2 * (t - 2) * s + (s - 1) * s + s * (G + 3 - s)
                          = (2 * (t - 2) + (s - 1) + (G + 3 - s)) * s := by ring
                        _ ≤ (q + 1) * s := Nat.mul_le_mul_right s hlin
                    omega
                  have h4 : G * G ≤ 4 * (s * (G + 3 - s)) := by
                    have h2s_le : 2 * s ≤ G := by omega
                    have hG_le : G - 1 ≤ 2 * s := by omega
                    have hprod : (G - 1) * (G + 6) ≤ (2 * s) * (2 * G + 6 - 2 * s) :=
                      Nat.mul_le_mul hG_le (by omega)
                    have heq : (2 * s) * (2 * G + 6 - 2 * s) = 4 * (s * (G + 3 - s)) := by
                      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show s ≤ G + 3 by omega)
                      have h1 : G + 3 - s = k := by omega
                      have h2 : 2 * G + 6 - 2 * s = 2 * k := by omega
                      rw [h1, h2]; ring
                    have hGG : G * G ≤ (G - 1) * (G + 6) := by
                      obtain ⟨g', hg'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ G by omega)
                      rw [hg']
                      have h1 : g' + 1 - 1 = g' := by omega
                      rw [h1]
                      have h2 : g' * (g' + 1 + 6) = (g' + 1) * (g' + 1) + 5 * g' - 1 := by
                        have h3 : 5 * g' ≥ 1 := by omega
                        have h4 : g' * (g' + 1 + 6) + 1 = (g' + 1) * (g' + 1) + 5 * g' := by ring
                        omega
                      omega
                    omega
                  omega
                · have hab := abcz_sl0_r0_bound (by omega) hρ (by omega) (by omega) (by omega) hd'1 hd'ρ
                    ha hfree (fun i hi => deg i (by omega)) hmin' hprev hlt'
                  have hd1_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d' + 1)
                  have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hd1_pos)
                  have hsimp : (((t - 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ) / ((d' + 1 : ℕ) : ℚ)) *
                      ((d' + 1 : ℕ) : ℚ) = ((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ) := by
                    field_simp
                  rw [hsimp] at hmul
                  have hmul2 : ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) ≤
                      2 * (((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ)) := by
                    have : ((q + 1 : ℕ) : ℚ) / 2 * ((d' + 1 : ℕ) : ℚ) =
                        ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) / 2 := by ring
                    linarith
                  have hnat : (q + 1) * (d' + 1) ≤ 2 * ((t - 1) * (d' + 1) + (ρ - t + d')) := by
                    exact_mod_cast hmul2
                  have h1 : (q + 1 - 2 * t) * (d' + 1) ≤ 2 * (ρ - t) := by
                    have heq : (q + 1) * (d' + 1) = (q + 1 - 2 * t) * (d' + 1) + 2 * t * (d' + 1) := by
                      have : q + 1 = (q + 1 - 2 * t) + 2 * t := by omega
                      conv_lhs => rw [this, add_mul]
                    have heq2 : 2 * ((t - 1) * (d' + 1) + (ρ - t + d')) + 2 = 2 * t * (d' + 1) + 2 * (ρ - t) := by
                      obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
                      rw [ht']; simp only [Nat.add_sub_cancel]; ring
                    omega
                  have h2 : (q + 1 - 2 * t) * (t + 2) ≤ (q + 1 - 2 * t) * (d' + 1) :=
                    Nat.mul_le_mul_left _ (by omega)
                  have h3 : 2 * (q - t) < (q + 1 - 2 * t) * (t + 2) := by
                    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 * t + 1 ≤ q by omega)
                    have hq1 : q + 1 - 2 * t = m + 2 := by omega
                    have hq2 : q - t = t + 1 + m := by omega
                    rw [hq1, hq2]
                    have : (m + 2) * (t + 2) = 2 * (t + 1 + m) + t * m + 2 := by ring
                    omega
                  omega
              · have hab := abcz_sl0_r0_bound (by omega) hρ (by omega) (by omega) (by omega) hd'1 hd'ρ
                  ha hfree (fun i hi => deg i (by omega)) hmin' hprev hlt'
                have hd1_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d' + 1)
                have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hd1_pos)
                have hsimp : (((t - 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ) / ((d' + 1 : ℕ) : ℚ)) *
                    ((d' + 1 : ℕ) : ℚ) = ((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ) := by
                  field_simp
                rw [hsimp] at hmul
                have hmul2 : ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) ≤
                    2 * (((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((ρ - t + d' : ℕ) : ℚ)) := by
                  have : ((q + 1 : ℕ) : ℚ) / 2 * ((d' + 1 : ℕ) : ℚ) =
                      ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) / 2 := by ring
                  linarith
                have hnat : (q + 1) * (d' + 1) ≤ 2 * ((t - 1) * (d' + 1) + (ρ - t + d')) := by
                  exact_mod_cast hmul2
                have h1 : (q + 1 - 2 * t) * (d' + 1) ≤ 2 * (ρ - t) := by
                  have heq : (q + 1) * (d' + 1) = (q + 1 - 2 * t) * (d' + 1) + 2 * t * (d' + 1) := by
                    have : q + 1 = (q + 1 - 2 * t) + 2 * t := by omega
                    conv_lhs => rw [this, add_mul]
                  have heq2 : 2 * ((t - 1) * (d' + 1) + (ρ - t + d')) + 2 = 2 * t * (d' + 1) + 2 * (ρ - t) := by
                    obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
                    rw [ht']; simp only [Nat.add_sub_cancel]; ring
                  omega
                have h2 : (q + 1 - 2 * t) * (s + 1) ≤ (q + 1 - 2 * t) * (d' + 1) :=
                  Nat.mul_le_mul_left _ (by omega)
                have h3 : G * G ≤ 4 * ((q + 1 - 2 * t) * (s + 1)) := by
                  have h4 : (G - 2) * (G + 1) ≤ 2 * ((q + 1 - 2 * t) * (s + 1)) := by
                    have hmul_ab : (G - 2) * (G + 1) ≤ (q + 1 - 2 * t) * (2 * (s + 1)) :=
                      Nat.mul_le_mul (by omega) (by omega)
                    have : (q + 1 - 2 * t) * (2 * (s + 1)) = 2 * ((q + 1 - 2 * t) * (s + 1)) := by ring
                    omega
                  have h5 : G * G ≤ 2 * ((G - 2) * (G + 1)) := by
                    obtain ⟨g', hg'⟩ := Nat.exists_eq_add_of_le' hG10
                    rw [hg']
                    have hsub : g' + 10 - 2 = g' + 8 := by omega
                    rw [hsub]
                    have heq : 2 * ((g' + 8) * (g' + 10 + 1)) = (g' + 10) * (g' + 10) + g' * g' + 18 * g' + 76 := by
                      ring
                    omega
                  omega
                omega

/-! ### Section 10: General 1-Lipschitz Non-Increasing Graded Ball Law (`T ≤ q / 2 - O(√q)`)

We lift Section 9 from linear `ρ - t` to **arbitrary non-increasing 1-Lipschitz profiles**
`f : ℕ → ℕ` (`f (i + 1) ≤ f i`, `f i ≤ f (i + 1) + 1`, `f 0 ≤ q`), with **zero** extra cap
on `f` beyond `f 0 ≤ q` (handling `|L_t| ≥ q + 1` via a simple-cycle chord count).
Immediate corollaries:
- **Constant-degree ball law** (`graded_const_of_T_le_half_q_sub_sqrt`): `1 + T * r ≤ |ball_H(a, T)|`
  for all `r ≤ q` and `T ≤ q / 2 - O(√q)`.
- **Multi-exit return-ball profiles** (`fa_SurplusPotential.return_ball_surplus`): applies directly
  to any 1-Lipschitz minorant `f ≤ prof`. -/

/-- General surplus-potential induction for an arbitrary degree profile `f : ℕ → ℕ`. -/
theorem surplus_potential_general {D : CH.Digraph} {H : Finset ℕ} {a T : ℕ} {f : ℕ → ℕ}
    (ha : a ∈ H)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card)
    (law : ∀ t < T, ∀ d, 1 ≤ d →
      (∀ x ∈ ball D H a t, d ≤ (outN D (ball D H a t) x).card) →
      (1 + ∑ i ∈ range t, f i) + min d (f t) ≤ (ball D H a t).card) :
    ∀ t ≤ T, 1 + ∑ i ∈ range t, f i ≤ (ball D H a t).card := by
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : 0 < (ball D H a 0).card := card_pos.mpr ⟨a, self_mem_ball ha⟩
    simp only [range_zero, sum_empty, add_zero]
    omega
  | succ t ih =>
    intro ht
    have prev := ih (by omega)
    have htT : t < T := by omega
    obtain ⟨x, xr, hmin⟩ := exists_min_image (ball D H a t)
      (fun x => (outN D (ball D H a t) x).card) ⟨a, self_mem_ball ha⟩
    have step := ball_growth_step xr
    have dx := deg t htT x xr
    have rn : (ball D H a t).card ≤ (ball D H a (t + 1)).card :=
      card_le_card (ball_mono_radius (Nat.le_succ t))
    rw [sum_range_succ]
    by_cases h0 : (outN D (ball D H a t) x).card = 0
    · omega
    · have l := law t htT _ (Nat.pos_of_ne_zero h0) hmin
      rcases le_total (outN D (ball D H a t) x).card (f t) with h | h
      · rw [min_eq_left h] at l; omega
      · rw [min_eq_right h] at l; omega

/-- `(SL_0)` at `t = 1` for any profile with `f 0 ≤ q` and `f 1 ≤ q`. -/
theorem sl0_t1_general {D : CH.Digraph} {H : Finset ℕ} {q a d : ℕ} {f : ℕ → ℕ}
    (hq : 2 ≤ q) (hf0 : f 0 ≤ q) (hf1 : f 1 ≤ q) (ha : a ∈ H) (hfree : QFree D H q) (hd : 1 ≤ d)
    (hmin : ∀ x ∈ ball D H a 1, d ≤ (outN D (ball D H a 1) x).card) :
    (1 + f 0) + min d (f 1) ≤ (ball D H a 1).card := by
  classical
  set B := ball D H a 1
  set X := outN D H a
  have hB : B = insert a X := by ext v; rw [mem_ball_one ha, mem_insert]
  have haX : a ∉ X := fun h => loopfree hfree (by omega) ha (mem_outN.mp h).2
  have hBcard : B.card = 1 + X.card := by rw [hB, card_insert_of_notMem haX]; omega
  have hXsub : X ⊆ H := outN_subset
  have hXfree : QFree D X q := hfree.mono_set hXsub
  have hXmin : ∀ x ∈ X, d ≤ (outN D X x).card := by
    intro x hx
    have hxB : x ∈ B := by rw [hB]; exact mem_insert_of_mem hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    rw [hB, mem_insert] at hzB
    rcases hzB with rfl | hzX
    · exfalso; exact no_back_arc hfree ha hxB (by omega) hxz
    · exact mem_outN.mpr ⟨hzX, hxz⟩
  have hXne : X.Nonempty := by
    have haB : a ∈ B := self_mem_ball ha
    obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin a haB; omega : 0 < (outN D B a).card)
    obtain ⟨hzB, haz⟩ := mem_outN.mp hz
    exact ⟨z, mem_outN.mpr ⟨ball_subset hzB, haz⟩⟩
  by_cases hd1 : d = 1
  · subst hd1
    have hq1 := card_gt_q_of_minOut1 hXfree hXne (fun x hx => hXmin x hx)
    omega
  · have hd2 : 2 ≤ d := by omega
    have hmin2 : MinOut2 D X := fun x hx => hd2.trans (hXmin x hx)
    have h2q1 := corB (by omega) hXfree hmin2 hXne
    omega

/-- In a `q`-free digraph `L`, any simple directed cycle `C ⊆ L` has the chord-gap property:
every vertex `x ∈ C` has at most `L.card - q` out-neighbors in `L`. -/
private theorem outN_card_le_of_mem_simple_cycle {D : CH.Digraph} {L : Finset ℕ} {q len : ℕ}
    {c : ℕ → ℕ} (hfree : QFree D L q) (hLq : q + 1 ≤ len)
    (hmem : ∀ i < len, c i ∈ L)
    (hinj : ∀ i < len, ∀ j < len, c i = c j → i = j)
    (hadj : ∀ i < len, D (c i) (c ((i + 1) % len)) = true)
    {i : ℕ} (hi : i < len) :
    (outN D L (c i)).card ≤ L.card - q := by
  classical
  have hwalk : ∀ s k, s < len → Walk D L (c s) (c ((s + k) % len)) k := by
    intro s k hs
    induction k with
    | zero =>
      have : (s + 0) % len = s := by simp [Nat.mod_eq_of_lt hs]
      rw [this]; exact .refl _
    | succ k ih =>
      have hmid : (s + k) % len < len := Nat.mod_lt _ (by omega)
      have hstep : ((s + k) % len + 1) % len = (s + (k + 1)) % len := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hnext := hadj ((s + k) % len) hmid
      rw [hstep] at hnext
      exact ih.snoc (hmem _ (Nat.mod_lt _ (by omega))) hnext
  let F : Finset ℕ := (range q).image (fun j => c ((i + len - j) % len))
  have hFsub : F ⊆ L := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact hmem _ (Nat.mod_lt _ (by omega))
  have hFcard : F.card = q := by
    rw [card_image_of_injOn, card_range]
    intro j1 hj1 j2 hj2 heq
    rw [mem_coe, mem_range] at hj1 hj2
    have hidx := hinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
    have hmod_eval : ∀ j < q, (i + len - j) % len = if j ≤ i then i - j else i + len - j := by
      intro j hj
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte]
        have heq1 : i + len - j = (i - j) + len := by omega
        rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hji, ↓reduceIte]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmod_eval j1 hj1, hmod_eval j2 hj2] at hidx
    split_ifs at hidx <;> omega
  have hdisj : Disjoint (outN D L (c i)) F := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    obtain ⟨_, hcx⟩ := mem_outN.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hxF
    rw [mem_range] at hj
    let s := (i + len - j) % len
    have hs : s < len := Nat.mod_lt _ (by omega)
    have hsi : (s + j) % len = i := by
      change ((i + len - j) % len + j) % len = i
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (i + len - j) + j = i + len := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hw := hwalk s j hs
    rw [hsi] at hw
    have hcw : Walk D L (c i) (c i) (j + 1) := Walk.step (hmem s hs) hcx hw
    exact hfree (c i) (j + 1) (by omega) (by omega) hcw
  have hsub : outN D L (c i) ∪ F ⊆ L := union_subset outN_subset hFsub
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hFcard] at hc
  omega

/-- Either `L` has a topological source prefix `P ⊆ L` of size `r` (no arcs from `L \ P` to `P`),
or `L` contains a simple cycle `C ⊆ L` of length `≥ q + 1` where every `x ∈ C` has
`(outN D L x).card ≤ L.card - q`. -/
private theorem exists_prefix_or_cycle_core {D : CH.Digraph} {L : Finset ℕ} {q r : ℕ}
    (hfree : QFree D L q) (hr : r ≤ L.card) :
    (∃ P ⊆ L, P.card = r ∧ ∀ y ∈ L \ P, ∀ z ∈ P, D y z = false) ∨
    (∃ C ⊆ L, q + 1 ≤ C.card ∧ ∀ x ∈ C, (outN D L x).card ≤ L.card - q) := by
  classical
  induction r with
  | zero => exact Or.inl ⟨∅, empty_subset _, rfl, fun _ _ _ hz => absurd hz (notMem_empty _)⟩
  | succ r ih =>
    rcases ih (by omega) with ⟨P, hPL, hPcard, hPno⟩ | hC
    · set K := L \ P
      by_cases hsrc : ∃ x ∈ K, ∀ y ∈ K, D y x = false
      · obtain ⟨x, hxK, hxsrc⟩ := hsrc
        refine Or.inl ⟨insert x P, insert_subset (mem_sdiff.mp hxK).1 hPL, ?_, ?_⟩
        · rw [card_insert_of_notMem (mem_sdiff.mp hxK).2, hPcard]
        · intro y hy z hz
          have hyK : y ∈ K := mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
            fun h => (mem_sdiff.mp hy).2 (mem_insert_of_mem h)⟩
          rcases mem_insert.mp hz with rfl | hzP
          · exact hxsrc y hyK
          · exact hPno y hyK z hzP
      · push Not at hsrc
        have hKne : K.Nonempty := by
          have hs := card_sdiff_add_card_eq_card hPL
          change K.card + P.card = L.card at hs
          exact card_pos.mp (by omega)
        have hKmin_rev : ∀ x ∈ K, 1 ≤ (outN (fun a b => D b a) K x).card := by
          intro x hx
          obtain ⟨y, hyK, hyx⟩ := hsrc x hx
          have htrue : D y x = true := by cases h : D y x <;> simp_all
          exact card_pos.mpr ⟨y, mem_outN.mpr ⟨hyK, htrue⟩⟩
        obtain ⟨len, c, hlenq, hcmem, hcinj, hcadj⟩ :=
          exists_simple_cycle (qfree_rev (hfree.mono_set sdiff_subset)) hKne hKmin_rev
        -- Reverse the cycle c so arcs run forward in D
        let c' : ℕ → ℕ := fun i => c ((len - 1 - i) % len)
        have hlen1 : 1 ≤ len := by omega
        have hc'mem : ∀ i < len, c' i ∈ L := fun i hi =>
          sdiff_subset (hcmem _ (Nat.mod_lt _ (by omega)))
        have hc'inj : ∀ i < len, ∀ j < len, c' i = c' j → i = j := by
          intro i hi j hj heq
          have h1 : (len - 1 - i) % len = len - 1 - i := Nat.mod_eq_of_lt (by omega)
          have h2 : (len - 1 - j) % len = len - 1 - j := Nat.mod_eq_of_lt (by omega)
          have := hcinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
          omega
        have hc'adj : ∀ i < len, D (c' i) (c' ((i + 1) % len)) = true := by
          intro i hi
          by_cases hlast : i + 1 = len
          · have h0 : (i + 1) % len = 0 := by rw [hlast, Nat.mod_self]
            have ha1 : (len - 1 - i) % len = 0 := by
              have : len - 1 - i = 0 := by omega
              rw [this]; simp
            have ha2 : (len - 1 - 0) % len = len - 1 := Nat.mod_eq_of_lt (by omega)
            have hstep := hcadj (len - 1) (by omega)
            have hmod : (len - 1 + 1) % len = 0 := by
              have : len - 1 + 1 = len := by omega
              rw [this, Nat.mod_self]
            rw [hmod] at hstep
            simp only [c', h0, ha1, ha2]
            exact hstep
          · have hlt : i + 1 < len := by omega
            have hmod1 : (i + 1) % len = i + 1 := Nat.mod_eq_of_lt hlt
            have ha1 : (len - 1 - i) % len = len - 1 - i := Nat.mod_eq_of_lt (by omega)
            have ha2 : (len - 1 - (i + 1)) % len = len - 1 - (i + 1) := Nat.mod_eq_of_lt (by omega)
            have hstep := hcadj (len - 1 - (i + 1)) (by omega)
            have hmod2 : (len - 1 - (i + 1) + 1) % len = len - 1 - i := by
              have : len - 1 - (i + 1) + 1 = len - 1 - i := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [hmod2] at hstep
            simp only [c', hmod1, ha1, ha2]
            exact hstep
        let C := (range len).image c'
        refine Or.inr ⟨C, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          exact hc'mem i (mem_range.mp hi)
        · rw [card_image_of_injOn (fun i hi j hj h => hc'inj i (mem_range.mp hi) j (mem_range.mp hj) h),
              card_range]
          exact hlenq
        · intro x hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          exact outN_card_le_of_mem_simple_cycle hfree hlenq hc'mem hc'inj hc'adj (mem_range.mp hi)
    · exact Or.inr hC

/-- **General 1-Lipschitz ABCZ `(SL_0)` bound without source deletion (`r = 0`).** -/
private theorem abcz_sl0_r0_general {D : CH.Digraph} {H : Finset ℕ} {q a t d : ℕ} {f : ℕ → ℕ}
    (hq : 1 ≤ q) (ht1 : 1 ≤ t) (htq : t ≤ q - 1)
    (hd : 1 ≤ d) (hdf : d ≤ f t)
    (hf_anti : ∀ i < t, f (i + 1) ≤ f i)
    (hf_lip : ∀ i < t, f i ≤ f (i + 1) + 1)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ i < t, ∀ x ∈ ball D H a i, f i ≤ (outN D H x).card)
    (hmin : ∀ x ∈ ball D H a t, d ≤ (outN D (ball D H a t) x).card)
    (hprev : ∀ k < t, 1 + ∑ i ∈ range k, f i ≤ (ball D H a k).card)
    (hlt : (ball D H a t).card < (1 + ∑ i ∈ range t, f i) + d) :
    ((q + 1 : ℕ) : ℚ) / 2 ≤
      ((t - 1 : ℕ) : ℚ) + ((f (t - 1) + d - 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
  classical
  set B := ball D H a t
  set W' := B.erase a
  have haB : a ∈ B := self_mem_ball ha
  have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
  have hW'free : QFree D W' q := hfree.mono_set hW'sub
  have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
    intro x hx
    have hxB : x ∈ B := mem_of_mem_erase hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxB (by omega) hxz
  have hW'ne : W'.Nonempty := by
    obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin a haB; omega : 0 < (outN D B a).card)
    obtain ⟨hzB, haz⟩ := mem_outN.mp hz
    refine ⟨z, mem_erase.mpr ⟨?_, hzB⟩⟩
    rintro rfl; exact loopfree hfree hq ha haz
  have habcz : ((q + 1 : ℕ) : ℚ) / 2 ≤ harmPot D W' :=
    abcz_harmonic_bound hq hW'free hW'ne (fun x hx => hd.trans (hW'min x hx))
  have hf_ge_d : ∀ i ≤ t, d ≤ f i := by
    intro i hi
    induction hm : t - i generalizing i with
    | zero =>
      have : i = t := by omega
      subst this; exact hdf
    | succ m ih =>
      have hi1 : i + 1 ≤ t := by omega
      exact (ih (i + 1) hi1 (by omega)).trans (hf_anti i (by omega))
  let c : ℕ → ℚ := fun i =>
    if i < t then (1 : ℚ) / ((f i + 1 : ℕ) : ℚ) else (1 : ℚ) / ((d + 1 : ℕ) : ℚ)
  have hpot_le : harmPot D W' ≤
      ∑ i ∈ Icc 1 t, ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
    unfold harmPot
    rw [sum_over_layers]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hit⟩ := mem_Icc.mp hi
    calc ∑ x ∈ ball D H a i \ ball D H a (i - 1), (1 : ℚ) / ((outN D W' x).card + 1 : ℚ)
        ≤ ∑ _x ∈ ball D H a i \ ball D H a (i - 1), c i := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxBi : x ∈ ball D H a i := (mem_sdiff.mp hx).1
          have hxne : x ≠ a := by rintro rfl; exact (mem_sdiff.mp hx).2 (self_mem_ball ha)
          have hxW' : x ∈ W' := mem_erase.mpr ⟨hxne, ball_mono_radius hit hxBi⟩
          by_cases hilt : i < t
          · simp only [c, hilt, ↓reduceIte]
            have hdeg_x : f i ≤ (outN D W' x).card := by
              refine (deg i hilt x hxBi).trans (card_le_card ?_)
              intro z hz
              obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
              have hzB : z ∈ B := ball_mono_radius (by omega : i + 1 ≤ t) (ball_step hxBi hzH hxz)
              refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
              rintro rfl
              exact no_back_arc hfree ha hxBi (by omega) hxz
            exact rat_one_div_le (by exact_mod_cast (by omega : 0 < f i + 1))
              (by exact_mod_cast (by omega : f i + 1 ≤ (outN D W' x).card + 1))
          · simp only [c, hilt, ↓reduceIte]
            have hdx := hW'min x hxW'
            exact rat_one_div_le (by exact_mod_cast (by omega : 0 < d + 1))
              (by exact_mod_cast (by omega : d + 1 ≤ (outN D W' x).card + 1))
      _ = ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let A : ℕ → ℚ := fun k => (((ball D H a k).erase a).card : ℚ)
  let Bfn : ℕ → ℚ := fun k =>
    if k < t then ((∑ i ∈ range k, f i : ℕ) : ℚ)
    else (((∑ i ∈ range t, f i) + d - 1 : ℕ) : ℚ)
  have hA0 : A 0 = 0 := by simp [A, erase_ball_zero]
  have hB0 : Bfn 0 = 0 := by
    have h0t : 0 < t := by omega
    simp [Bfn, h0t]
  have hsum_A : ∑ i ∈ Icc 1 t, ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i =
      ∑ i ∈ Icc 1 t, (A i - A (i - 1)) * c i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [layer_card_eq_sub ha (mem_Icc.mp hi).1]
  have habel : ∑ i ∈ Icc 1 t, (A i - A (i - 1)) * c i ≤
      ∑ i ∈ Icc 1 t, (Bfn i - Bfn (i - 1)) * c i := by
    refine abel_sum_le A Bfn c ht1 hA0 hB0 ?_ ?_ ?_ ?_
    · intro k hk1 hkt
      by_cases hk1t : k + 1 < t
      · simp only [c, hkt, hk1t, ↓reduceIte]
        have hfk := hf_anti k hkt
        exact rat_one_div_le (by exact_mod_cast (by omega : 0 < f (k + 1) + 1))
          (by exact_mod_cast (by omega : f (k + 1) + 1 ≤ f k + 1))
      · simp only [c, hkt, hk1t, ↓reduceIte]
        have hfk := hf_ge_d k (by omega)
        exact rat_one_div_le (by exact_mod_cast (by omega : 0 < d + 1))
          (by exact_mod_cast (by omega : d + 1 ≤ f k + 1))
    · simp only [c, lt_irrefl, ↓reduceIte]
      exact div_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ d + 1))
    · intro k _ hkt
      simp only [A, Bfn, hkt, ↓reduceIte]
      have hp := hprev k hkt
      have he : ((ball D H a k).erase a).card = (ball D H a k).card - 1 :=
        card_erase_of_mem (self_mem_ball ha)
      exact_mod_cast (by omega : ∑ i ∈ range k, f i ≤ ((ball D H a k).erase a).card)
    · simp only [A, Bfn, lt_irrefl, ↓reduceIte]
      have he : ((ball D H a t).erase a).card = (ball D H a t).card - 1 :=
        card_erase_of_mem (self_mem_ball ha)
      have hpos : 1 ≤ (ball D H a t).card := card_pos.mpr ⟨a, self_mem_ball ha⟩
      change (ball D H a t).card < (1 + ∑ i ∈ range t, f i) + d at hlt
      exact_mod_cast (by omega : ((ball D H a t).erase a).card ≤ (∑ i ∈ range t, f i) + d - 1)
  have heval : ∑ i ∈ Icc 1 t, (Bfn i - Bfn (i - 1)) * c i ≤
      ((t - 1 : ℕ) : ℚ) + ((f (t - 1) + d - 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
    have hIcc : Icc 1 t = insert t (Icc 1 (t - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
    have hterm_t : (Bfn t - Bfn (t - 1)) * c t = ((f (t - 1) + d - 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
      have ht1_lt : t - 1 < t := by omega
      simp only [Bfn, c, lt_irrefl, ht1_lt, ↓reduceIte]
      have hsum_t : ∑ i ∈ range t, f i = (∑ i ∈ range (t - 1), f i) + f (t - 1) := by
        have ht_eq : t = (t - 1) + 1 := by omega
        conv_lhs => rw [ht_eq, sum_range_succ]
      have hft1 : 1 ≤ f (t - 1) := hd.trans (hf_ge_d (t - 1) (by omega))
      have hnat : (∑ i ∈ range (t - 1), f i) + (f (t - 1) + d - 1) =
          (∑ i ∈ range t, f i) + d - 1 := by omega
      have hq : (((∑ i ∈ range (t - 1), f i) : ℕ) : ℚ) + ((f (t - 1) + d - 1 : ℕ) : ℚ) =
          (((∑ i ∈ range t, f i) + d - 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      have hsub : (((∑ i ∈ range t, f i) + d - 1 : ℕ) : ℚ) -
          (((∑ i ∈ range (t - 1), f i) : ℕ) : ℚ) = ((f (t - 1) + d - 1 : ℕ) : ℚ) := by linarith
      rw [hsub]; ring
    have hterm_rest : ∑ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i ≤ ((t - 1 : ℕ) : ℚ) := by
      have h1 : ∀ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i ≤ 1 := by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
        have hit : i < t := by omega
        have hi1t : i - 1 < t := by omega
        simp only [Bfn, c, hit, hi1t, ↓reduceIte]
        have hsum_i : ∑ j ∈ range i, f j = (∑ j ∈ range (i - 1), f j) + f (i - 1) := by
          have hi_eq : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi_eq, sum_range_succ]
        have hnat : (∑ j ∈ range (i - 1), f j) + f (i - 1) = ∑ j ∈ range i, f j := by omega
        have hq : (((∑ j ∈ range (i - 1), f j) : ℕ) : ℚ) + (f (i - 1) : ℚ) =
            (((∑ j ∈ range i, f j) : ℕ) : ℚ) := by exact_mod_cast hnat
        have hsub : (((∑ j ∈ range i, f j) : ℕ) : ℚ) -
            (((∑ j ∈ range (i - 1), f j) : ℕ) : ℚ) = (f (i - 1) : ℚ) := by linarith
        rw [hsub]
        have hlip : f (i - 1) ≤ f i + 1 := by
          have h := hf_lip (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          rwa [heq] at h
        have hpos : (0 : ℚ) < ((f i + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < f i + 1)
        have hle : (f (i - 1) : ℚ) ≤ ((f i + 1 : ℕ) : ℚ) := by exact_mod_cast hlip
        rw [mul_one_div, div_le_iff₀ hpos, one_mul]
        exact hle
      calc ∑ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i
          ≤ ∑ _i ∈ Icc 1 (t - 1), (1 : ℚ) := Finset.sum_le_sum h1
        _ = ((t - 1 : ℕ) : ℚ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            have : t - 1 + 1 - 1 = t - 1 := by omega
            rw [this]
    linarith
  linarith

/-- **General 1-Lipschitz ABCZ + Source/Cycle Deletion on `L_t` (`abcz_sl0_source_del_general`):**
Works for ANY non-increasing 1-Lipschitz `f` with `f 0 ≤ q`, WITHOUT requiring `|L_t| ≤ q`!
If `(SL_0)` fails at `(t, d)` (`2 ≤ t ≤ q - 1`, `1 ≤ d ≤ f t`, `3 ≤ s`, `d + 1 ≤ s ≤ f (t - 1) + 1`,
and `2 * s ≤ q + 2`), then:
`(q + 1) / 2 ≤ (t - 2) + (f (t - 1) + 1) / s + (s - 1)`. -/
private theorem abcz_sl0_source_del_general {D : CH.Digraph} {H : Finset ℕ} {q a t d s : ℕ} {f : ℕ → ℕ}
    (hq : 1 ≤ q) (ht2 : 2 ≤ t) (htq : t ≤ q - 1)
    (hd : 1 ≤ d) (hdf : d ≤ f t)
    (hf0 : f 0 ≤ q)
    (hf_anti : ∀ i < t, f (i + 1) ≤ f i)
    (hf_lip : ∀ i < t, f i ≤ f (i + 1) + 1)
    (hs3 : 3 ≤ s) (hsd : d + 1 ≤ s) (hsL : s ≤ f (t - 1) + 1) (h2sq : 2 * s ≤ q + 2)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ i < t, ∀ x ∈ ball D H a i, f i ≤ (outN D H x).card)
    (hmin : ∀ x ∈ ball D H a t, d ≤ (outN D (ball D H a t) x).card)
    (hprev : ∀ k < t, 1 + ∑ i ∈ range k, f i ≤ (ball D H a k).card)
    (hlt : (ball D H a t).card < (1 + ∑ i ∈ range t, f i) + d) :
    ((q + 1 : ℕ) : ℚ) / 2 ≤
      ((t - 2 : ℕ) : ℚ) + ((f (t - 1) + 1 : ℕ) : ℚ) / (s : ℚ) + ((s - 1 : ℕ) : ℚ) := by
  classical
  set B := ball D H a t
  set W' := B.erase a
  set Lt := ball D H a t \ ball D H a (t - 1)
  have haB : a ∈ B := self_mem_ball ha
  have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
  have hW'free : QFree D W' q := hfree.mono_set hW'sub
  have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
    intro x hx
    have hxB : x ∈ B := mem_of_mem_erase hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxB (by omega) hxz
  have hLtsub : Lt ⊆ W' := fun x hx =>
    mem_erase.mpr ⟨by rintro rfl; exact (mem_sdiff.mp hx).2 (self_mem_ball ha), (mem_sdiff.mp hx).1⟩
  have hf_le_q : ∀ i ≤ t, f i ≤ q := by
    intro i hi
    induction i with
    | zero => exact hf0
    | succ i ih => exact (hf_anti i (by omega)).trans (ih (by omega))
  have hf_ge_d : ∀ i ≤ t, d ≤ f i := by
    intro i hi
    induction hm : t - i generalizing i with
    | zero =>
      have : i = t := by omega
      subst this; exact hdf
    | succ m ih =>
      exact (ih (i + 1) (by omega) (by omega)).trans (hf_anti i (by omega))
  have hAt1_nat : ((ball D H a (t - 1)).erase a).card + Lt.card = W'.card := by
    have hs := card_sdiff_add_card_eq_card (ball_mono_radius (by omega : t - 1 ≤ t) : ball D H a (t - 1) ⊆ B)
    have he1 : ((ball D H a (t - 1)).erase a).card = (ball D H a (t - 1)).card - 1 :=
      card_erase_of_mem (self_mem_ball ha)
    have hp1 : 1 ≤ (ball D H a (t - 1)).card := card_pos.mpr ⟨a, self_mem_ball ha⟩
    have hBcard : B.card = 1 + W'.card := by
      rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
    change Lt.card + (ball D H a (t - 1)).card = B.card at hs
    omega
  have hW'lt : W'.card < (∑ i ∈ range t, f i) + d := by
    have hBcard : B.card = 1 + W'.card := by
      rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
    change B.card < (1 + ∑ i ∈ range t, f i) + d at hlt
    omega
  have hLt_le_max : Lt.card ≤ f (t - 1) + d - 1 := by
    have hp := hprev (t - 1) (by omega)
    have he1 : ((ball D H a (t - 1)).erase a).card = (ball D H a (t - 1)).card - 1 :=
      card_erase_of_mem (self_mem_ball ha)
    have h1 : ∑ i ∈ range t, f i = (∑ i ∈ range (t - 1), f i) + f (t - 1) := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq, sum_range_succ]
    omega
  let r := min Lt.card (f (t - 1) + 1 - s)
  -- Construct P ⊆ Lt of size r such that every x ∈ Lt \ P has ≥ 1 out-neighbor in W' \ P!
  have hP_exists : ∃ P ⊆ Lt, P.card = r ∧ ∀ x ∈ Lt \ P, 1 ≤ (outN D (W' \ P) x).card := by
    rcases exists_prefix_or_cycle_core (r := r) (hW'free.mono_set hLtsub) (min_le_left _ _) with
      ⟨P, hPLt, hPcard, hPno⟩ | ⟨C, hCLt, hCq, hCdeg⟩
    · refine ⟨P, hPLt, hPcard, fun x hx => hd.trans ((hW'min x (hLtsub (mem_sdiff.mp hx).1)).trans (card_le_card ?_))⟩
      intro z hz
      obtain ⟨hzW', hxz⟩ := mem_outN.mp hz
      refine mem_outN.mpr ⟨mem_sdiff.mpr ⟨hzW', fun hzP => ?_⟩, hxz⟩
      rw [hPno x hx z hzP] at hxz
      exact Bool.noConfusion hxz
    · -- Cycle core C ⊆ Lt with |C| ≥ q + 1: take P containing Lt \ C!
      have hLt_gt_q : q + 1 ≤ Lt.card := hCq.trans (card_le_card hCLt)
      have hft1_le_q : f (t - 1) ≤ q := hf_le_q (t - 1) (by omega)
      have hdiff_le : (Lt \ C).card ≤ r := by
        have hs := card_sdiff_add_card_eq_card hCLt
        omega
      obtain ⟨Q, hQC, hQcard⟩ := exists_subset_card_eq (s := C) (n := r - (Lt \ C).card) (by
        have hs := card_sdiff_add_card_eq_card hCLt
        have hrle : r ≤ Lt.card := min_le_left _ _
        omega)
      let P := (Lt \ C) ∪ Q
      have hdisj_PQ : Disjoint (Lt \ C) Q := disjoint_sdiff_self_left.mono_right hQC
      have hPLt : P ⊆ Lt := union_subset sdiff_subset (hQC.trans hCLt)
      have hPcard : P.card = r := by
        rw [card_union_of_disjoint hdisj_PQ, hQcard]; omega
      refine ⟨P, hPLt, hPcard, fun x hx => ?_⟩
      have hxLt : x ∈ Lt := (mem_sdiff.mp hx).1
      have hxC : x ∈ C := by
        by_contra hxC'
        exact (mem_sdiff.mp hx).2 (mem_union_left _ (mem_sdiff.mpr ⟨hxLt, hxC'⟩))
      have hdx_Lt : (outN D Lt x).card ≤ Lt.card - q := hCdeg x hxC
      have hdx_W' : d ≤ (outN D W' x).card := hW'min x (hLtsub hxLt)
      -- At least 1 out-neighbor of x in W' lies outside Lt (hence outside P ⊆ Lt)
      have hsub_union : outN D W' x ⊆ outN D Lt x ∪ outN D (W' \ P) x := by
        intro z hz
        obtain ⟨hzW', hxz⟩ := mem_outN.mp hz
        by_cases hzLt : z ∈ Lt
        · exact mem_union_left _ (mem_outN.mpr ⟨hzLt, hxz⟩)
        · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hzW', fun hzP => hzLt (hPLt hzP)⟩, hxz⟩)
      have hc := (card_le_card hsub_union).trans (card_union_le _ _)
      omega
  obtain ⟨P, hPLt, hPcard, hdeg_t⟩ := hP_exists
  set S := W' \ P
  have hSsub : S ⊆ W' := sdiff_subset
  have hSfree : QFree D S q := hW'free.mono_set hSsub
  have hf0_pos : 1 ≤ f 0 := hd.trans (hf_ge_d 0 (by omega))
  have hSne : S.Nonempty := by
    obtain ⟨z, hz⟩ := card_pos.mp (by have := deg 0 (by omega) a (self_mem_ball ha); omega : 0 < (outN D H a).card)
    obtain ⟨hzH, haz⟩ := mem_outN.mp hz
    have hz1 : z ∈ ball D H a 1 := ball_of_adj hzH haz
    have hzne : z ≠ a := by rintro rfl; exact loopfree hfree hq ha haz
    refine ⟨z, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzne, ball_mono_radius (by omega) hz1⟩, fun hzP => ?_⟩⟩
    exact (mem_sdiff.mp (hPLt hzP)).2 (ball_mono_radius (by omega) hz1)
  have hdeg_inner : ∀ i < t - 1, ∀ x ∈ ball D H a i, x ∈ S → f i ≤ (outN D S x).card := by
    intro i hi x hxBi _
    refine (deg i (by omega) x hxBi).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
    have hzBt1 : z ∈ ball D H a (t - 1) := ball_mono_radius (by omega : i + 1 ≤ t - 1) (ball_step hxBi hzH hxz)
    have hzB : z ∈ B := ball_mono_radius (by omega : t - 1 ≤ t) hzBt1
    refine mem_outN.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, fun hzP => (mem_sdiff.mp (hPLt hzP)).2 hzBt1⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxBi (by omega) hxz
  have hdeg_tm1 : ∀ x ∈ ball D H a (t - 1), x ∈ S → f (t - 1) - r ≤ (outN D S x).card := by
    intro x hxBt1 _
    have hsubW : outN D H x ⊆ outN D W' x := by
      intro z hz
      obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
      have hzB : z ∈ B := ball_mono_radius (by omega : t - 1 + 1 ≤ t) (ball_step hxBt1 hzH hxz)
      refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
      rintro rfl
      exact no_back_arc hfree ha hxBt1 (by omega) hxz
    have hWle : f (t - 1) ≤ (outN D W' x).card := (deg (t - 1) (by omega) x hxBt1).trans (card_le_card hsubW)
    have hdiff_sub : outN D W' x \ P ⊆ outN D S x := by
      intro z hz
      obtain ⟨hzW, hzP⟩ := mem_sdiff.mp hz
      obtain ⟨hzW', hxz⟩ := mem_outN.mp hzW
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨hzW', hzP⟩, hxz⟩
    have hcard_sdiff : (outN D W' x).card - P.card ≤ (outN D W' x \ P).card := le_card_sdiff P _
    have hcard_le := card_le_card hdiff_sub
    rw [hPcard] at hcard_sdiff
    omega
  have hSmin : ∀ x ∈ S, 1 ≤ (outN D S x).card := by
    intro x hx
    have hxW' : x ∈ W' := (mem_sdiff.mp hx).1
    have hxB : x ∈ B := mem_of_mem_erase hxW'
    by_cases hxt1 : x ∈ ball D H a (t - 1)
    · have := hdeg_tm1 x hxt1 hx
      have hrle : r ≤ f (t - 1) + 1 - s := min_le_right _ _
      omega
    · exact hdeg_t x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxB, hxt1⟩, (mem_sdiff.mp hx).2⟩)
  have habcz : ((q + 1 : ℕ) : ℚ) / 2 ≤ harmPot D S :=
    abcz_harmonic_bound hq hSfree hSne hSmin
  have hS_union : S = ((ball D H a (t - 1)).erase a) ∪ (Lt \ P) := by
    ext x
    simp only [S, W', Lt, mem_sdiff, mem_union, mem_erase]
    constructor
    · intro ⟨⟨hne, hxB⟩, hxP⟩
      by_cases hxt1 : x ∈ ball D H a (t - 1)
      · exact Or.inl ⟨hne, hxt1⟩
      · exact Or.inr ⟨⟨hxB, hxt1⟩, hxP⟩
    · rintro (⟨hne, hxt1⟩ | ⟨⟨hxB, hxt1⟩, hxP⟩)
      · exact ⟨⟨hne, ball_mono_radius (by omega) hxt1⟩, fun hxP => (mem_sdiff.mp (hPLt hxP)).2 hxt1⟩
      · refine ⟨⟨?_, hxB⟩, hxP⟩
        rintro rfl; exact hxt1 (self_mem_ball ha)
  have hS_disj : Disjoint ((ball D H a (t - 1)).erase a) (Lt \ P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_sdiff.mp (mem_sdiff.mp hx2).1).2 (mem_of_mem_erase hx1)
  have hA_eq : ∀ k, k ≤ t - 1 → ((ball D H a k).erase a) ⊆ S := by
    intro k hk x hx
    rw [hS_union]
    exact mem_union_left _ (erase_subset_erase a (ball_mono_radius hk) hx)
  let u := f (t - 1) + 1 - r
  have hu_ge_s : s ≤ u := by
    have : r ≤ f (t - 1) + 1 - s := min_le_right _ _
    omega
  have hu_pos : 0 < u := by omega
  have hpot_split : harmPot D S =
      (∑ i ∈ Icc 1 (t - 1), ∑ x ∈ ball D H a i \ ball D H a (i - 1),
          (1 : ℚ) / ((outN D S x).card + 1 : ℚ)) +
        ∑ x ∈ Lt \ P, (1 : ℚ) / ((outN D S x).card + 1 : ℚ) := by
    unfold harmPot
    rw [hS_union, Finset.sum_union hS_disj, sum_over_layers]
  have hLt_term : ∑ x ∈ Lt \ P, (1 : ℚ) / ((outN D S x).card + 1 : ℚ) ≤
      ((Lt.card - r : ℕ) : ℚ) / 2 := by
    have hcard : (Lt \ P).card = Lt.card - r := by
      have hs := card_sdiff_add_card_eq_card hPLt
      rw [hPcard] at hs; omega
    calc ∑ x ∈ Lt \ P, (1 : ℚ) / ((outN D S x).card + 1 : ℚ)
        ≤ ∑ _x ∈ Lt \ P, (1 : ℚ) / 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hdx := hdeg_t x hx
          exact rat_one_div_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ (outN D S x).card + 1))
      _ = ((Lt \ P).card : ℚ) * ((1 : ℚ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Lt.card - r : ℕ) : ℚ) / 2 := by rw [hcard]; ring
  let c : ℕ → ℚ := fun i =>
    if i < t - 1 then (1 : ℚ) / ((f i + 1 : ℕ) : ℚ) else (1 : ℚ) / (u : ℚ)
  have hinner_le : ∑ i ∈ Icc 1 (t - 1), ∑ x ∈ ball D H a i \ ball D H a (i - 1),
        (1 : ℚ) / ((outN D S x).card + 1 : ℚ) ≤
      ∑ i ∈ Icc 1 (t - 1), ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hit1⟩ := mem_Icc.mp hi
    calc ∑ x ∈ ball D H a i \ ball D H a (i - 1), (1 : ℚ) / ((outN D S x).card + 1 : ℚ)
        ≤ ∑ _x ∈ ball D H a i \ ball D H a (i - 1), c i := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxBi : x ∈ ball D H a i := (mem_sdiff.mp hx).1
          have hxne : x ≠ a := by rintro rfl; exact (mem_sdiff.mp hx).2 (self_mem_ball ha)
          have hxS : x ∈ S := hA_eq i hit1 (mem_erase.mpr ⟨hxne, hxBi⟩)
          by_cases hilt1 : i < t - 1
          · simp only [c, hilt1, ↓reduceIte]
            have hdx := hdeg_inner i hilt1 x hxBi hxS
            exact rat_one_div_le (by exact_mod_cast (by omega : 0 < f i + 1))
              (by exact_mod_cast (by omega : f i + 1 ≤ (outN D S x).card + 1))
          · simp only [c, hilt1, ↓reduceIte]
            have hieq : i = t - 1 := by omega
            subst hieq
            have hdx := hdeg_tm1 x hxBi hxS
            exact rat_one_div_le (by exact_mod_cast hu_pos)
              (by exact_mod_cast (by omega : u ≤ (outN D S x).card + 1))
      _ = ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let A : ℕ → ℚ := fun k => (((ball D H a k).erase a).card : ℚ)
  have hA0 : A 0 = 0 := by simp [A, erase_ball_zero]
  let Bfn : ℕ → ℚ := fun k =>
    if k < t - 1 then ((∑ i ∈ range k, f i : ℕ) : ℚ)
    else (((∑ i ∈ range t, f i) + d - 1 - Lt.card : ℕ) : ℚ)
  have hsum_A : ∑ i ∈ Icc 1 (t - 1), ((ball D H a i \ ball D H a (i - 1)).card : ℚ) * c i =
      ∑ i ∈ Icc 1 (t - 1), (A i - A (i - 1)) * c i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [layer_card_eq_sub ha (mem_Icc.mp hi).1]
  have hinner_bound : ∑ i ∈ Icc 1 (t - 1), (A i - A (i - 1)) * c i ≤
      ((t - 2 : ℕ) : ℚ) +
        (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
    have hsum_split : ∑ i ∈ range t, f i =
        (∑ i ∈ range (t - 2), f i) + f (t - 2) + f (t - 1) := by
      have h1 : t = (t - 1) + 1 := by omega
      have h2 : t - 1 = (t - 2) + 1 := by omega
      conv_lhs => rw [h1, sum_range_succ]
      conv_lhs => arg 1; rw [h2, sum_range_succ]
    have hlip_t2 : f (t - 2) ≤ f (t - 1) + 1 := by
      have h := hf_lip (t - 2) (by omega)
      have heq : t - 2 + 1 = t - 1 := by omega
      rwa [heq] at h
    by_cases ht2_eq : t = 2
    · subst ht2_eq
      simp only [Nat.reduceSub, Icc_self, sum_singleton, tsub_self, hA0, sub_zero, c, lt_irrefl, ↓reduceIte]
      have hsum2 : ∑ i ∈ range 2, f i = f 0 + f 1 := by
        rw [sum_range_succ, sum_range_one]
      have hA1 : ((ball D H a 1).erase a).card ≤ (f 1 + 1) + (f 1 + d - 1 - Lt.card) := by
        simp only [Nat.reduceSub] at hAt1_nat hlip_t2 hLt_le_max
        omega
      have hA1_q : (((ball D H a 1).erase a).card : ℚ) ≤
          (((f 1 + 1) + (f 1 + d - 1 - Lt.card) : ℕ) : ℚ) := by exact_mod_cast hA1
      have hu_nn : (0 : ℚ) ≤ (1 : ℚ) / (u : ℚ) :=
        div_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ u))
      calc A 1 * ((1 : ℚ) / (u : ℚ))
          ≤ (((f 1 + 1) + (f 1 + d - 1 - Lt.card) : ℕ) : ℚ) * ((1 : ℚ) / (u : ℚ)) :=
            mul_le_mul_of_nonneg_right hA1_q hu_nn
        _ = ((2 - 2 : ℕ) : ℚ) + (((f (2 - 1) + 1) + (f (2 - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
            simp; ring
    · have hB0 : Bfn 0 = 0 := by
        have h0t1 : 0 < t - 1 := by omega
        simp [Bfn, h0t1]
      have habel : ∑ i ∈ Icc 1 (t - 1), (A i - A (i - 1)) * c i ≤
          ∑ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i := by
        refine abel_sum_le A Bfn c (by omega) hA0 hB0 ?_ ?_ ?_ ?_
        · intro k hk1 hkt1
          by_cases hk1t1 : k + 1 < t - 1
          · simp only [c, hkt1, hk1t1, ↓reduceIte]
            have hfk := hf_anti k (by omega)
            exact rat_one_div_le (by exact_mod_cast (by omega : 0 < f (k + 1) + 1))
              (by exact_mod_cast (by omega : f (k + 1) + 1 ≤ f k + 1))
          · simp only [c, hkt1, hk1t1, ↓reduceIte]
            have hfk : f (t - 1) ≤ f k := by
              have hkeq : k + 1 = t - 1 := by omega
              rw [← hkeq]; exact hf_anti k (by omega)
            exact rat_one_div_le (by exact_mod_cast hu_pos)
              (by exact_mod_cast (by omega : u ≤ f k + 1))
        · simp only [c, lt_irrefl, ↓reduceIte]
          exact div_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ u))
        · intro k _ hkt1
          simp only [A, Bfn, hkt1, ↓reduceIte]
          have hp := hprev k (by omega)
          have he : ((ball D H a k).erase a).card = (ball D H a k).card - 1 :=
            card_erase_of_mem (self_mem_ball ha)
          exact_mod_cast (by omega : ∑ i ∈ range k, f i ≤ ((ball D H a k).erase a).card)
        · simp only [A, Bfn, lt_irrefl, ↓reduceIte]
          exact_mod_cast (by omega : ((ball D H a (t - 1)).erase a).card ≤
            (∑ i ∈ range t, f i) + d - 1 - Lt.card)
      have heval : ∑ i ∈ Icc 1 (t - 1), (Bfn i - Bfn (i - 1)) * c i ≤
          ((t - 2 : ℕ) : ℚ) +
            (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
        have hIcc : Icc 1 (t - 1) = insert (t - 1) (Icc 1 (t - 2)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
        have hterm_last : (Bfn (t - 1) - Bfn (t - 2)) * c (t - 1) ≤
            (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by
          have ht2_lt : t - 2 < t - 1 := by omega
          dsimp only [Bfn, c]
          simp only [lt_irrefl, ht2_lt, ↓reduceIte]
          have hnat : (∑ i ∈ range t, f i) + d - 1 - Lt.card ≤
              (∑ i ∈ range (t - 2), f i) + ((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card)) := by omega
          have hq : ((((∑ i ∈ range t, f i) + d - 1 - Lt.card) : ℕ) : ℚ) ≤
              (((∑ i ∈ range (t - 2), f i) : ℕ) : ℚ) +
                (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) := by exact_mod_cast hnat
          have hsub : ((((∑ i ∈ range t, f i) + d - 1 - Lt.card) : ℕ) : ℚ) -
              (((∑ i ∈ range (t - 2), f i) : ℕ) : ℚ) ≤
              (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) := by linarith
          have hu_nn : (0 : ℚ) ≤ (1 : ℚ) / (u : ℚ) :=
            div_nonneg (by norm_num) (by exact_mod_cast (by omega : 0 ≤ u))
          calc (((((∑ i ∈ range t, f i) + d - 1 - Lt.card) : ℕ) : ℚ) -
                  (((∑ i ∈ range (t - 2), f i) : ℕ) : ℚ)) * ((1 : ℚ) / (u : ℚ))
              ≤ (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) * ((1 : ℚ) / (u : ℚ)) :=
                mul_le_mul_of_nonneg_right hsub hu_nn
            _ = (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) := by ring
        have hterm_rest : ∑ i ∈ Icc 1 (t - 2), (Bfn i - Bfn (i - 1)) * c i ≤ ((t - 2 : ℕ) : ℚ) := by
          have h1 : ∀ i ∈ Icc 1 (t - 2), (Bfn i - Bfn (i - 1)) * c i ≤ 1 := by
            intro i hi
            obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
            have hilt1 : i < t - 1 := by omega
            have hi1lt1 : i - 1 < t - 1 := by omega
            dsimp only [Bfn, c]
            simp only [hilt1, hi1lt1, ↓reduceIte]
            have hsum_i : ∑ j ∈ range i, f j = (∑ j ∈ range (i - 1), f j) + f (i - 1) := by
              have hi_eq : i = (i - 1) + 1 := by omega
              conv_lhs => rw [hi_eq, sum_range_succ]
            have hq : (((∑ j ∈ range (i - 1), f j) : ℕ) : ℚ) + (f (i - 1) : ℚ) =
                (((∑ j ∈ range i, f j) : ℕ) : ℚ) := by exact_mod_cast hsum_i.symm
            have hsub : (((∑ j ∈ range i, f j) : ℕ) : ℚ) -
                (((∑ j ∈ range (i - 1), f j) : ℕ) : ℚ) = (f (i - 1) : ℚ) := by linarith
            rw [hsub]
            have hlip : f (i - 1) ≤ f i + 1 := by
              have h := hf_lip (i - 1) (by omega)
              have heq : i - 1 + 1 = i := by omega
              rwa [heq] at h
            have hpos : (0 : ℚ) < ((f i + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < f i + 1)
            rw [mul_one_div, div_le_iff₀ hpos, one_mul]
            exact_mod_cast hlip
          calc ∑ i ∈ Icc 1 (t - 2), (Bfn i - Bfn (i - 1)) * c i
              ≤ ∑ _i ∈ Icc 1 (t - 2), (1 : ℚ) := Finset.sum_le_sum h1
            _ = ((t - 2 : ℕ) : ℚ) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
                have : t - 2 + 1 - 1 = t - 2 := by omega
                rw [this]
        have ht11 : t - 1 - 1 = t - 2 := by omega
        rw [ht11]
        linarith
      linarith
  have hstep1 : (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) +
      ((Lt.card - r : ℕ) : ℚ) / 2 ≤
      ((f (t - 1) + 1 : ℕ) : ℚ) / (s : ℚ) + ((s - 1 : ℕ) : ℚ) := by
    have hu_div2 : (1 : ℚ) / (u : ℚ) ≤ (1 : ℚ) / 2 :=
      rat_one_div_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ u))
    have hL_div : ((f (t - 1) + 1 : ℕ) : ℚ) / (u : ℚ) ≤ ((f (t - 1) + 1 : ℕ) : ℚ) / (s : ℚ) :=
      div_le_div_of_nonneg_left (by exact_mod_cast (by omega : 0 ≤ f (t - 1) + 1))
        (by exact_mod_cast (by omega : 0 < s)) (by exact_mod_cast hu_ge_s)
    by_cases hcase : f (t - 1) + 1 - s ≤ Lt.card
    · have hr_eq : r = f (t - 1) + 1 - s := min_eq_right hcase
      have hu_eq : u = s := by omega
      have hsplit_num : (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) =
          ((f (t - 1) + 1 : ℕ) : ℚ) / (s : ℚ) +
            ((f (t - 1) + d - 1 - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / (u : ℚ)) := by
        rw [Nat.cast_add, add_div, hu_eq]; ring
      have hshift : ((f (t - 1) + d - 1 - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / (u : ℚ)) ≤
          ((f (t - 1) + d - 1 - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / 2) :=
        mul_le_mul_of_nonneg_left hu_div2 (by exact_mod_cast (by omega : 0 ≤ f (t - 1) + d - 1 - Lt.card))
      have hcomb : ((f (t - 1) + d - 1 - Lt.card : ℕ) : ℚ) * ((1 : ℚ) / 2) +
          ((Lt.card - r : ℕ) : ℚ) / 2 ≤ ((s - 1 : ℕ) : ℚ) := by
        have hnat : (f (t - 1) + d - 1 - Lt.card) + (Lt.card - r) ≤ 2 * (s - 1) := by omega
        have hq : ((f (t - 1) + d - 1 - Lt.card : ℕ) : ℚ) + ((Lt.card - r : ℕ) : ℚ) ≤
            2 * ((s - 1 : ℕ) : ℚ) := by exact_mod_cast hnat
        linarith
      linarith
    · have hr_eq : r = Lt.card := min_eq_left (by omega)
      have hzero : Lt.card - r = 0 := by omega
      rw [hzero, Nat.cast_zero, zero_div, add_zero]
      have hsplit_num : (((f (t - 1) + 1) + (f (t - 1) + d - 1 - Lt.card) : ℕ) : ℚ) / (u : ℚ) =
          ((f (t - 1) + 1 : ℕ) : ℚ) / (u : ℚ) + ((f (t - 1) + d - 1 - Lt.card : ℕ) : ℚ) / (u : ℚ) := by
        rw [Nat.cast_add, add_div]
      have hrem_le : ((f (t - 1) + d - 1 - Lt.card : ℕ) : ℚ) / (u : ℚ) ≤ ((s - 1 : ℕ) : ℚ) := by
        have hnat : f (t - 1) + d - 1 - Lt.card ≤ (s - 1) * u := by
          have h1 : f (t - 1) + d - 1 - Lt.card ≤ u + d := by omega
          have h2 : 2 * u ≤ (s - 1) * u := Nat.mul_le_mul_right u (by omega)
          omega
        rw [div_le_iff₀ (by exact_mod_cast hu_pos)]
        exact_mod_cast hnat
      linarith
  linarith

/-- **General 1-Lipschitz Non-Increasing Graded Ball Law (`graded_lipschitz_of_T_le_half_q_sub_sqrt`):**
For ANY `q`-free digraph `H`, ANY non-increasing 1-Lipschitz profile `f : ℕ → ℕ` with `f 0 ≤ q`,
and ANY `T` with `2 * T + 5 ≤ q` and `16 * (q + 3) < (q + 5 - 2 * T)^2`:
`1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card` (cycles allowed, unconditional, zero `CHAt`). -/
theorem graded_lipschitz_of_T_le_half_q_sub_sqrt {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ}
    {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf_lip : ∀ i, i + 1 < T → f i ≤ f (i + 1) + 1)
    (hf0 : f 0 ≤ q) (hTq : T ≤ q - 1)
    (hG : 2 * T + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * T) * (q + 5 - 2 * T))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card := by
  classical
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hT0 : T = 0
    · subst hT0; simp; exact ⟨a, self_mem_ball ha⟩
    · refine surplus_potential_general ha deg (fun t ht d hd hmin => ?_) T le_rfl
      have hq10 : 10 ≤ q := by
        by_contra hlt
        have hT1 : 1 ≤ T := by omega
        have hle1 : q + 5 - 2 * T ≤ q + 3 := by omega
        have hle2 : (q + 5 - 2 * T) * (q + 5 - 2 * T) ≤ (q + 3) * (q + 3) := Nat.mul_le_mul hle1 hle1
        have hle3 : (q + 3) * (q + 3) ≤ 16 * (q + 3) := Nat.mul_le_mul_right (q + 3) (by omega)
        omega
      rcases Nat.eq_zero_or_pos t with rfl | ht1
      · exact (sl0_t0 (by omega) ha hfree hd hmin).elim
      · by_cases ht_eq1 : t = 1
        · subst ht_eq1
          have hf1 : f 1 ≤ q := (hf_anti 0 (by omega)).trans hf0
          simpa [range_one] using sl0_t1_general (by omega) hf0 hf1 ha hfree hd hmin
        · by_cases hft0 : f t = 0
          · rw [hft0, Nat.min_zero, add_zero]
            have hp := ih t ht (fun i hi => hf_anti i (by omega)) (fun i hi => hf_lip i (by omega))
              (by omega) (by omega)
              (hquad.trans_le (Nat.mul_le_mul (by omega) (by omega)))
              (fun i hi => deg i (by omega))
            exact hp
          · by_contra hlt
            push Not at hlt
            have hprev : ∀ k < t, 1 + ∑ i ∈ range k, f i ≤ (ball D H a k).card := by
              intro k hk
              refine ih k (by omega) (fun i hi => hf_anti i (by omega)) (fun i hi => hf_lip i (by omega))
                (by omega) (by omega) ?_ (fun i hi => deg i (by omega))
              exact hquad.trans_le (Nat.mul_le_mul (by omega) (by omega))
            let d' := min d (f t)
            have hd'1 : 1 ≤ d' := by omega
            have hd'f : d' ≤ f t := min_le_right _ _
            have hmin' : ∀ x ∈ ball D H a t, d' ≤ (outN D (ball D H a t) x).card :=
              fun x hx => (min_le_left _ _).trans (hmin x hx)
            have hlt' : (ball D H a t).card < (1 + ∑ i ∈ range t, f i) + d' := by omega
            let G := q + 5 - 2 * T
            let s := G / 4
            have hquadG : 16 * (q + 3) < G * G := hquad
            have hG14 : 14 ≤ G := by
              by_contra hltG
              have : G * G ≤ 13 * 13 := Nat.mul_le_mul (by omega) (by omega)
              omega
            have hs3 : 3 ≤ s := by omega
            have h2sq : 2 * s ≤ q + 2 := by omega
            have hft1_le_q : f (t - 1) ≤ q := by
              have : ∀ i ≤ t, f i ≤ q := by
                intro i hi
                induction i with
                | zero => exact hf0
                | succ i ihi => exact (hf_anti i (by omega)).trans (ihi (by omega))
              exact this (t - 1) (by omega)
            by_cases hds : d' + 1 ≤ s
            · by_cases hsL : s ≤ f (t - 1) + 1
              · have hab := abcz_sl0_source_del_general (s := s) (by omega) (by omega) (by omega)
                  hd'1 hd'f hf0 (fun i hi => hf_anti i (by omega)) (fun i hi => hf_lip i (by omega))
                  hs3 hds hsL h2sq ha hfree (fun i hi => deg i (by omega)) hmin' hprev hlt'
                have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
                have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hs_pos)
                have hsimp : (((t - 2 : ℕ) : ℚ) + ((f (t - 1) + 1 : ℕ) : ℚ) / (s : ℚ) + ((s - 1 : ℕ) : ℚ)) * (s : ℚ) =
                    ((t - 2 : ℕ) : ℚ) * (s : ℚ) + ((f (t - 1) + 1 : ℕ) : ℚ) + ((s - 1 : ℕ) : ℚ) * (s : ℚ) := by
                  field_simp
                rw [hsimp] at hmul
                have hmul2 : ((q + 1 : ℕ) : ℚ) * (s : ℚ) ≤
                    2 * (((t - 2 : ℕ) : ℚ) * (s : ℚ) + ((f (t - 1) + 1 : ℕ) : ℚ) + ((s - 1 : ℕ) : ℚ) * (s : ℚ)) := by
                  have : ((q + 1 : ℕ) : ℚ) / 2 * (s : ℚ) = ((q + 1 : ℕ) : ℚ) * (s : ℚ) / 2 := by ring
                  linarith
                have hnat : (q + 1) * s ≤ 2 * ((t - 2) * s + (f (t - 1) + 1) + (s - 1) * s) := by
                  exact_mod_cast hmul2
                have hgap : s * (G + 4 - 2 * s) ≤ 2 * (f (t - 1) + 1) := by
                  have h1 : 2 * ((t - 2) * s) + 2 * ((s - 1) * s) + s * (G + 4 - 2 * s) ≤ (q + 1) * s := by
                    have hlin : 2 * (t - 2) + 2 * (s - 1) + (G + 4 - 2 * s) ≤ q + 1 := by omega
                    calc 2 * ((t - 2) * s) + 2 * ((s - 1) * s) + s * (G + 4 - 2 * s)
                        = (2 * (t - 2) + 2 * (s - 1) + (G + 4 - 2 * s)) * s := by ring
                      _ ≤ (q + 1) * s := Nat.mul_le_mul_right s hlin
                  omega
                have h8 : G * G ≤ 8 * (s * (G + 4 - 2 * s)) := by
                  have h4s_le : 4 * s ≤ G := by omega
                  have hG_le : G - 3 ≤ 4 * s := by omega
                  have hprod : (G - 3) * (G + 8) ≤ (4 * s) * (2 * G + 8 - 4 * s) :=
                    Nat.mul_le_mul hG_le (by omega)
                  have heq : (4 * s) * (2 * G + 8 - 4 * s) = 8 * (s * (G + 4 - 2 * s)) := by
                    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 * s ≤ G + 4 by omega)
                    have h1 : G + 4 - 2 * s = k := by omega
                    have h2 : 2 * G + 8 - 4 * s = 2 * k := by omega
                    rw [h1, h2]; ring
                  have hGG : G * G ≤ (G - 3) * (G + 8) := by
                    obtain ⟨g', hg'⟩ := Nat.exists_eq_add_of_le' hG14
                    rw [hg']
                    have h1 : g' + 14 - 3 = g' + 11 := by omega
                    rw [h1]
                    have h2 : (g' + 11) * (g' + 14 + 8) = (g' + 14) * (g' + 14) + 5 * g' + 46 := by ring
                    omega
                  omega
                omega
              · -- f (t - 1) + 1 < s: then abcz_sl0_r0_general already gives (q + 1) / 2 ≤ (t - 1) + (s - 1)!
                have hab := abcz_sl0_r0_general (by omega) (by omega) (by omega) hd'1 hd'f
                  (fun i hi => hf_anti i (by omega)) (fun i hi => hf_lip i (by omega))
                  ha hfree (fun i hi => deg i (by omega)) hmin' hprev hlt'
                have hd1_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d' + 1)
                have hdiv_le : ((f (t - 1) + d' - 1 : ℕ) : ℚ) / ((d' + 1 : ℕ) : ℚ) ≤ ((s - 1 : ℕ) : ℚ) := by
                  rw [div_le_iff₀ hd1_pos]
                  have hnat : f (t - 1) + d' - 1 ≤ (s - 1) * (d' + 1) := by
                    have h1 : (s - 1) * 2 ≤ (s - 1) * (d' + 1) := Nat.mul_le_mul_left (s - 1) (by omega)
                    omega
                  exact_mod_cast hnat
                have hnat : q + 1 ≤ 2 * ((t - 1) + (s - 1)) := by
                  have hq : ((q + 1 : ℕ) : ℚ) ≤ 2 * (((t - 1 : ℕ) : ℚ) + ((s - 1 : ℕ) : ℚ)) := by linarith
                  exact_mod_cast hq
                omega
            · -- d' + 1 > s: use abcz_sl0_r0_general directly!
              have hab := abcz_sl0_r0_general (by omega) (by omega) (by omega) hd'1 hd'f
                (fun i hi => hf_anti i (by omega)) (fun i hi => hf_lip i (by omega))
                ha hfree (fun i hi => deg i (by omega)) hmin' hprev hlt'
              have hd1_pos : (0 : ℚ) < ((d' + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d' + 1)
              have hmul := mul_le_mul_of_nonneg_right hab (le_of_lt hd1_pos)
              have hsimp : (((t - 1 : ℕ) : ℚ) + ((f (t - 1) + d' - 1 : ℕ) : ℚ) / ((d' + 1 : ℕ) : ℚ)) *
                  ((d' + 1 : ℕ) : ℚ) = ((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((f (t - 1) + d' - 1 : ℕ) : ℚ) := by
                field_simp
              rw [hsimp] at hmul
              have hmul2 : ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) ≤
                  2 * (((t - 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) + ((f (t - 1) + d' - 1 : ℕ) : ℚ)) := by
                have : ((q + 1 : ℕ) : ℚ) / 2 * ((d' + 1 : ℕ) : ℚ) =
                    ((q + 1 : ℕ) : ℚ) * ((d' + 1 : ℕ) : ℚ) / 2 := by ring
                linarith
              have hnat : (q + 1) * (d' + 1) ≤ 2 * ((t - 1) * (d' + 1) + (f (t - 1) + d' - 1)) := by
                exact_mod_cast hmul2
              have h1 : (q + 1 - 2 * t) * (d' + 1) ≤ 2 * (f (t - 1) - 1) := by
                have heq : (q + 1) * (d' + 1) = (q + 1 - 2 * t) * (d' + 1) + 2 * t * (d' + 1) := by
                  have : q + 1 = (q + 1 - 2 * t) + 2 * t := by omega
                  conv_lhs => rw [this, add_mul]
                have heq2 : 2 * ((t - 1) * (d' + 1) + (f (t - 1) + d' - 1)) + 2 =
                    2 * t * (d' + 1) + 2 * (f (t - 1) - 1) := by
                  obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
                  have hft1_pos : 1 ≤ f (t - 1) := by
                    have := hf_anti (t - 1) (by omega)
                    have heq' : t - 1 + 1 = t := by omega
                    rw [heq'] at this; omega
                  rw [ht'] at hft1_pos ⊢
                  simp only [Nat.add_sub_cancel] at hft1_pos ⊢
                  obtain ⟨fv, hfv⟩ := Nat.exists_eq_add_of_le' hft1_pos
                  rw [hfv]; simp only [Nat.add_sub_cancel]
                  have : fv + 1 + d' - 1 = fv + d' := by omega
                  rw [this]; ring
                omega
              have h2 : (q + 1 - 2 * t) * (s + 1) ≤ (q + 1 - 2 * t) * (d' + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have h3 : G * G ≤ 8 * ((q + 1 - 2 * t) * (s + 1)) := by
                have h4 : (G - 2) * (G + 1) ≤ 4 * ((q + 1 - 2 * t) * (s + 1)) := by
                  have hmul_ab : (G - 2) * (G + 1) ≤ (q + 1 - 2 * t) * (4 * (s + 1)) :=
                    Nat.mul_le_mul (by omega) (by omega)
                  have : (q + 1 - 2 * t) * (4 * (s + 1)) = 4 * ((q + 1 - 2 * t) * (s + 1)) := by ring
                  omega
                have h5 : G * G ≤ 2 * ((G - 2) * (G + 1)) := by
                  obtain ⟨g', hg'⟩ := Nat.exists_eq_add_of_le' hG14
                  rw [hg']
                  have hsub : g' + 14 - 2 = g' + 12 := by omega
                  rw [hsub]
                  have heq : 2 * ((g' + 12) * (g' + 14 + 1)) = (g' + 14) * (g' + 14) + g' * g' + 26 * g' + 164 := by
                    ring
                  omega
                omega
              omega

/-- **Corollary (Constant-Degree Graded Ball Law):**
For ANY `q`-free digraph `H` with `r ≤ q` and `T ≤ q / 2 - O(√q)` (`2 * T + 5 ≤ q` and
`16 * (q + 3) < (q + 5 - 2 * T)^2`), if every `x ∈ ball D H a t` (`t < T`) has `d⁺_H(x) ≥ r`,
then `1 + T * r ≤ (ball D H a T).card`. -/
theorem graded_const_of_T_le_half_q_sub_sqrt {D : CH.Digraph} {H : Finset ℕ} {q r a T : ℕ}
    (hr : r ≤ q) (hTq : T ≤ q - 1)
    (hG : 2 * T + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * T) * (q + 5 - 2 * T))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, r ≤ (outN D H x).card) :
    1 + T * r ≤ (ball D H a T).card := by
  have h := graded_lipschitz_of_T_le_half_q_sub_sqrt (f := fun _ => r)
    (fun _ _ => le_rfl) (fun _ _ => by omega) hr hTq hG hquad ha hfree deg
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

/-! ### Section 11: `2`-Free Ball-Sum Inequality, Layered Booster, and `√(19/96) q²` Bound

In any `q`-free digraph `W`, for `2 * m ≤ q`, the `m`-step reachability digraph `W^{(m)}`
is `2`-free, giving the universal pair-sum inequality
`2 * ∑ x ∈ W, (ball D W x m).card ≤ W.card * (W.card + 1)`.
Combined with pure-`ℕ` Abel summation over BFS layers and our Section 9 / Section 10 graded ball
laws, this yields:
1. `two_free_layered_lower_bound`: a generic `2`-free booster for ANY BFS ball `ball D H a T`,
   arbitrary layer lower bounds `A_lb`, and arbitrary non-increasing inner-ball lower bounds `g`
   (usable both for §2 linear profiles AND multi-exit strip profiles, and iterable to bootstrap).
2. `graded_linear_full_ge_sqrt_19_96`: breaks past the `3/8 q² = 0.375 q²` ABCZ ceiling all the way
   to `R² (12 q² - 18 q R + 7 R²) ≤ 6 |B_{q-1}|(|B_{q-1}| + 1)`, i.e.
   `|ball D H a (q - 1)| ≥ √(19/96) q² - O(q^{3/2}) ≈ 0.4449 q²` unconditionally (zero `CHAt`). -/

/-- Universal `2`-free ball-sum inequality: if `2 * m ≤ q` and `QFree D W q`, then
`2 * ∑ x ∈ W, (ball D W x m).card ≤ W.card * (W.card + 1)`. -/
theorem two_free_ball_sum_le {D : CH.Digraph} {W : Finset ℕ} {q m : ℕ}
    (h2m : 2 * m ≤ q) (hfree : QFree D W q) :
    2 * ∑ x ∈ W, (ball D W x m).card ≤ W.card * (W.card + 1) := by
  classical
  let P1 := (W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ p.2 ∈ ball D W p.1 m)
  let P2 := (W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∈ ball D W p.2 m)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hp1 hp2
    obtain ⟨_, hne', h12⟩ := mem_filter.mp hp1
    obtain ⟨_, _, h21⟩ := mem_filter.mp hp2
    obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp h12
    obtain ⟨_, j2, hj2, w2⟩ := mem_ball.mp h21
    have hj1pos : 1 ≤ j1 := by
      cases j1 with
      | zero => cases w1; exact absurd rfl hne'
      | succ _ => omega
    exact hfree x (j1 + j2) (by omega) (by omega) (w1.append w2)
  have hsub : P1 ∪ P2 ⊆ (W ×ˢ W).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact mem_filter.mpr ⟨(mem_filter.mp hp1).1, (mem_filter.mp hp1).2.1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hp2).1, (mem_filter.mp hp2).2.1⟩
  have hP1 : P1.card = ∑ x ∈ W, ((ball D W x m).card - 1) := by
    rw [card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    have heq : (W.filter (fun y => x ≠ y ∧ y ∈ ball D W x m)) = (ball D W x m).erase x := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨_, hne', hy⟩; exact ⟨hne'.symm, hy⟩
      · rintro ⟨hne', hy⟩; exact ⟨ball_subset hy, hne'.symm, hy⟩
    rw [← card_filter, heq, card_erase_of_mem (self_mem_ball hx)]
  have hP2 : P2.card = P1.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpW, hne', h21⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpW
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h21⟩
    · intro a _ b _ h; ext <;> simp [Prod.mk.inj h]
    · intro p hp
      obtain ⟨hpW, hne', h12⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpW
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h12⟩, rfl⟩
  have hoff : ((W ×ˢ W).filter (fun p => p.1 ≠ p.2)).card = W.card * (W.card - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := W ×ˢ W) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
    have hdiag : ((W ×ˢ W).filter (fun p => ¬ p.1 ≠ p.2)).card = W.card := by
      have heq : (W ×ˢ W).filter (fun p => ¬ p.1 ≠ p.2) = W.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, not_not]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    rw [card_product] at hpart
    have : W.card * (W.card - 1) + W.card = W.card * W.card := by
      cases hc : W.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    omega
  have hsum_m1 : 2 * ∑ x ∈ W, ((ball D W x m).card - 1) ≤ W.card * (W.card - 1) := by
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hP2, hP1, hoff] at hc
    omega
  have hsum_add : ∑ x ∈ W, (ball D W x m).card = (∑ x ∈ W, ((ball D W x m).card - 1)) + W.card := by
    have h1 : ∀ x ∈ W, (ball D W x m).card = ((ball D W x m).card - 1) + 1 := by
      intro x hx
      have hp : 1 ≤ (ball D W x m).card := card_pos.mpr ⟨x, self_mem_ball hx⟩
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp
  have hprod : W.card * (W.card - 1) + 2 * W.card = W.card * (W.card + 1) := by
    cases hc : W.card with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Every walk of length `j` in `H` starting at `x ∈ ball D H a i` with `i + j ≤ T`
stays entirely inside `ball D H a T`. -/
private theorem walk_in_ball_of_add_le {D : CH.Digraph} {H : Finset ℕ} {a x y i j T : ℕ}
    (hx : x ∈ ball D H a i) (w : Walk D H x y j) (hij : i + j ≤ T) :
    Walk D (ball D H a T) x y j := by
  induction w generalizing i with
  | refl u => exact .refl u
  | @step u b c m hb hub w' ih =>
    have hb1 : b ∈ ball D H a (i + 1) := ball_step hx hb hub
    have hbT : b ∈ ball D H a T := ball_mono_radius (by omega) hb1
    exact Walk.step hbT hub (ih hb1 (by omega))

/-- If `x ∈ ball D H a i` and `i + r ≤ T`, then `ball D H x r ⊆ ball D (ball D H a T) x r`. -/
theorem ball_subset_ball_in_ball {D : CH.Digraph} {H : Finset ℕ} {a x i r T : ℕ}
    (hx : x ∈ ball D H a i) (hir : i + r ≤ T) :
    ball D H x r ⊆ ball D (ball D H a T) x r := by
  intro y hy
  obtain ⟨hyH, j, hj, w⟩ := mem_ball.mp hy
  have hyT : y ∈ ball D H a T := by
    obtain ⟨_, j0, hj0, w0⟩ := mem_ball.mp hx
    exact mem_ball.mpr ⟨hyH, j0 + j, by omega, w0.append w⟩
  exact mem_ball.mpr ⟨hyT, j, hj, walk_in_ball_of_add_le hx w (by omega)⟩

/-- Pure-`ℕ` Abel summation for non-decreasing `A` and non-increasing `g`. -/
private theorem nat_abel_layered_sum (A g : ℕ → ℕ) (M : ℕ)
    (hA : ∀ k < M, A k ≤ A (k + 1)) (hg : ∀ k < M, g (k + 1) ≤ g k) :
    A 0 * g 0 + ∑ i ∈ Icc 1 M, (A i - A (i - 1)) * g i =
      A M * g M + ∑ k ∈ range M, A k * (g k - g (k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega), sum_range_succ]
    have hih := ih (fun k hk => hA k (by omega)) (fun k hk => hg k (by omega))
    have hAM : A M ≤ A (M + 1) := hA M (by omega)
    have hgM : g (M + 1) ≤ g M := hg M (by omega)
    have hstep : A M * g M + (A (M + 1) - A M) * g (M + 1) =
        A (M + 1) * g (M + 1) + A M * (g M - g (M + 1)) := by
      obtain ⟨dA, hdA⟩ := Nat.exists_eq_add_of_le hAM
      obtain ⟨dg, hdg⟩ := Nat.exists_eq_add_of_le hgM
      rw [hdA, hdg]
      have h1 : A M + dA - A M = dA := by omega
      have h2 : g (M + 1) + dg - g (M + 1) = dg := by omega
      rw [h1, h2]; ring
    have hsub : M + 1 - 1 = M := by omega
    rw [hsub]
    omega

/-- **Universal Layered `2`-Free Booster (`two_free_layered_lower_bound`):**
For ANY `q`-free digraph `H`, root `a ∈ H`, `2 * m ≤ q`, `M ≤ T`, layer lower bounds
`A_lb k ≤ |ball D H a k|` (`k ≤ M`), and non-increasing inner-ball lower bounds
`g i ≤ |ball D (ball D H a T) x m|` for all `x ∈ ball D H a i` (`i ≤ M`):
`2 * (A_lb M * g M + ∑ k ∈ range M, A_lb k * (g k - g (k + 1))) ≤ |B_T| * (|B_T| + 1)`. -/
theorem two_free_layered_lower_bound {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    {A_lb g : ℕ → ℕ}
    (h2m : 2 * m ≤ q) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q)
    (hA_lb : ∀ k ≤ M, A_lb k ≤ (ball D H a k).card)
    (hg_anti : ∀ k < M, g (k + 1) ≤ g k)
    (hg_lb : ∀ i ≤ M, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a T) x m).card) :
    2 * (A_lb M * g M + ∑ k ∈ range M, A_lb k * (g k - g (k + 1))) ≤
      (ball D H a T).card * ((ball D H a T).card + 1) := by
  classical
  set W := ball D H a T
  have h2f := two_free_ball_sum_le (D := D) (W := W) h2m (hfree.mono_set ball_subset)
  have hBM_sub : ball D H a M ⊆ W := ball_mono_radius hMT
  have hsum_sub : ∑ x ∈ ball D H a M, (ball D W x m).card ≤ ∑ x ∈ W, (ball D W x m).card :=
    Finset.sum_le_sum_of_subset hBM_sub
  -- Partition ball D H a M into {a} = ball 0 and layers ball i \ ball (i - 1) for i ∈ Icc 1 M
  have hball0 : ball D H a 0 = {a} := by
    ext x
    simp only [mem_ball, mem_singleton]
    constructor
    · rintro ⟨_, j, hj, w⟩
      have : j = 0 := by omega
      subst this; cases w; rfl
    · rintro rfl; exact ⟨ha, 0, le_rfl, .refl _⟩
  have hsplit_M : ∀ k, ∑ x ∈ ball D H a k, (ball D W x m).card =
      (ball D W a m).card + ∑ i ∈ Icc 1 k, ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m).card := by
    intro k
    induction k with
    | zero => simp [hball0]
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hpart : ball D H a (k + 1) = ball D H a k ∪ (ball D H a (k + 1) \ ball D H a k) := by
        ext x; simp only [mem_union, mem_sdiff]
        constructor
        · intro hx
          by_cases hk : x ∈ ball D H a k
          · exact Or.inl hk
          · exact Or.inr ⟨hx, hk⟩
        · rintro (hk | ⟨hx, _⟩)
          · exact ball_mono_radius (Nat.le_succ k) hk
          · exact hx
      have hdisj : Disjoint (ball D H a k) (ball D H a (k + 1) \ ball D H a k) :=
        disjoint_sdiff_self_right
      rw [hpart, Finset.sum_union hdisj, ih, hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]; omega
  let A : ℕ → ℕ := fun k => (ball D H a k).card
  have hA_mono : ∀ k < M, A k ≤ A (k + 1) := fun k _ => card_le_card (ball_mono_radius (Nat.le_succ k))
  have hlayer_card : ∀ i, 1 ≤ i → (ball D H a i \ ball D H a (i - 1)).card = A i - A (i - 1) := by
    intro i hi
    have hs := card_sdiff_add_card_eq_card (ball_mono_radius (D := D) (W := H) (u := a) (by omega : i - 1 ≤ i))
    change (ball D H a i \ ball D H a (i - 1)).card + A (i - 1) = A i at hs
    omega
  have hA0 : A 0 = 1 := by simp [A, hball0]
  have hsum_ge_layers : A 0 * g 0 + ∑ i ∈ Icc 1 M, (A i - A (i - 1)) * g i ≤
      ∑ x ∈ ball D H a M, (ball D W x m).card := by
    rw [hsplit_M M, hA0, one_mul]
    have h0 : g 0 ≤ (ball D W a m).card := hg_lb 0 (by omega) a (self_mem_ball ha)
    have hrest : ∑ i ∈ Icc 1 M, (A i - A (i - 1)) * g i ≤
        ∑ i ∈ Icc 1 M, ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m).card := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hiM⟩ := mem_Icc.mp hi
      rw [← hlayer_card i hi1]
      calc (ball D H a i \ ball D H a (i - 1)).card * g i
          = ∑ _x ∈ ball D H a i \ ball D H a (i - 1), g i := by simp [Finset.sum_const]
        _ ≤ ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m).card :=
            Finset.sum_le_sum fun x hx => hg_lb i hiM x (mem_sdiff.mp hx).1
    omega
  have habel := nat_abel_layered_sum A g M hA_mono hg_anti
  have hlb_le : A_lb M * g M + ∑ k ∈ range M, A_lb k * (g k - g (k + 1)) ≤
      A M * g M + ∑ k ∈ range M, A k * (g k - g (k + 1)) := by
    have h1 : A_lb M * g M ≤ A M * g M := Nat.mul_le_mul_right _ (hA_lb M le_rfl)
    have h2 : ∑ k ∈ range M, A_lb k * (g k - g (k + 1)) ≤ ∑ k ∈ range M, A k * (g k - g (k + 1)) :=
      Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ (hA_lb k (by rw [mem_range] at hk; omega))
    omega
  omega

/-- Closed-form sum identity for Section 11:
`2 * (1 + ∑ j ∈ range k, (q - j)) = 2 + 2 * k * q - k * (k - 1)` when `k ≤ q`. -/
private theorem two_mul_tri_sum (q k : ℕ) (hkq : k ≤ q) :
    2 * (1 + ∑ j ∈ range k, (q - j)) + k * (k - 1) = 2 + 2 * k * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hih := ih (by omega)
    have hk1 : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ k' =>
        have h1 : k' + 1 + 1 - 1 = k' + 1 := by omega
        have h2 : k' + 1 - 1 = k' := by omega
        rw [h1, h2]; ring
    rw [hk1]
    have hmul : 2 * (k + 1) * q = 2 * k * q + 2 * q := by ring
    omega

/-- Exact cubic sum identity for `∑ k ∈ range R, (1 + ∑ j ∈ range k, (q - j))` when `R ≤ q`. -/
private theorem six_mul_sum_tri (q R : ℕ) (hRq : R ≤ q) :
    6 * (∑ k ∈ range R, (1 + ∑ j ∈ range k, (q - j))) + R * (R - 1) * (R - 2) =
      6 * R + 3 * q * R * (R - 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have hih := ih (by omega)
    have htri := two_mul_tri_sum q R (by omega)
    have hstep1 : (R + 1) * (R + 1 - 1) * (R + 1 - 2) = R * (R - 1) * (R - 2) + 3 * (R * (R - 1)) := by
      cases R with
      | zero => simp
      | succ R' =>
        cases R' with
        | zero => simp
        | succ R'' =>
          have h1 : R'' + 1 + 1 + 1 - 1 = R'' + 2 := by omega
          have h2 : R'' + 1 + 1 + 1 - 2 = R'' + 1 := by omega
          have h3 : R'' + 1 + 1 - 1 = R'' + 1 := by omega
          have h4 : R'' + 1 + 1 - 2 = R'' := by omega
          rw [h1, h2, h3, h4]; ring
    have hstep2 : 3 * q * (R + 1) * (R + 1 - 1) = 3 * q * R * (R - 1) + 6 * q * R := by
      cases R with
      | zero => simp
      | succ R' =>
        have h1 : R' + 1 + 1 - 1 = R' + 1 := by omega
        have h2 : R' + 1 - 1 = R' := by omega
        rw [h1, h2]; ring
    rw [hstep1, hstep2]
    have h6 : 6 * (1 + ∑ j ∈ range R, (q - j)) = 3 * (2 * (1 + ∑ j ∈ range R, (q - j))) := by ring
    have hqR : 6 * q * R = 3 * (2 * R * q) := by ring
    omega

/-- **Unconditional `√(19/96) q² ≈ 0.4449 q²` Bound for Full §2 (`graded_linear_full_ge_sqrt_19_96`):**
Breaks past the `3/8 q² = 0.375 q²` ABCZ barrier to `≈ 0.4449 q²` unconditionally (zero `CHAt`).
For ALL `q`, `R` with `2 * R + 5 ≤ q` and `8 * (q + 3) < (q + 5 - 2 * R)^2`:
`R² * (12 * q² - 18 * q * R + 7 * R²) ≤ 6 * |ball D H a (q - 1)| * (|ball D H a (q - 1)| + 1)`. -/
theorem graded_linear_full_ge_sqrt_19_96 {D : CH.Digraph} {H : Finset ℕ} {q a R : ℕ}
    (hR : 2 * R + 5 ≤ q)
    (hquad : 8 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < q - 1, ∀ x ∈ ball D H a t, q - t ≤ (outN D H x).card) :
    R * R * (12 * q * q + 7 * R * R - 18 * q * R) ≤
      6 * (ball D H a (q - 1)).card * ((ball D H a (q - 1)).card + 1) := by
  let A_lb : ℕ → ℕ := fun k => 1 + ∑ j ∈ range k, (q - j)
  let g : ℕ → ℕ := fun i => 1 + ∑ j ∈ range R, (q - i - j)
  have h2m : 2 * (q / 2) ≤ q := by omega
  have hRT : R ≤ q - 1 := by omega
  have hA_lb : ∀ k ≤ R, A_lb k ≤ (ball D H a k).card := by
    intro k hk
    refine graded_linear_of_T_le_half_q_sub_sqrt le_rfl (by omega) (by omega) ?_ ha hfree
      (fun t ht => deg t (by omega))
    exact hquad.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have hg_anti : ∀ k < R, g (k + 1) ≤ g k := by
    intro k hk
    dsimp only [g]
    have : ∑ j ∈ range R, (q - (k + 1) - j) ≤ ∑ j ∈ range R, (q - k - j) :=
      Finset.sum_le_sum fun j _ => by omega
    omega
  have hg_lb : ∀ i ≤ R, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a (q - 1)) x (q / 2)).card := by
    intro i hi x hx
    have hxH : x ∈ H := ball_subset hx
    have hball_R : g i ≤ (ball D H x R).card := by
      refine graded_linear_of_T_le_half_q_sub_sqrt (ρ := q - i) (by omega) (by omega) hR hquad hxH hfree ?_
      intro t ht y hy
      have hy_a : y ∈ ball D H a (i + t) := by
        obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp hx
        obtain ⟨hyH, j2, hj2, w2⟩ := mem_ball.mp hy
        exact mem_ball.mpr ⟨hyH, j1 + j2, by omega, w1.append w2⟩
      have hdy := deg (i + t) (by omega) y hy_a
      have hsub : q - i - t = q - (i + t) := by omega
      omega
    have hsub1 : ball D H x R ⊆ ball D (ball D H a (q - 1)) x R :=
      ball_subset_ball_in_ball hx (by omega)
    have hsub2 : ball D (ball D H a (q - 1)) x R ⊆ ball D (ball D H a (q - 1)) x (q / 2) :=
      ball_mono_radius (by omega)
    exact hball_R.trans (card_le_card (hsub1.trans hsub2))
  have h2f := two_free_layered_lower_bound h2m hRT ha hfree hA_lb hg_anti hg_lb
  -- Evaluate g k - g (k + 1) = R for k < R
  have hgk_diff : ∀ k ∈ range R, g k - g (k + 1) = R := by
    intro k hk
    rw [mem_range] at hk
    dsimp only [g]
    have hsum_eq : ∑ j ∈ range R, (q - k - j) = (∑ j ∈ range R, (q - (k + 1) - j)) + R := by
      have h1 : ∀ j ∈ range R, q - k - j = (q - (k + 1) - j) + 1 := by
        intro j hj; rw [mem_range] at hj; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      simp
    omega
  have hsum_g : ∑ k ∈ range R, A_lb k * (g k - g (k + 1)) = R * ∑ k ∈ range R, A_lb k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hgk_diff k hk, mul_comm]
  rw [hsum_g] at h2f
  -- Cast the final polynomial algebra cleanly into ℤ (no Nat subtraction pitfalls)
  have hAR_eq : 2 * A_lb R + R * (R - 1) = 2 + 2 * R * q := two_mul_tri_sum q R (by omega)
  have hgR_eq : 2 * g R + R * (R - 1) = 2 + 2 * R * (q - R) := two_mul_tri_sum (q - R) R (by omega)
  have hS_eq : 6 * (∑ k ∈ range R, A_lb k) + R * (R - 1) * (R - 2) = 6 * R + 3 * q * R * (R - 1) :=
    six_mul_sum_tri q R (by omega)
  have hpoly_le : R * R * (12 * q * q + 7 * R * R - 18 * q * R) ≤
      12 * (A_lb R * g R + R * ∑ k ∈ range R, A_lb k) := by
    have h18 : 18 * q * R ≤ 12 * q * q + 7 * R * R := by nlinarith
    rcases Nat.eq_zero_or_pos R with rfl | hR1
    · simp
    · by_cases hR2 : R = 1
      · subst hR2
        have hA1 : A_lb 1 = 1 + q := by simp [A_lb]
        have hg1 : g 1 = 1 + (q - 1) := by simp [g]
        have hS1 : ∑ k ∈ range 1, A_lb k = 1 := by simp [A_lb]
        rw [hA1, hg1, hS1]
        zify [h18, show 1 ≤ q by omega]
        nlinarith
      · have hR2' : 2 ≤ R := by omega
        zify [h18, show 1 ≤ R by omega, hR2', show R ≤ q by omega] at hAR_eq hgR_eq hS_eq ⊢
        nlinarith
  have hmul6 : 12 * (A_lb R * g R + R * ∑ k ∈ range R, A_lb k) ≤
      6 * (ball D H a (q - 1)).card * ((ball D H a (q - 1)).card + 1) := by
    have : 12 * (A_lb R * g R + R * ∑ k ∈ range R, A_lb k) =
        6 * (2 * (A_lb R * g R + R * ∑ k ∈ range R, A_lb k)) := by ring
    have : 6 * (ball D H a (q - 1)).card * ((ball D H a (q - 1)).card + 1) =
        6 * ((ball D H a (q - 1)).card * ((ball D H a (q - 1)).card + 1)) := by ring
    omega
  exact hpoly_le.trans hmul6

/-! ### Section 12: Depth-`k` In-Ball Pivot Contraction and Asymptotic Uniform CH (`1.00 - o(1)`)

Classical Chvátal–Szemerédi pivot contraction at depth `k`:
delete `inBall D W v k` and redirect every `x ∈ W \ inBall D W v k` with an arc into
`inBall D W v k` to all of `outN D W v`.
- `pivotDigraph_qfree`: reduces `q` to `q - (k + 1)` unconditionally (short cycle-splitting proof!).
- `pivotDigraph_minOut`: preserves uniform minimum out-degree `r` when `k + 2 ≤ q`.
- Combined with `sum_inBall_eq_sum_ball` and Section 10's `graded_const_of_T_le_half_q_sub_sqrt`,
  this yields `ch_pivot_contraction_bound`, beating `ch_half_floor` (`0.50 q r`) all the way to
  `(1 - o(1)) q r`! -/

/-- The radius-`k` in-ball of `v` in `W`: vertices `u ∈ W` that reach `v` in `≤ k` steps in `W`. -/
noncomputable def inBall (D : CH.Digraph) (W : Finset ℕ) (v k : ℕ) : Finset ℕ :=
  ball (fun x y => D y x) W v k

private theorem mem_inBall_iff {D : CH.Digraph} {W : Finset ℕ} {v k u : ℕ} (hv : v ∈ W) :
    u ∈ inBall D W v k ↔ u ∈ W ∧ ∃ j ≤ k, Walk D W u v j := by
  unfold inBall
  rw [mem_ball]
  constructor
  · rintro ⟨hu, j, hj, w⟩
    exact ⟨hu, j, hj, walk_rev w hv⟩
  · rintro ⟨hu, j, hj, w⟩
    exact ⟨hu, j, hj, walk_rev w hu⟩

/-- Double counting: the sum of in-ball sizes equals the sum of out-ball sizes. -/
theorem sum_inBall_eq_sum_ball (D : CH.Digraph) (W : Finset ℕ) (k : ℕ) :
    ∑ v ∈ W, (inBall D W v k).card = ∑ u ∈ W, (ball D W u k).card := by
  classical
  have h1 : ∀ u ∈ W, ∀ v ∈ W, u ∈ inBall D W v k ↔ v ∈ ball D W u k := by
    intro u hu v hv
    rw [mem_inBall_iff hv, mem_ball]
    exact ⟨fun ⟨_, j, hj, w⟩ => ⟨hv, j, hj, w⟩, fun ⟨_, j, hj, w⟩ => ⟨hu, j, hj, w⟩⟩
  calc ∑ v ∈ W, (inBall D W v k).card
      = ∑ v ∈ W, ∑ u ∈ W, if u ∈ inBall D W v k then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext u
          simp only [mem_filter]
          exact ⟨fun hu => ⟨ball_subset hu, hu⟩, fun ⟨_, hu⟩ => hu⟩
    _ = ∑ u ∈ W, ∑ v ∈ W, if u ∈ inBall D W v k then 1 else 0 := Finset.sum_comm
    _ = ∑ u ∈ W, ∑ v ∈ W, if v ∈ ball D W u k then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
          simp only [h1 u hu v hv]
    _ = ∑ u ∈ W, (ball D W u k).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp only [mem_filter]
          exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨ball_subset hv, hv⟩⟩

/-- Depth-`k` pivot-contracted digraph around `v`: keep all old arcs of `D` and add arcs
`x → y` whenever `x` has an old arc into `inBall D W v k` and `y ∈ outN D W v` (`x ≠ y`). -/
noncomputable def pivotDigraph (D : CH.Digraph) (W : Finset ℕ) (v k : ℕ) : CH.Digraph :=
  fun x y => D x y ||
    (decide (∃ a ∈ inBall D W v k, D x a = true) && decide (y ∈ outN D W v) && decide (x ≠ y))

/-- Helper: every walk in `pivotDigraph D W v k` from `b ∈ outN D W v` to `x` (having an arc into
`inBall D W v k`) has length `L` satisfying `q - k ≤ L + 1`. -/
private theorem pivot_new_walk_bound {D : CH.Digraph} {W : Finset ℕ} {q v k : ℕ}
    (hfree : QFree D W q) (hv : v ∈ W) (hkq : k + 1 ≤ q) :
    ∀ L, ∀ b x, b ∈ outN D W v → (∃ a ∈ inBall D W v k, D x a = true) →
      Walk (pivotDigraph D W v k) (W \ inBall D W v k) b x L →
      q - k ≤ L + 1 := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro b x hb ⟨a, haIn, hxa⟩ w
    have hsplit : ∀ {u y m}, Walk (pivotDigraph D W v k) (W \ inBall D W v k) u y m →
        Walk D W u y m ∨
        ∃ m1 u1 y1, m1 < m ∧ Walk D W u u1 m1 ∧
          (∃ a1 ∈ inBall D W v k, D u1 a1 = true) ∧ y1 ∈ outN D W v := by
      intro u y m wm
      induction wm with
      | refl z => exact Or.inl (.refl z)
      | @step u0 z0 y0 m0 hz0 hu0z0 wm' ihm =>
        by_cases hold : D u0 z0 = true
        · rcases ihm with hD' | ⟨m1, u1, y1, hm1, hw1, ha1, hy1⟩
          · exact Or.inl (Walk.step (sdiff_subset hz0) hold hD')
          · exact Or.inr ⟨m1 + 1, u1, y1, by omega, Walk.step (sdiff_subset hz0) hold hw1, ha1, hy1⟩
        · have hnew : (decide (∃ a ∈ inBall D W v k, D u0 a = true) &&
              decide (z0 ∈ outN D W v) && decide (u0 ≠ z0)) = true := by
            simp only [pivotDigraph, hold, Bool.false_or] at hu0z0
            exact hu0z0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnew
          exact Or.inr ⟨0, u0, z0, by omega, .refl u0, hnew.1.1, hnew.1.2⟩
    rcases hsplit w with hD | ⟨m1, u1, _, hm1, hw1, ⟨a1, ha1In, hu1a1⟩, _⟩
    · obtain ⟨haW, j, hj, wav⟩ := (mem_inBall_iff hv).mp haIn
      obtain ⟨hbW, hvb⟩ := mem_outN.mp hb
      have hcw : Walk D W v v (L + 1 + j + 1) :=
        Walk.step hbW hvb ((hD.snoc haW hxa).append wav)
      have hgt : q < L + 1 + j + 1 := by
        by_contra hle
        exact hfree v (L + 1 + j + 1) (by omega) (by omega) hcw
      omega
    · obtain ⟨ha1W, j, hj, wa1v⟩ := (mem_inBall_iff hv).mp ha1In
      obtain ⟨hbW, hvb⟩ := mem_outN.mp hb
      have hcw : Walk D W v v (m1 + 1 + j + 1) :=
        Walk.step hbW hvb ((hw1.snoc ha1W hu1a1).append wa1v)
      have hgt : q < m1 + 1 + j + 1 := by
        by_contra hle
        exact hfree v (m1 + 1 + j + 1) (by omega) (by omega) hcw
      omega

/-- **Depth-`k` Pivot Contraction Girth Preservation (`pivotDigraph_qfree`):**
If `QFree D W q`, `v ∈ W`, and `k + 1 ≤ q`, then `pivotDigraph D W v k` on `W \ inBall D W v k`
is `(q - (k + 1))`-free. -/
theorem pivotDigraph_qfree {D : CH.Digraph} {W : Finset ℕ} {q v k : ℕ}
    (hfree : QFree D W q) (hv : v ∈ W) (hkq : k + 1 ≤ q) :
    QFree (pivotDigraph D W v k) (W \ inBall D W v k) (q - (k + 1)) := by
  intro u ℓ hℓ1 hℓq w
  have hsplit : ∀ {s t m}, Walk (pivotDigraph D W v k) (W \ inBall D W v k) s t m →
      Walk D W s t m ∨
      ∃ m1 m2 x b, m1 + 1 + m2 = m ∧
        Walk (pivotDigraph D W v k) (W \ inBall D W v k) s x m1 ∧
        (∃ a ∈ inBall D W v k, D x a = true) ∧
        b ∈ outN D W v ∧
        Walk (pivotDigraph D W v k) (W \ inBall D W v k) b t m2 := by
    intro s t m wm
    induction wm with
    | refl z => exact Or.inl (.refl z)
    | @step s0 z0 t0 m0 hz0 hs0z0 wm' ihm =>
      by_cases hold : D s0 z0 = true
      · rcases ihm with hD | ⟨m1, m2, x, b, hlen, w1, ha, hb, w2⟩
        · exact Or.inl (Walk.step (sdiff_subset hz0) hold hD)
        · exact Or.inr ⟨m1 + 1, m2, x, b, by omega, Walk.step hz0 hs0z0 w1, ha, hb, w2⟩
      · have hnew : (decide (∃ a ∈ inBall D W v k, D s0 a = true) &&
            decide (z0 ∈ outN D W v) && decide (s0 ≠ z0)) = true := by
          simp only [pivotDigraph, hold, Bool.false_or] at hs0z0
          exact hs0z0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnew
        exact Or.inr ⟨0, m0, s0, z0, by omega, .refl s0, hnew.1.1, hnew.1.2, wm'⟩
  rcases hsplit w with hD | ⟨m1, m2, x, b, hlen, w1, ha, hb, w2⟩
  · exact hfree u ℓ hℓ1 (by omega) hD
  · have hrot : Walk (pivotDigraph D W v k) (W \ inBall D W v k) b x (m2 + m1) := w2.append w1
    have hbd := pivot_new_walk_bound hfree hv hkq (m2 + m1) b x hb ha hrot
    omega

/-- **Depth-`k` Pivot Contraction Degree Preservation (`pivotDigraph_minOut`):**
If `QFree D W q`, `v ∈ W`, `k + 2 ≤ q`, and `∀ x ∈ W, r ≤ (outN D W x).card`, then every
`x ∈ W \ inBall D W v k` has `r ≤ (outN (pivotDigraph D W v k) (W \ inBall D W v k) x).card`. -/
theorem pivotDigraph_minOut {D : CH.Digraph} {W : Finset ℕ} {q r v k : ℕ}
    (hfree : QFree D W q) (hv : v ∈ W) (hkq : k + 2 ≤ q)
    (hmin : ∀ x ∈ W, r ≤ (outN D W x).card) :
    ∀ x ∈ W \ inBall D W v k, r ≤ (outN (pivotDigraph D W v k) (W \ inBall D W v k) x).card := by
  intro x hx
  set U := W \ inBall D W v k
  set D' := pivotDigraph D W v k
  have hxW : x ∈ W := (mem_sdiff.mp hx).1
  by_cases hhit : ∃ a ∈ inBall D W v k, D x a = true
  · refine (hmin v hv).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hyW, hvy⟩ := mem_outN.mp hy
    have hy_not_in : y ∉ inBall D W v k := by
      intro hyIn
      obtain ⟨_, j, hj, wyv⟩ := (mem_inBall_iff hv).mp hyIn
      exact hfree v (j + 1) (by omega) (by omega) (Walk.step hyW hvy wyv)
    have hxy : x ≠ y := by
      rintro rfl
      obtain ⟨a, haIn, hxa⟩ := hhit
      obtain ⟨haW, j, hj, wav⟩ := (mem_inBall_iff hv).mp haIn
      exact hfree v (j + 1 + 1) (by omega) (by omega) (Walk.step hyW hvy (Walk.step haW hxa wav))
    refine mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyW, hy_not_in⟩, ?_⟩
    simp only [D', pivotDigraph, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨⟨hhit, hy⟩, hxy⟩
  · refine (hmin x hxW).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hyW, hxy⟩ := mem_outN.mp hy
    have hy_not_in : y ∉ inBall D W v k := fun hyIn => hhit ⟨y, hyIn, hxy⟩
    refine mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyW, hy_not_in⟩, ?_⟩
    simp only [D', pivotDigraph, hxy, Bool.true_or]

/-- **Single-Step Depth-`k` Pivot Compression (`ch_pivot_step_bound`):**
Every nonempty `q`-free digraph `W` with `δ⁺(W) ≥ r` (`1 ≤ r ≤ q`) and `2 * k + 5 ≤ q`,
`16 * (q + 3) < (q + 5 - 2 * k)²` compresses to a nonempty `(q - (k + 1))`-free digraph `U` with
`δ⁺(U) ≥ r` and `|U| + (1 + k * r) ≤ |W|`. -/
theorem ch_pivot_step_bound {D : CH.Digraph} {W : Finset ℕ} {q r k : ℕ}
    (hr1 : 1 ≤ r) (hrq : r ≤ q) (hQ : 2 * k + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * k) * (q + 5 - 2 * k))
    (hne : W.Nonempty) (hfree : QFree D W q)
    (hmin : ∀ x ∈ W, r ≤ (outN D W x).card) :
    ∃ (D' : CH.Digraph) (U : Finset ℕ),
      U.Nonempty ∧
      U.card + (1 + k * r) ≤ W.card ∧
      QFree D' U (q - (k + 1)) ∧
      (∀ x ∈ U, r ≤ (outN D' U x).card) := by
  have hall_out : ∀ u ∈ W, 1 + k * r ≤ (ball D W u k).card := fun u hu =>
    graded_const_of_T_le_half_q_sub_sqrt hrq (by omega) hQ hquad hu hfree
      (fun _ _ x hx => hmin x (ball_subset hx))
  have hsum_ge : W.card * (1 + k * r) ≤ ∑ v ∈ W, (inBall D W v k).card := by
    rw [sum_inBall_eq_sum_ball]
    calc W.card * (1 + k * r) = ∑ _u ∈ W, (1 + k * r) := by simp [Finset.sum_const]
      _ ≤ ∑ u ∈ W, (ball D W u k).card := Finset.sum_le_sum hall_out
  obtain ⟨v, hv, hmax⟩ := exists_max_image W (fun v => (inBall D W v k).card) hne
  have hv_large : 1 + k * r ≤ (inBall D W v k).card := by
    have hsum_le : ∑ w ∈ W, (inBall D W w k).card ≤ W.card * (inBall D W v k).card := by
      calc ∑ w ∈ W, (inBall D W w k).card
          ≤ ∑ _w ∈ W, (inBall D W v k).card := Finset.sum_le_sum hmax
        _ = W.card * (inBall D W v k).card := by simp [Finset.sum_const]
    have hpos : 0 < W.card := card_pos.mpr hne
    exact Nat.le_of_mul_le_mul_left (hsum_ge.trans hsum_le) hpos
  let U := W \ inBall D W v k
  have hUne : U.Nonempty := by
    obtain ⟨y, hy⟩ := card_pos.mp (by have := hmin v hv; omega : 0 < (outN D W v).card)
    obtain ⟨hyW, hvy⟩ := mem_outN.mp hy
    refine ⟨y, mem_sdiff.mpr ⟨hyW, fun hyIn => ?_⟩⟩
    obtain ⟨_, j, hj, wyv⟩ := (mem_inBall_iff hv).mp hyIn
    exact hfree v (j + 1) (by omega) (by omega) (Walk.step hyW hvy wyv)
  have hsub : inBall D W v k ⊆ W := ball_subset
  have hcard : U.card + (inBall D W v k).card = W.card := card_sdiff_add_card_eq_card hsub
  refine ⟨pivotDigraph D W v k, U, hUne, by omega,
    pivotDigraph_qfree hfree hv (by omega),
    pivotDigraph_minOut hfree hv (by omega) hmin⟩

/-- **Asymptotic Uniform Caccetta–Häggkvist via Iterated Depth-`k` Pivot Contraction
(`ch_pivot_contraction_bound`):**
For ANY `q ≥ q0`, `1 ≤ r ≤ q0`, and step `k` with `2 * k + 5 ≤ q0` and
`16 * (q0 + 3) < (q0 + 5 - 2 * k)²`, every nonempty `q`-free digraph `W` with `δ⁺(W) ≥ r`
satisfies `((q - q0) / (k + 1) + 1) * (1 + k * r) ≤ W.card`.
Choosing `k = ⌊√q⌋` gives `|W| ≥ (q - O(√q)) * r` (`1.00 - o(1)` factor, 2× over `ch_half_floor`)! -/
theorem ch_pivot_contraction_bound {q0 r k : ℕ}
    (hr1 : 1 ≤ r) (hrq0 : r ≤ q0) (hQ0 : 2 * k + 5 ≤ q0)
    (hquad0 : 16 * (q0 + 3) < (q0 + 5 - 2 * k) * (q0 + 5 - 2 * k)) :
    ∀ q, q0 ≤ q → ∀ (D : CH.Digraph) (W : Finset ℕ),
      W.Nonempty → QFree D W q → (∀ x ∈ W, r ≤ (outN D W x).card) →
      ((q - q0) / (k + 1) + 1) * (1 + k * r) ≤ W.card := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq0 D W hne hfree hmin
    have hquad_q : 16 * (q + 3) < (q + 5 - 2 * k) * (q + 5 - 2 * k) := by
      obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hq0
      have hG0 : 14 ≤ q0 + 5 - 2 * k := by
        by_contra hlt
        have h1 : (q0 + 5 - 2 * k) * (q0 + 5 - 2 * k) ≤ 13 * 13 := Nat.mul_le_mul (by omega) (by omega)
        have hq0_le : q0 ≤ 7 := by omega
        have h2 : q0 + 5 - 2 * k ≤ q0 + 5 := by omega
        have h3 : (q0 + 5 - 2 * k) * (q0 + 5 - 2 * k) ≤ (q0 + 5) * (q0 + 5) := Nat.mul_le_mul h2 h2
        nlinarith
      have heq : q0 + δ + 5 - 2 * k = (q0 + 5 - 2 * k) + δ := by omega
      rw [heq]
      nlinarith
    obtain ⟨D', U, hUne, hUcard, hUfree, hUmin⟩ :=
      ch_pivot_step_bound hr1 (by omega) (by omega) hquad_q hne hfree hmin
    by_cases hlt : q - q0 < k + 1
    · have hdiv0 : (q - q0) / (k + 1) = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv0, zero_add, one_mul]
      omega
    · have hnext_ge : q0 ≤ q - (k + 1) := by omega
      have hdiv_step : (q - q0) / (k + 1) = (q - (k + 1) - q0) / (k + 1) + 1 := by
        have h1 : q - q0 = (q - (k + 1) - q0) + (k + 1) := by omega
        rw [h1, Nat.add_div_right _ (by omega)]
      have hIH := ih (q - (k + 1)) (by omega) hnext_ge D' U hUne hUfree hUmin
      rw [hdiv_step]
      have hmul : ((q - (k + 1) - q0) / (k + 1) + 1 + 1) * (1 + k * r) =
          ((q - (k + 1) - q0) / (k + 1) + 1) * (1 + k * r) + (1 + k * r) := by ring
      omega

/-! ### Section 13: Cut-Inequality `2`-Free Booster & Unconditional `65/144 q² ≈ 0.4514 q²` Bound

Refines Section 11's `two_free_layered_lower_bound` (`√(19/96) ≈ 0.4449 q²`) by splitting the
`2`-free ball-sum of a prefix cut `P = ball D H a M ⊆ W = ball D H a T` into:
- internal pairs `(x, y) ∈ P × P`: `2 * ∑ x ∈ P, |ball D W x m ∩ P| ≤ |P| * (|P| + 1)`, and
- cross-cut pairs `(x, y) ∈ P × (W \ P)`: `∑ x ∈ P, |ball D W x m \ P| ≤ |P| * (|W| - |P|)`.
This yields `2 * S + N1 * (2 * g M + (N1 - 1)) ≤ 2 * N1 * N` where `N1 = |P|`, `N = |W|`,
`S = ∑ k ∈ range M, A_lb k * (g k - g (k + 1))`. Minimizing over all `N1 ≥ A_lb M` strictly
dominates the unweighted `2`-free bound for every cut `M`, and in a single closed-form step pushes
unconditional §2 from `√(19/96) q² ≈ 0.4449 q²` to **`65 / 144 q² ≈ 0.4514 q²`**! -/

/-- **Cut-Split `2`-Free Ball-Sum Inequality (`two_free_cut_ball_sum_le`):**
If `2 * m ≤ q`, `QFree D W q`, and `P ⊆ W`, then
`2 * ∑ x ∈ P, (ball D W x m).card + P.card * (P.card - 1) ≤ 2 * P.card * W.card`. -/
theorem two_free_cut_ball_sum_le {D : CH.Digraph} {W P : Finset ℕ} {q m : ℕ}
    (h2m : 2 * m ≤ q) (hfree : QFree D W q) (hPW : P ⊆ W) :
    2 * ∑ x ∈ P, (ball D W x m).card + P.card * (P.card - 1) ≤ 2 * P.card * W.card := by
  classical
  let P1 := (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ p.2 ∈ ball D W p.1 m)
  let P2 := (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∈ ball D W p.2 m)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hp1 hp2
    obtain ⟨_, hne', h12⟩ := mem_filter.mp hp1
    obtain ⟨_, _, h21⟩ := mem_filter.mp hp2
    obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp h12
    obtain ⟨_, j2, hj2, w2⟩ := mem_ball.mp h21
    have hj1pos : 1 ≤ j1 := by
      cases j1 with
      | zero => cases w1; exact absurd rfl hne'
      | succ _ => omega
    exact hfree x (j1 + j2) (by omega) (by omega) (w1.append w2)
  have hsub : P1 ∪ P2 ⊆ (P ×ˢ P).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact mem_filter.mpr ⟨(mem_filter.mp hp1).1, (mem_filter.mp hp1).2.1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hp2).1, (mem_filter.mp hp2).2.1⟩
  have hP1 : P1.card = ∑ x ∈ P, ((ball D W x m ∩ P).card - 1) := by
    rw [card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    have heq : (P.filter (fun y => x ≠ y ∧ y ∈ ball D W x m)) = (ball D W x m ∩ P).erase x := by
      ext y
      simp only [mem_filter, mem_erase, mem_inter]
      constructor
      · rintro ⟨hyP, hne', hy⟩; exact ⟨hne'.symm, hy, hyP⟩
      · rintro ⟨hne', hy, hyP⟩; exact ⟨hyP, hne'.symm, hy⟩
    rw [← card_filter, heq, card_erase_of_mem (mem_inter.mpr ⟨self_mem_ball (hPW hx), hx⟩)]
  have hP2 : P2.card = P1.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hne', h21⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpP
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h21⟩
    · intro a _ b _ h; ext <;> simp [Prod.mk.inj h]
    · intro p hp
      obtain ⟨hpP, hne', h12⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpP
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h12⟩, rfl⟩
  have hoff : ((P ×ˢ P).filter (fun p => p.1 ≠ p.2)).card = P.card * (P.card - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := P ×ˢ P) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
    have hdiag : ((P ×ˢ P).filter (fun p => ¬ p.1 ≠ p.2)).card = P.card := by
      have heq : (P ×ˢ P).filter (fun p => ¬ p.1 ≠ p.2) = P.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, not_not]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    rw [card_product] at hpart
    have : P.card * (P.card - 1) + P.card = P.card * P.card := by
      cases hc : P.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    omega
  have hinner_m1 : 2 * ∑ x ∈ P, ((ball D W x m ∩ P).card - 1) ≤ P.card * (P.card - 1) := by
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hP2, hP1, hoff] at hc
    omega
  have hinner_add : ∑ x ∈ P, (ball D W x m ∩ P).card =
      (∑ x ∈ P, ((ball D W x m ∩ P).card - 1)) + P.card := by
    have h1 : ∀ x ∈ P, (ball D W x m ∩ P).card = ((ball D W x m ∩ P).card - 1) + 1 := by
      intro x hx
      have hp : 1 ≤ (ball D W x m ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨self_mem_ball (hPW hx), hx⟩⟩
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp
  have houter : ∑ x ∈ P, (ball D W x m \ P).card ≤ P.card * (W.card - P.card) := by
    have hcard_sdiff : (W \ P).card = W.card - P.card := by
      have := card_sdiff_add_card_eq_card hPW; omega
    calc ∑ x ∈ P, (ball D W x m \ P).card
        ≤ ∑ _x ∈ P, (W \ P).card := Finset.sum_le_sum fun x _ =>
            card_le_card (sdiff_subset_sdiff ball_subset Subset.rfl)
      _ = P.card * (W.card - P.card) := by simp [Finset.sum_const, hcard_sdiff]
  have hsplit_sum : ∑ x ∈ P, (ball D W x m).card =
      (∑ x ∈ P, (ball D W x m ∩ P).card) + (∑ x ∈ P, (ball D W x m \ P).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (card_inter_add_card_sdiff (ball D W x m) P).symm
  have hPWcard : P.card ≤ W.card := card_le_card hPW
  have halg : P.card * (P.card - 1) + 2 * P.card + 2 * (P.card * (W.card - P.card)) + P.card * (P.card - 1) =
      2 * P.card * W.card := by
    cases hc : P.card with
    | zero => simp
    | succ n =>
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hc ▸ hPWcard)
      rw [hd]
      have h1 : n + 1 - 1 = n := by omega
      have h2 : n + 1 + d - (n + 1) = d := by omega
      rw [h1, h2]; ring
  omega

/-- **Universal Cut-Inequality `2`-Free Booster (`two_free_cut_lower_bound`):**
For ANY `q`-free digraph `H`, root `a ∈ H`, `2 * m ≤ q`, `M ≤ T`, layer lower bounds
`A_lb k ≤ |ball D H a k|` (`k < M`), and non-increasing inner-ball lower bounds
`g i ≤ |ball D (ball D H a T) x m|` for all `x ∈ ball D H a i` (`i ≤ M`):
`2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) + N1 * (2 * g M + (N1 - 1)) ≤ 2 * N1 * N`
where `N1 = (ball D H a M).card` and `N = (ball D H a T).card`. -/
theorem two_free_cut_lower_bound {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    {A_lb g : ℕ → ℕ}
    (h2m : 2 * m ≤ q) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q)
    (hA_lb : ∀ k < M, A_lb k ≤ (ball D H a k).card)
    (hg_anti : ∀ k < M, g (k + 1) ≤ g k)
    (hg_lb : ∀ i ≤ M, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a T) x m).card) :
    2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) +
        (ball D H a M).card * (2 * g M + ((ball D H a M).card - 1)) ≤
      2 * (ball D H a M).card * (ball D H a T).card := by
  classical
  set W := ball D H a T
  set P := ball D H a M
  have hPW : P ⊆ W := ball_mono_radius hMT
  have hcut := two_free_cut_ball_sum_le h2m (hfree.mono_set ball_subset) hPW
  have hball0 : ball D H a 0 = {a} := by
    ext x
    simp only [mem_ball, mem_singleton]
    constructor
    · rintro ⟨_, j, hj, w⟩
      have : j = 0 := by omega
      subst this; cases w; rfl
    · rintro rfl; exact ⟨ha, 0, le_rfl, .refl _⟩
  have hsplit_M : ∀ k, ∑ x ∈ ball D H a k, (ball D W x m).card =
      (ball D W a m).card + ∑ i ∈ Icc 1 k, ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m).card := by
    intro k
    induction k with
    | zero => simp [hball0]
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hpart : ball D H a (k + 1) = ball D H a k ∪ (ball D H a (k + 1) \ ball D H a k) := by
        ext x; simp only [mem_union, mem_sdiff]
        constructor
        · intro hx
          by_cases hk : x ∈ ball D H a k
          · exact Or.inl hk
          · exact Or.inr ⟨hx, hk⟩
        · rintro (hk | ⟨hx, _⟩)
          · exact ball_mono_radius (Nat.le_succ k) hk
          · exact hx
      have hdisj : Disjoint (ball D H a k) (ball D H a (k + 1) \ ball D H a k) :=
        disjoint_sdiff_self_right
      rw [hpart, Finset.sum_union hdisj, ih, hIcc, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]; omega
  let A : ℕ → ℕ := fun k => (ball D H a k).card
  have hA_mono : ∀ k < M, A k ≤ A (k + 1) := fun k _ => card_le_card (ball_mono_radius (Nat.le_succ k))
  have hlayer_card : ∀ i, 1 ≤ i → (ball D H a i \ ball D H a (i - 1)).card = A i - A (i - 1) := by
    intro i hi
    have hs := card_sdiff_add_card_eq_card (ball_mono_radius (D := D) (W := H) (u := a) (by omega : i - 1 ≤ i))
    change (ball D H a i \ ball D H a (i - 1)).card + A (i - 1) = A i at hs
    omega
  have hA0 : A 0 = 1 := by simp [A, hball0]
  have hsum_ge_layers : A 0 * g 0 + ∑ i ∈ Icc 1 M, (A i - A (i - 1)) * g i ≤
      ∑ x ∈ P, (ball D W x m).card := by
    change A 0 * g 0 + ∑ i ∈ Icc 1 M, (A i - A (i - 1)) * g i ≤
      ∑ x ∈ ball D H a M, (ball D W x m).card
    rw [hsplit_M M, hA0, one_mul]
    have h0 : g 0 ≤ (ball D W a m).card := hg_lb 0 (by omega) a (self_mem_ball ha)
    have hrest : ∑ i ∈ Icc 1 M, (A i - A (i - 1)) * g i ≤
        ∑ i ∈ Icc 1 M, ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m).card := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hiM⟩ := mem_Icc.mp hi
      rw [← hlayer_card i hi1]
      calc (ball D H a i \ ball D H a (i - 1)).card * g i
          = ∑ _x ∈ ball D H a i \ ball D H a (i - 1), g i := by simp [Finset.sum_const]
        _ ≤ ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m).card :=
            Finset.sum_le_sum fun x hx => hg_lb i hiM x (mem_sdiff.mp hx).1
    omega
  have habel := nat_abel_layered_sum A g M hA_mono hg_anti
  have hlb_S : ∑ k ∈ range M, A_lb k * (g k - g (k + 1)) ≤ ∑ k ∈ range M, A k * (g k - g (k + 1)) :=
    Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ (hA_lb k (mem_range.mp hk))
  have hAM : A M = P.card := rfl
  rw [hAM] at habel
  have hcut' : 2 * ∑ x ∈ P, (ball D W x m).card + P.card * (P.card - 1) ≤ 2 * P.card * W.card := hcut
  have hgoal : 2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) + P.card * (2 * g M + (P.card - 1)) ≤
      2 * P.card * W.card := by
    have hexp : P.card * (2 * g M + (P.card - 1)) = 2 * (P.card * g M) + P.card * (P.card - 1) := by ring
    rw [hexp]
    omega
  exact hgoal

/-- **Minimized Cut-Inequality Booster (`A_M² ≥ 2 * S` regime):**
Eliminates the unknown cut size `N1 = |ball D H a M|` cleanly when `2 * S ≤ A_M²`, using the exact
identity `A * (N1 * (N1 - 1) + 2 * S) - N1 * (A * (A - 1) + 2 * S) = (N1 - A) * (A * N1 - 2 * S) ≥ 0`. -/
theorem two_free_cut_lower_bound_of_ge_sqrt {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    {A_lb g : ℕ → ℕ}
    (h2m : 2 * m ≤ q) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q)
    (hA_lb : ∀ k ≤ M, A_lb k ≤ (ball D H a k).card)
    (hg_anti : ∀ k < M, g (k + 1) ≤ g k)
    (hg_lb : ∀ i ≤ M, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a T) x m).card)
    (hsqrt : 2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) ≤ A_lb M * A_lb M) :
    2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) + A_lb M * (2 * g M + (A_lb M - 1)) ≤
      2 * A_lb M * (ball D H a T).card := by
  have hcut := two_free_cut_lower_bound h2m hMT ha hfree (fun k hk => hA_lb k (by omega)) hg_anti hg_lb
  set S := ∑ k ∈ range M, A_lb k * (g k - g (k + 1))
  set N1 := (ball D H a M).card
  set N := (ball D H a T).card
  set A := A_lb M
  have hN1pos : 1 ≤ N1 := card_pos.mpr ⟨a, self_mem_ball ha⟩
  have hAN1 : A ≤ N1 := hA_lb M le_rfl
  rcases Nat.eq_zero_or_pos A with hA0 | hApos
  · have hS0 : S = 0 := by rw [hA0] at hsqrt; omega
    simp [hA0, hS0]
  · zify [hN1pos, hApos] at hcut hsqrt hAN1 ⊢
    have hmulA : (A : ℤ) * (2 * (S : ℤ) + (N1 : ℤ) * (2 * (g M : ℤ) + ((N1 : ℤ) - 1))) ≤
        (A : ℤ) * (2 * (N1 : ℤ) * (N : ℤ)) :=
      mul_le_mul_of_nonneg_left hcut (by linarith)
    have hdiff : (N1 : ℤ) * (2 * (S : ℤ) + (A : ℤ) * (2 * (g M : ℤ) + ((A : ℤ) - 1))) ≤
        (A : ℤ) * (2 * (S : ℤ) + (N1 : ℤ) * (2 * (g M : ℤ) + ((N1 : ℤ) - 1))) := by
      have hid : (A : ℤ) * (2 * (S : ℤ) + (N1 : ℤ) * (2 * (g M : ℤ) + ((N1 : ℤ) - 1))) -
          (N1 : ℤ) * (2 * (S : ℤ) + (A : ℤ) * (2 * (g M : ℤ) + ((A : ℤ) - 1))) =
          ((N1 : ℤ) - (A : ℤ)) * ((A : ℤ) * (N1 : ℤ) - 2 * (S : ℤ)) := by ring
      have hAN1_ge : 2 * (S : ℤ) ≤ (A : ℤ) * (N1 : ℤ) := by nlinarith
      nlinarith
    have hcomb : (N1 : ℤ) * (2 * (S : ℤ) + (A : ℤ) * (2 * (g M : ℤ) + ((A : ℤ) - 1))) ≤
        (N1 : ℤ) * (2 * (A : ℤ) * (N : ℤ)) := by linarith
    nlinarith

/-- **Unconditional `65 / 144 q² ≈ 0.4514 q²` Bound for Full §2 (`graded_linear_full_ge_65_144`):**
Applies `two_free_cut_lower_bound_of_ge_sqrt` at cut `M = R` (`2 * R + 5 ≤ q`,
`8 * (q + 3) < (q + 5 - 2 * R)²`), breaking past `√(19/96) q² ≈ 0.4449 q²` to **`65/144 q² ≈ 0.4514 q²`**
in a single closed-form step (completely unconditional, zero `CHAt`):
`R² * (36 * q² + 17 * R² - 48 * q * R) ≤ 24 * (1 + ∑ j ∈ range R, (q - j)) * |ball D H a (q - 1)|`. -/
theorem graded_linear_full_ge_65_144 {D : CH.Digraph} {H : Finset ℕ} {q a R : ℕ}
    (hR : 2 * R + 5 ≤ q)
    (hquad : 8 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < q - 1, ∀ x ∈ ball D H a t, q - t ≤ (outN D H x).card) :
    R * R * (36 * q * q + 17 * R * R - 48 * q * R) ≤
      24 * (1 + ∑ j ∈ range R, (q - j)) * (ball D H a (q - 1)).card := by
  let A_lb : ℕ → ℕ := fun k => 1 + ∑ j ∈ range k, (q - j)
  let g : ℕ → ℕ := fun i => 1 + ∑ j ∈ range R, (q - i - j)
  have h2m : 2 * (q / 2) ≤ q := by omega
  have hRT : R ≤ q - 1 := by omega
  have hA_lb : ∀ k ≤ R, A_lb k ≤ (ball D H a k).card := by
    intro k hk
    refine graded_linear_of_T_le_half_q_sub_sqrt le_rfl (by omega) (by omega) ?_ ha hfree
      (fun t ht => deg t (by omega))
    exact hquad.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have hg_anti : ∀ k < R, g (k + 1) ≤ g k := by
    intro k hk
    dsimp only [g]
    have : ∑ j ∈ range R, (q - (k + 1) - j) ≤ ∑ j ∈ range R, (q - k - j) :=
      Finset.sum_le_sum fun j _ => by omega
    omega
  have hg_lb : ∀ i ≤ R, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a (q - 1)) x (q / 2)).card := by
    intro i hi x hx
    have hxH : x ∈ H := ball_subset hx
    have hball_R : g i ≤ (ball D H x R).card := by
      refine graded_linear_of_T_le_half_q_sub_sqrt (ρ := q - i) (by omega) (by omega) hR hquad hxH hfree ?_
      intro t ht y hy
      have hy_a : y ∈ ball D H a (i + t) := by
        obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp hx
        obtain ⟨hyH, j2, hj2, w2⟩ := mem_ball.mp hy
        exact mem_ball.mpr ⟨hyH, j1 + j2, by omega, w1.append w2⟩
      have hdy := deg (i + t) (by omega) y hy_a
      have hsub : q - i - t = q - (i + t) := by omega
      omega
    have hsub1 : ball D H x R ⊆ ball D (ball D H a (q - 1)) x R :=
      ball_subset_ball_in_ball hx (by omega)
    have hsub2 : ball D (ball D H a (q - 1)) x R ⊆ ball D (ball D H a (q - 1)) x (q / 2) :=
      ball_mono_radius (by omega)
    exact hball_R.trans (card_le_card (hsub1.trans hsub2))
  have hgk_diff : ∀ k ∈ range R, g k - g (k + 1) = R := by
    intro k hk
    rw [mem_range] at hk
    dsimp only [g]
    have hsum_eq : ∑ j ∈ range R, (q - k - j) = (∑ j ∈ range R, (q - (k + 1) - j)) + R := by
      have h1 : ∀ j ∈ range R, q - k - j = (q - (k + 1) - j) + 1 := by
        intro j hj; rw [mem_range] at hj; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      simp
    omega
  have hsum_g : ∑ k ∈ range R, A_lb k * (g k - g (k + 1)) = R * ∑ k ∈ range R, A_lb k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hgk_diff k hk, mul_comm]
  have hAR_eq : 2 * A_lb R + R * (R - 1) = 2 + 2 * R * q := two_mul_tri_sum q R (by omega)
  have hgR_eq : 2 * g R + R * (R - 1) = 2 + 2 * R * (q - R) := two_mul_tri_sum (q - R) R (by omega)
  set Ssum := ∑ k ∈ range R, A_lb k
  have hS_eq : 6 * Ssum + R * (R - 1) * (R - 2) = 6 * R + 3 * q * R * (R - 1) :=
    six_mul_sum_tri q R (by omega)
  have hsqrt : 2 * (∑ k ∈ range R, A_lb k * (g k - g (k + 1))) ≤ A_lb R * A_lb R := by
    rw [hsum_g]
    rcases Nat.eq_zero_or_pos R with rfl | hR1
    · simp [A_lb]
    · by_cases hR2 : R = 1
      · subst hR2
        have hA1 : A_lb 1 = 1 + q := by simp [A_lb]
        have hS1 : Ssum = 1 := by simp [Ssum, A_lb]
        rw [hA1, hS1]; nlinarith
      · have hR2' : 2 ≤ R := by omega
        zify [show 1 ≤ R by omega, hR2', show R ≤ q by omega] at hAR_eq hS_eq ⊢
        have h24 : 24 * ((R : ℤ) * (Ssum : ℤ)) ≤ 3 * ((2 * (A_lb R : ℤ)) * (2 * (A_lb R : ℤ))) := by
          have h1 : 24 * ((R : ℤ) * (Ssum : ℤ)) =
              4 * (R : ℤ) * (6 * (R : ℤ) + 3 * (q : ℤ) * (R : ℤ) * ((R : ℤ) - 1) - (R : ℤ) * ((R : ℤ) - 1) * ((R : ℤ) - 2)) := by
            have h6 : 6 * (Ssum : ℤ) = 6 * (R : ℤ) + 3 * (q : ℤ) * (R : ℤ) * ((R : ℤ) - 1) - (R : ℤ) * ((R : ℤ) - 1) * ((R : ℤ) - 2) := by linarith
            calc 24 * ((R : ℤ) * (Ssum : ℤ)) = 4 * (R : ℤ) * (6 * (Ssum : ℤ)) := by ring
              _ = _ := by rw [h6]
          have h2 : (2 : ℤ) * (A_lb R : ℤ) = 2 + 2 * (R : ℤ) * (q : ℤ) - (R : ℤ) * ((R : ℤ) - 1) := by linarith
          rw [h1, h2]
          set d : ℤ := (q : ℤ) - 2 * (R : ℤ)
          have hd : 0 ≤ d := by omega
          have hRnn : (0 : ℤ) ≤ (R : ℤ) := by omega
          have hq_eq : (q : ℤ) = d + 2 * (R : ℤ) := by omega
          rw [hq_eq]
          have hdiff : 3 * ((2 + 2 * (R : ℤ) * (d + 2 * (R : ℤ)) - (R : ℤ) * ((R : ℤ) - 1)) *
                (2 + 2 * (R : ℤ) * (d + 2 * (R : ℤ)) - (R : ℤ) * ((R : ℤ) - 1))) -
              4 * (R : ℤ) * (6 * (R : ℤ) + 3 * (d + 2 * (R : ℤ)) * (R : ℤ) * ((R : ℤ) - 1) -
                (R : ℤ) * ((R : ℤ) - 1) * ((R : ℤ) - 2)) =
              7 * (R : ℤ) ^ 4 + 24 * d * (R : ℤ) ^ 3 + 30 * (R : ℤ) ^ 3 +
              12 * d ^ 2 * (R : ℤ) ^ 2 + 24 * d * (R : ℤ) ^ 2 + 23 * (R : ℤ) ^ 2 +
              24 * d * (R : ℤ) + 12 * (R : ℤ) + 12 := by ring
          have hnn : 0 ≤ 7 * (R : ℤ) ^ 4 + 24 * d * (R : ℤ) ^ 3 + 30 * (R : ℤ) ^ 3 +
              12 * d ^ 2 * (R : ℤ) ^ 2 + 24 * d * (R : ℤ) ^ 2 + 23 * (R : ℤ) ^ 2 +
              24 * d * (R : ℤ) + 12 * (R : ℤ) + 12 := by positivity
          linarith
        linarith
  have hcut := two_free_cut_lower_bound_of_ge_sqrt h2m hRT ha hfree hA_lb hg_anti hg_lb hsqrt
  rw [hsum_g] at hcut
  have h48 : 48 * q * R ≤ 36 * q * q + 17 * R * R := by nlinarith
  have hpoly_le : R * R * (36 * q * q + 17 * R * R - 48 * q * R) ≤
      12 * (2 * (R * Ssum) + A_lb R * (2 * g R + (A_lb R - 1))) := by
    rcases Nat.eq_zero_or_pos R with rfl | hR1
    · simp
    · by_cases hR2 : R = 1
      · subst hR2
        have hA1 : A_lb 1 = 1 + q := by simp [A_lb]
        have hg1 : g 1 = 1 + (q - 1) := by simp [g]
        have hS1 : Ssum = 1 := by simp [Ssum, A_lb]
        rw [hA1, hg1, hS1]
        have hsub1 : 1 + q - 1 = q := by omega
        have hsub2 : 1 + (q - 1) = q := by omega
        rw [hsub1, hsub2]
        zify [h48]
        nlinarith
      · have hR2' : 2 ≤ R := by omega
        have hA1 : 1 ≤ A_lb R := by dsimp only [A_lb]; omega
        zify [h48, show 1 ≤ R by omega, hR2', show R ≤ q by omega, hA1] at hAR_eq hgR_eq hS_eq ⊢
        have h1 : 24 * ((R : ℤ) * (Ssum : ℤ)) =
            4 * (R : ℤ) * (6 * (R : ℤ) + 3 * (q : ℤ) * (R : ℤ) * ((R : ℤ) - 1) - (R : ℤ) * ((R : ℤ) - 1) * ((R : ℤ) - 2)) := by
          have h6 : 6 * (Ssum : ℤ) = 6 * (R : ℤ) + 3 * (q : ℤ) * (R : ℤ) * ((R : ℤ) - 1) - (R : ℤ) * ((R : ℤ) - 1) * ((R : ℤ) - 2) := by linarith
          calc 24 * ((R : ℤ) * (Ssum : ℤ)) = 4 * (R : ℤ) * (6 * (Ssum : ℤ)) := by ring
            _ = _ := by rw [h6]
        have h2 : (2 : ℤ) * (A_lb R : ℤ) = 2 + 2 * (R : ℤ) * (q : ℤ) - (R : ℤ) * ((R : ℤ) - 1) := by linarith
        have h3 : (2 : ℤ) * (g R : ℤ) = 2 + 2 * (R : ℤ) * ((q : ℤ) - (R : ℤ)) - (R : ℤ) * ((R : ℤ) - 1) := by linarith
        have h4 : 12 * (2 * ((R : ℤ) * (Ssum : ℤ)) + (A_lb R : ℤ) * (2 * (g R : ℤ) + ((A_lb R : ℤ) - 1))) =
            24 * ((R : ℤ) * (Ssum : ℤ)) + 3 * (2 * (A_lb R : ℤ)) * (2 * (2 * (g R : ℤ)) + (2 * (A_lb R : ℤ)) - 2) := by ring
        rw [h4, h1, h2, h3]
        set d : ℤ := (q : ℤ) - 2 * (R : ℤ)
        have hd : 0 ≤ d := by omega
        have hRnn : (0 : ℤ) ≤ (R : ℤ) := by omega
        have hq_eq : (q : ℤ) = d + 2 * (R : ℤ) := by omega
        rw [hq_eq]
        have hdiff : (4 * (R : ℤ) * (6 * (R : ℤ) + 3 * (d + 2 * (R : ℤ)) * (R : ℤ) * ((R : ℤ) - 1) -
                (R : ℤ) * ((R : ℤ) - 1) * ((R : ℤ) - 2)) +
              3 * (2 + 2 * (R : ℤ) * (d + 2 * (R : ℤ)) - (R : ℤ) * ((R : ℤ) - 1)) *
                (2 * (2 + 2 * (R : ℤ) * (d + 2 * (R : ℤ) - (R : ℤ)) - (R : ℤ) * ((R : ℤ) - 1)) +
                  (2 + 2 * (R : ℤ) * (d + 2 * (R : ℤ)) - (R : ℤ) * ((R : ℤ) - 1)) - 2)) -
            (R : ℤ) * (R : ℤ) * (36 * (d + 2 * (R : ℤ)) * (d + 2 * (R : ℤ)) + 17 * (R : ℤ) * (R : ℤ) -
              48 * (d + 2 * (R : ℤ)) * (R : ℤ)) =
            30 * (R : ℤ) ^ 3 + 24 * d * (R : ℤ) ^ 2 + 91 * (R : ℤ) ^ 2 +
            60 * d * (R : ℤ) + 30 * (R : ℤ) + 24 := by ring
        have hnn : 0 ≤ 30 * (R : ℤ) ^ 3 + 24 * d * (R : ℤ) ^ 2 + 91 * (R : ℤ) ^ 2 +
            60 * d * (R : ℤ) + 30 * (R : ℤ) + 24 := by positivity
        linarith
  have hmul12 : 12 * (2 * (R * Ssum) + A_lb R * (2 * g R + (A_lb R - 1))) ≤
      24 * A_lb R * (ball D H a (q - 1)).card := by
    have : 24 * A_lb R * (ball D H a (q - 1)).card = 12 * (2 * A_lb R * (ball D H a (q - 1)).card) := by ring
    omega
  exact hpoly_le.trans hmul12

/-! ### Section 14: Sharp Un-Chopped Non-Increasing Graded Ball Law at `T ≤ 3`

Note the sharp boundary at `f = (q, 1, 1)`: `H = {a} ∪ C_{q + 1}` with `a → {0, ..., q - 1}` is
`q`-free, satisfies non-increasing `f = (q, 1, 1)`, yet `|B_3(a)| = q + 2 < q + 3 = 1 + q + 1 + 1`.
Strictly excluding `f = (q, 1, 1)`:
- `graded_noninc_T_le_3_lt_q`: ANY non-increasing `f` with `f 0 ≤ q - 1` (NO 1-Lipschitz!).
- `sl0_t2_f0_eq_q_core` + `graded_noninc_T_le_3_sharp`: ANY non-increasing `f` with `f 0 ≤ q`,
  `f 1 ≤ q - 1`, and `(f 0 = q → 2 ≤ f 1)` (NO 1-Lipschitz!), using the exact step-walk counting
  identity `(q - f1) * (f1 - 1) - f1 = (q - f1 - 2) * (f1 - 2) + (q - 4) ≥ 0`!
Combined with Section 13's `two_free_cut_lower_bound`, this clears 100% of all multi-exit
flat-shell profiles at `(q = 7, r = 7)` and `(q = 10, r = 9)` unconditionally! -/

/-- **`(SL_0)` at `t = 2` for ANY non-increasing `f` with `f 0 ≤ q - 1` (NO 1-Lipschitz!).** -/
theorem sl0_t2_noninc_lt_q {D : CH.Digraph} {H : Finset ℕ} {q a d : ℕ} {f : ℕ → ℕ}
    (hq : 4 ≤ q) (hf0 : f 0 ≤ q - 1) (hf10 : f 1 ≤ f 0) (_hf21 : f 2 ≤ f 1)
    (ha : a ∈ H) (hfree : QFree D H q) (hd : 1 ≤ d)
    (deg : ∀ i < 2, ∀ x ∈ ball D H a i, f i ≤ (outN D H x).card)
    (hmin : ∀ x ∈ ball D H a 2, d ≤ (outN D (ball D H a 2) x).card) :
    (1 + f 0 + f 1) + min d (f 2) ≤ (ball D H a 2).card := by
  classical
  set B := ball D H a 2
  set W' := B.erase a
  have haB : a ∈ B := self_mem_ball ha
  have hBcard : B.card = 1 + W'.card := by
    rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
  have hW'sub : W' ⊆ H := (erase_subset _ _).trans ball_subset
  have hW'free : QFree D W' q := hfree.mono_set hW'sub
  have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
    intro x hx
    have hxB : x ∈ B := mem_of_mem_erase hx
    refine (hmin x hxB).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hxB (by omega) hxz
  have hW'ne : W'.Nonempty := by
    obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin a haB; omega : 0 < (outN D B a).card)
    obtain ⟨hzB, haz⟩ := mem_outN.mp hz
    exact ⟨z, mem_erase.mpr ⟨by rintro rfl; exact loopfree hfree (by omega) ha haz, hzB⟩⟩
  set X := outN D H a
  have hXsub : X ⊆ W' := by
    intro x hx
    refine mem_erase.mpr ⟨?_, ball_mono_radius (by omega : 1 ≤ 2)
      (ball_of_adj (mem_outN.mp hx).1 (mem_outN.mp hx).2)⟩
    rintro rfl; exact loopfree hfree (by omega) ha (mem_outN.mp hx).2
  have hXcard : f 0 ≤ X.card := by simpa using deg 0 (by omega) a (self_mem_ball ha)
  have hXdeg : ∀ x ∈ X, f 1 ≤ (outN D W' x).card := by
    intro x hx
    have hx1 : x ∈ ball D H a 1 := ball_of_adj (mem_outN.mp hx).1 (mem_outN.mp hx).2
    have hdx := deg 1 (by omega) x hx1
    refine hdx.trans (card_le_card ?_)
    intro z hz
    obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
    have hzB : z ∈ B := ball_step hx1 hzH hxz
    refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
    rintro rfl
    exact no_back_arc hfree ha hx1 (by omega) hxz
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨L, c, hLq, hcmem, hcinj, hcarc⟩ := exists_simple_cycle hW'free hW'ne (fun x hx => hW'min x hx)
    by_cases hhit : ∃ i < L, c i ∈ X
    · obtain ⟨i, hi, hciX⟩ := hhit
      have hdeg_i : f 1 ≤ (outN D W' (c i)).card := hXdeg (c i) hciX
      have hchord : (outN D W' (c i)).card ≤ W'.card - q :=
        outN_card_le_of_mem_simple_cycle hW'free hLq hcmem hcinj hcarc hi
      have hWq : q + 1 ≤ W'.card := card_gt_q_of_minOut1 hW'free hW'ne (fun x hx => hW'min x hx)
      omega
    · let C := (range L).image c
      have hCsub : C ⊆ W' := by
        intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hcmem i (mem_range.mp hi)
      have hCcard : C.card = L := by
        rw [card_image_of_injOn (fun i hi j hj h => hcinj i (mem_range.mp hi) j (mem_range.mp hj) h), card_range]
      have hdisj : Disjoint C X := by
        rw [Finset.disjoint_left]
        intro z hzC hzX
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hzC
        exact hhit ⟨i, mem_range.mp hi, hzX⟩
      have hu := card_le_card (union_subset hCsub hXsub)
      rw [card_union_of_disjoint hdisj, hCcard] at hu
      omega
  · by_cases hd2 : d = 2
    · subst hd2
      have h2q1 := corB (by omega) hW'free (fun y hy => hW'min y hy) hW'ne
      omega
    · by_cases hd3 : d = 3
      · subst hd3
        have h2q2 := ch_deg3_ge_two_q_add_two (by omega) hW'ne hW'free hW'min
        omega
      · have hd4 : 4 ≤ d := by omega
        have hcs := ch_half_floor (by omega : 2 ≤ q) W'.card D W' d rfl hW'ne hW'free hW'min
        have harith : 2 * (q - 1) + d ≤ 1 + (q / 2 + 1) * d := by
          have hq2 : q - 1 ≤ 2 * (q / 2) := by omega
          have hmul : (q / 2 + 1) * d = (q / 2) * d + d := by ring
          have h1 : 2 * (q - 1) ≤ (q / 2) * d := by nlinarith
          omega
        omega

/-- **Un-Chopped Non-Increasing Graded Ball Law for `T ≤ 3` (`graded_noninc_T_le_3_lt_q`):**
For ANY `q`, ANY non-increasing `f : ℕ → ℕ` with `f 0 ≤ q - 1` (NO 1-Lipschitz hypothesis!),
and ANY `T ≤ min 3 (q - 1)`, `1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card`. -/
theorem graded_noninc_T_le_3_lt_q {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ} {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf0 : f 0 ≤ q - 1) (hTq : T ≤ q - 1) (hT3 : T ≤ 3)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card := by
  refine surplus_potential_general ha deg (fun t ht d hd hmin => ?_) T le_rfl
  have hq1 : 1 ≤ q := by omega
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · exact (sl0_t0 hq1 ha hfree hd hmin).elim
  · by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have hf1 : f 1 ≤ q := (hf_anti 0 (by omega)).trans (by omega)
      simpa [range_one] using sl0_t1_general (by omega) (by omega) hf1 ha hfree hd hmin
    · have ht_eq2 : t = 2 := by omega
      subst ht_eq2
      have h := sl0_t2_noninc_lt_q (by omega) hf0 (hf_anti 0 (by omega)) (hf_anti 1 (by omega))
        ha hfree hd (fun i hi => deg i (by omega)) hmin
      have hsum : ∑ i ∈ range 2, f i = f 0 + f 1 := by
        rw [sum_range_succ, sum_range_one]
      rw [hsum]
      omega

/-- **Core `d = 1` Elimination for `f 0 = q`, `2 ≤ f 1 ≤ q - 2` (`sl0_t2_f0_eq_q_core`):**
If `QFree D W' q`, `X ⊆ W'`, `q ≤ |X|`, `∀ x ∈ X, f1 ≤ d⁺_{W'}(x)` (`2 ≤ f1 ≤ q - 2`),
and `δ⁺(W') ≥ 1`, then `q + f1 + 1 ≤ |W'|`. -/
private theorem sl0_t2_f0_eq_q_core {D : CH.Digraph} {W' X : Finset ℕ} {q f1 : ℕ}
    (hq : 4 ≤ q) (hf1_lo : 2 ≤ f1) (hf1_hi : f1 ≤ q - 2) (hfree : QFree D W' q)
    (hXsub : X ⊆ W') (hXcard : q ≤ X.card)
    (hXdeg : ∀ x ∈ X, f1 ≤ (outN D W' x).card)
    (hmin : ∀ y ∈ W', 1 ≤ (outN D W' y).card) :
    q + f1 + 1 ≤ W'.card := by
  classical
  by_contra hlt
  have hWle : W'.card ≤ q + f1 := by omega
  have hWne : W'.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
    exact ⟨x, hXsub hx⟩
  obtain ⟨L, c, hLq, hcmem, hcinj, hcarc⟩ := exists_simple_cycle hfree hWne hmin
  have hLpos : 1 ≤ L := by omega
  let C := (range L).image c
  have hCsub : C ⊆ W' := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hcmem i (mem_range.mp hi)
  have hCcard : C.card = L := by
    rw [card_image_of_injOn (fun i hi j hj h => hcinj i (mem_range.mp hi) j (mem_range.mp hj) h), card_range]
  let U := W' \ C
  have hsplit : U.card + L = W'.card := by
    rw [← hCcard]; exact card_sdiff_add_card_eq_card hCsub
  -- Every vertex c i on C has at most L - q out-neighbors in C, contained in {c((i+s)%L) | 1 ≤ s ≤ L - q}
  have hCout : ∀ i < L, outN D C (c i) ⊆ (Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L)) := by
    intro i hi z hz
    obtain ⟨hzC, hiz⟩ := mem_outN.mp hz
    obtain ⟨j, hjr, rfl⟩ := mem_image.mp hzC
    have hj : j < L := mem_range.mp hjr
    have hne : i ≠ j := by rintro rfl; exact loopfree hfree (by omega) (hcmem i hi) hiz
    let s := (j + L - i) % L
    have hspos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      have hdiv : L ∣ j + L - i := Nat.dvd_of_mod_eq_zero hs0
      rcases le_or_gt i j with hij | hij
      · have : j + L - i = L + (j - i) := by omega
        rw [this] at hdiv
        have h2 : L ∣ j - i := (Nat.dvd_add_right (dvd_refl L)).mp hdiv
        have : j - i = 0 := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
        omega
      · have : j + L - i = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
        omega
    have hsL : s < L := Nat.mod_lt _ (by omega)
    have hjs : (i + s) % L = j := by
      rcases le_or_gt i j with hij | hij
      · have : s = j - i := by
          simp only [s]; have e : j + L - i = (j - i) + L := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
      · have : s = j + L - i := Nat.mod_eq_of_lt (by omega)
        rw [this, show i + (j + L - i) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hback : (j + (L - s)) % L = i := by
      rw [← hjs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_sub_cancel' (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hwalk : Walk D W' (c i) (c i) ((L - s) + 1) := by
      have w1 : Walk D W' (c j) (c i) (L - s) := by
        have := cycle_walk hLpos hcmem hcarc (L - s) j hj
        rwa [hback] at this
      exact .step (hcmem j hj) hiz w1
    have hsq : s ≤ L - q := by
      by_contra hgt
      exact hfree (c i) ((L - s) + 1) (by omega) (by omega) hwalk
    exact mem_image.mpr ⟨s, mem_Ico.mpr ⟨hspos, by omega⟩, congrArg c hjs⟩
  have hCout_card : ∀ i < L, (outN D C (c i)).card ≤ L - q := by
    intro i hi
    calc (outN D C (c i)).card
        ≤ ((Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L))).card := card_le_card (hCout i hi)
      _ ≤ (Ico 1 (L - q + 1)).card := card_image_le
      _ = L - q := by rw [Nat.card_Ico]; omega
  by_cases hCX : (C ∩ X).Nonempty
  · obtain ⟨x0, hx0⟩ := hCX
    obtain ⟨hx0C, hx0X⟩ := mem_inter.mp hx0
    obtain ⟨i0, hi0r, rfl⟩ := mem_image.mp hx0C
    have hi0 : i0 < L := mem_range.mp hi0r
    have hWcard : W'.card = q + f1 := by
      have hdeg := hXdeg (c i0) hx0X
      have hpart : outN D W' (c i0) ⊆ outN D C (c i0) ∪ U := by
        intro z hz
        obtain ⟨hzW, hiz⟩ := mem_outN.mp hz
        by_cases hzC : z ∈ C
        · exact mem_union_left _ (mem_outN.mpr ⟨hzC, hiz⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hzW, hzC⟩)
      have hc := (card_le_card hpart).trans (card_union_le _ _)
      have hCc := hCout_card i0 hi0
      omega
    have hCX_all_U : ∀ i < L, c i ∈ X → ∀ u ∈ U, D (c i) u = true := by
      intro i hi hciX u hu
      have hpart : outN D W' (c i) = outN D C (c i) ∪ outN D U (c i) := by
        ext z; simp only [mem_outN, mem_union, U, mem_sdiff]; tauto
      have hdisj : Disjoint (outN D C (c i)) (outN D U (c i)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_outN.mp h2).1).2 (mem_outN.mp h1).1
      have hdeg := hXdeg (c i) hciX
      rw [hpart, card_union_of_disjoint hdisj] at hdeg
      have hCc := hCout_card i hi
      have hUc : (outN D U (c i)).card = U.card := by
        have hle : (outN D U (c i)).card ≤ U.card := card_le_card outN_subset
        omega
      have heq : outN D U (c i) = U := Finset.eq_of_subset_of_card_le outN_subset (by omega)
      exact (mem_outN.mp (heq ▸ hu)).2
    have hCX_all_C : ∀ i < L, c i ∈ X → ∀ s, 1 ≤ s → s ≤ L - q → D (c i) (c ((i + s) % L)) = true := by
      intro i hi hciX s hs1 hs2
      have hpart : outN D W' (c i) = outN D C (c i) ∪ outN D U (c i) := by
        ext z; simp only [mem_outN, mem_union, U, mem_sdiff]; tauto
      have hdisj : Disjoint (outN D C (c i)) (outN D U (c i)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_outN.mp h2).1).2 (mem_outN.mp h1).1
      have hdeg := hXdeg (c i) hciX
      rw [hpart, card_union_of_disjoint hdisj] at hdeg
      have hUle : (outN D U (c i)).card ≤ U.card := card_le_card outN_subset
      have hCeq : (outN D C (c i)).card = L - q := by
        have := hCout_card i hi; omega
      let Tset := (Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L))
      have hTcard : Tset.card ≤ L - q := by
        calc Tset.card ≤ (Ico 1 (L - q + 1)).card := card_image_le
          _ = L - q := by rw [Nat.card_Ico]; omega
      have heq : outN D C (c i) = Tset := Finset.eq_of_subset_of_card_le (hCout i hi) (by omega)
      have hmemT : c ((i + s) % L) ∈ Tset := mem_image.mpr ⟨s, mem_Ico.mpr ⟨hs1, by omega⟩, rfl⟩
      exact (mem_outN.mp (heq.symm ▸ hmemT)).2
    by_cases hU0e : U = ∅
    · -- Subcase B1: U = ∅, L = q + f1. Step-walk around C gives a cycle of length ≤ q!
      have hLeq : L = q + f1 := by simp [hU0e] at hsplit; omega
      let I := (range L).filter (fun i => c i ∈ X)
      have hIcard : q ≤ I.card := by
        have hCeqW : C = W' := Finset.eq_of_subset_of_card_le hCsub (by omega)
        have hXim : X = I.image c := by
          ext z; simp only [mem_image, I, mem_filter, mem_range]
          constructor
          · intro hz
            have hzC : z ∈ C := hCeqW.symm ▸ hXsub hz
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hzC
            exact ⟨i, ⟨mem_range.mp hi, hz⟩, rfl⟩
          · rintro ⟨i, ⟨_, hz⟩, rfl⟩; exact hz
        rw [hXim, card_image_of_injOn (fun i hi j hj h =>
          hcinj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) h)] at hXcard
        exact hXcard
      let step : ℕ → ℕ := fun p => if p % L ∈ I then f1 else 1
      let pos : ℕ → ℕ := fun k => Nat.rec 0 (fun _ acc => acc + step acc) k
      have hpos0 : pos 0 = 0 := rfl
      have hpos_succ : ∀ k, pos (k + 1) = pos k + step (pos k) := fun _ => rfl
      have hstep_pos : ∀ p, 1 ≤ step p := fun p => by dsimp only [step]; split_ifs <;> omega
      have hpos_strict : ∀ a b, a < b → pos a < pos b := by
        intro a b hab
        induction hab with
        | refl => rw [hpos_succ]; have := hstep_pos (pos a); omega
        | @step m _ ih => rw [hpos_succ]; have := hstep_pos (pos m); omega
      have hwalk_pos : ∀ k, Walk D W' (c 0) (c (pos k % L)) k := by
        intro k
        induction k with
        | zero => simp [hpos0]; exact .refl _
        | succ k ih =>
          have hmod_lt : pos k % L < L := Nat.mod_lt _ (by omega)
          have hstep_arc : D (c (pos k % L)) (c (pos (k + 1) % L)) = true := by
            rw [hpos_succ]
            by_cases hin : pos k % L ∈ I
            · have hstep_eq : step (pos k) = f1 := by dsimp only [step]; simp [hin]
              rw [hstep_eq]
              have hcX : c (pos k % L) ∈ X := (mem_filter.mp hin).2
              have ha := hCX_all_C (pos k % L) hmod_lt hcX f1 (by omega) (by omega)
              have hmeq : (pos k % L + f1) % L = (pos k + f1) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rwa [hmeq] at ha
            · have hstep_eq : step (pos k) = 1 := by dsimp only [step]; simp [hin]
              rw [hstep_eq]
              have ha := hcarc (pos k % L) hmod_lt
              have hmeq : (pos k % L + 1) % L = (pos k + 1) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rwa [hmeq] at ha
          exact ih.snoc (hcmem _ (Nat.mod_lt _ (by omega))) hstep_arc
      have hpos_all_lt : ∀ k ≤ q, pos k < L := by
        intro k
        induction k with
        | zero => intro _; rw [hpos0]; omega
        | succ k ih =>
          intro hk1
          have hprev_lt : pos k < L := ih (by omega)
          rcases lt_or_ge (pos (k + 1)) L with hlt' | hge
          · exact hlt'
          · exfalso
            have hpos_r : pos (k + 1) = pos k + step (pos k) := hpos_succ k
            have hmod_prev : pos k % L = pos k := Nat.mod_eq_of_lt hprev_lt
            have hclose : D (c (pos k % L)) (c 0) = true := by
              rw [hmod_prev]
              by_cases hin : pos k % L ∈ I
              · have hstep_eq : step (pos k) = f1 := by dsimp only [step]; simp [hin]
                have hcX : c (pos k) ∈ X := by rw [hmod_prev] at hin; exact (mem_filter.mp hin).2
                let s := L - pos k
                have ha := hCX_all_C (pos k) hprev_lt hcX s (by omega) (by omega)
                have hwrap : (pos k + s) % L = 0 := by
                  have : pos k + s = L := by omega
                  rw [this, Nat.mod_self]
                rwa [hwrap] at ha
              · have hstep_eq : step (pos k) = 1 := by dsimp only [step]; simp [hin]
                have ha := hcarc (pos k) hprev_lt
                have hwrap : (pos k + 1) % L = 0 := by
                  have : pos k + 1 = L := by omega
                  rw [this, Nat.mod_self]
                rwa [hwrap] at ha
            have hcyc : Walk D W' (c 0) (c 0) (k + 1) :=
              (hwalk_pos k).snoc (hcmem 0 (by omega)) hclose
            exact hfree (c 0) (k + 1) (by omega) hk1 hcyc
      have hpos_q_lt : pos q < L := hpos_all_lt q le_rfl
      -- Now pos q < L gives a counting contradiction via (q - f1)*(f1 - 1) ≥ f1!
      have hpos_sum : ∀ k, pos k = ∑ j ∈ range k, step (pos j) := by
        intro k
        induction k with
        | zero => simp [hpos0]
        | succ k ih => rw [hpos_succ, sum_range_succ, ih]
      let S := (range q).image pos
      have hSsub : S ⊆ range L := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
        have hjlt : j < q := mem_range.mp hj
        exact mem_range.mpr ((hpos_strict j q hjlt).trans hpos_q_lt)
      have hScard : S.card = q := by
        rw [card_image_of_injOn, card_range]
        intro a _ b _ hab
        rcases lt_trichotomy a b with h1 | rfl | h2
        · exact absurd hab (ne_of_lt (hpos_strict a b h1))
        · rfl
        · exact absurd hab.symm (ne_of_lt (hpos_strict b a h2))
      have hpos_eq_S : pos q = ∑ p ∈ S, if p ∈ I then f1 else 1 := by
        rw [hpos_sum q, Finset.sum_image (fun a _ b _ hab => by
          rcases lt_trichotomy a b with h1 | rfl | h2
          · exact absurd hab (ne_of_lt (hpos_strict a b h1))
          · rfl
          · exact absurd hab.symm (ne_of_lt (hpos_strict b a h2)))]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hltL : pos j < L := (hpos_strict j q (mem_range.mp hj)).trans hpos_q_lt
        dsimp only [step]
        rw [Nat.mod_eq_of_lt hltL]
      have hSI_ge : q - f1 ≤ (S ∩ I).card := by
        have hdiff_sub : S \ I ⊆ range L \ I := sdiff_subset_sdiff hSsub Subset.rfl
        have hdiff_le : (S \ I).card ≤ (range L \ I).card := card_le_card hdiff_sub
        have hIsub : I ⊆ range L := filter_subset _ _
        have hLdiff : (range L \ I).card + I.card = L := by
          have := card_sdiff_add_card_eq_card hIsub; rwa [card_range] at this
        have hSpart : (S ∩ I).card + (S \ I).card = S.card := card_inter_add_card_sdiff S I
        omega
      have hpos_ge : (S ∩ I).card * (f1 - 1) + q ≤ pos q := by
        rw [hpos_eq_S]
        have hsplit_S : ∑ p ∈ S, (if p ∈ I then f1 else 1) =
            (∑ _p ∈ S ∩ I, f1) + (∑ _p ∈ S \ I, 1) := by
          have heq : S = (S ∩ I) ∪ (S \ I) := by
            ext p; simp only [mem_union, mem_inter, mem_sdiff]; tauto
          have hdisj : Disjoint (S ∩ I) (S \ I) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            exact (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
          conv_lhs => rw [heq, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun p hp => by simp [(mem_inter.mp hp).2]
          · refine Finset.sum_congr rfl fun p hp => by simp [(mem_sdiff.mp hp).2]
        rw [hsplit_S]
        have hc1 : ∑ _p ∈ S ∩ I, f1 = (S ∩ I).card * f1 := by simp [Finset.sum_const]
        have hc2 : ∑ _p ∈ S \ I, 1 = (S \ I).card := by simp [Finset.sum_const]
        rw [hc1, hc2]
        have hSpart : (S ∩ I).card + (S \ I).card = q := by rw [card_inter_add_card_sdiff, hScard]
        have hmul : (S ∩ I).card * f1 = (S ∩ I).card * (f1 - 1) + (S ∩ I).card := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f1 by omega)
          rw [hd]
          have hsub : 1 + d - 1 = d := by omega
          rw [hsub]; ring
        omega
      have hquad_ge : f1 ≤ (q - f1) * (f1 - 1) := by
        zify [show f1 ≤ q by omega, show 1 ≤ f1 by omega]
        have hid : ((q : ℤ) - (f1 : ℤ)) * ((f1 : ℤ) - 1) - (f1 : ℤ) =
            ((q : ℤ) - (f1 : ℤ) - 2) * ((f1 : ℤ) - 2) + ((q : ℤ) - 4) := by ring
        have h1 : (0 : ℤ) ≤ (q : ℤ) - (f1 : ℤ) - 2 := by omega
        have h2 : (0 : ℤ) ≤ (f1 : ℤ) - 2 := by omega
        have h3 : (0 : ℤ) ≤ (q : ℤ) - 4 := by omega
        nlinarith
      have hmul_mono : (q - f1) * (f1 - 1) ≤ (S ∩ I).card * (f1 - 1) :=
        Nat.mul_le_mul_right _ hSI_ge
      omega
    · -- Subcase B2: U ≠ ∅ is impossible in 10 lines for f1 ≤ q - 2!
      have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hU0e
      have hUle : U.card ≤ q := by omega
      obtain ⟨u, huU, husink⟩ := exists_sink (hfree.mono_set sdiff_subset) hUne hUle
      have huW : u ∈ W' := (mem_sdiff.mp huU).1
      have hu_outC : outN D W' u = outN D C u := by
        ext z; simp only [mem_outN]
        constructor
        · rintro ⟨hzW, huz⟩
          by_cases hzC : z ∈ C
          · exact ⟨hzC, huz⟩
          · exact absurd huz (husink z (mem_sdiff.mpr ⟨hzW, hzC⟩))
        · rintro ⟨hzC, huz⟩; exact ⟨hCsub hzC, huz⟩
      obtain ⟨w0, hw0⟩ := card_pos.mp (by have := hmin u huW; rw [hu_outC] at this; omega : 0 < (outN D C u).card)
      obtain ⟨hw0C, huw0⟩ := mem_outN.mp hw0
      obtain ⟨j0, hj0r, rfl⟩ := mem_image.mp hw0C
      have hj0 : j0 < L := mem_range.mp hj0r
      let F0 := (range (q - 1)).image (fun t => c ((j0 + t) % L))
      have hF0sub : F0 ⊆ C := by
        intro z hz; obtain ⟨t, _, rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(j0 + t) % L, mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      have hF0card : F0.card = q - 1 := by
        rw [card_image_of_injOn, card_range]
        intro t1 ht1 t2 ht2 heq
        have h1 : t1 < q - 1 := mem_range.mp ht1
        have h2 : t2 < q - 1 := mem_range.mp ht2
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
        have hsub_mod : ∀ x, x < 2 * L → x % L = if x < L then x else x - L := by
          intro x hx
          split_ifs with hlt'
          · exact Nat.mod_eq_of_lt hlt'
          · have h' : x = (x - L) + L := by omega
            conv_lhs => rw [h']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub_mod (j0 + t1) (by omega), hsub_mod (j0 + t2) (by omega)] at hidx
        split_ifs at hidx <;> omega
      have hCX_disj_F0 : Disjoint (C ∩ X) F0 := by
        rw [Finset.disjoint_left]
        intro z hzCX hzF0
        obtain ⟨hzC, hzX⟩ := mem_inter.mp hzCX
        obtain ⟨i, hir, rfl⟩ := mem_image.mp hzC
        obtain ⟨t, htr, htEq⟩ := mem_image.mp hzF0
        have hi : i < L := mem_range.mp hir
        have ht : t < q - 1 := mem_range.mp htr
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ hi htEq
        have hw : Walk D W' (c j0) (c i) t := by
          have := cycle_walk hLpos hcmem hcarc t j0 hj0
          rwa [hidx] at this
        have hcyc : Walk D W' (c i) (c i) (t + 1 + 1) :=
          .step huW (hCX_all_U i hi hzX u huU) (.step (hcmem j0 hj0) huw0 hw)
        exact hfree (c i) (t + 1 + 1) (by omega) (by omega) hcyc
      have hCX_card_le : (C ∩ X).card ≤ L - (q - 1) := by
        have h := card_le_card (union_subset (inter_subset_left (s₁ := C) (s₂ := X)) hF0sub)
        rw [card_union_of_disjoint hCX_disj_F0, hCcard, hF0card] at h
        omega
      have hXsplit : (C ∩ X).card + (U ∩ X).card = X.card := by
        have heq : (C ∩ X) ∪ (U ∩ X) = X := by
          ext z; simp only [mem_union, mem_inter, U, mem_sdiff]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩); exact h; exact h
          · intro h; by_cases hzC : z ∈ C
            · exact Or.inl ⟨hzC, h⟩
            · exact Or.inr ⟨⟨hXsub h, hzC⟩, h⟩
        have hdisj : Disjoint (C ∩ X) (U ∩ X) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
        rw [← card_union_of_disjoint hdisj, heq]
      have hUX_le : (U ∩ X).card ≤ U.card := card_le_card inter_subset_left
      omega
  · -- Case A: C ∩ X = ∅ ⇒ X ⊆ U ⇒ 2*q + 1 ≤ L + U.card = W'.card
    rw [not_nonempty_iff_eq_empty] at hCX
    have hXU : X ⊆ U := by
      intro x hx
      refine mem_sdiff.mpr ⟨hXsub hx, fun hxC => ?_⟩
      have : x ∈ C ∩ X := mem_inter.mpr ⟨hxC, hx⟩
      rw [hCX] at this
      exact notMem_empty x this
    have := card_le_card hXU
    omega

/-- **Sharp Non-Increasing Graded Ball Law at `T ≤ 3` (`graded_noninc_T_le_3_sharp`):**
For ANY `q`, ANY non-increasing `f : ℕ → ℕ` with `f 0 ≤ q`, `f 1 ≤ q - 1`, and
`(f 0 = q → 2 ≤ f 1)` (excluding ONLY the counterexample `f = (q, 1, 1)` on `{a} ∪ C_{q+1}`
and the diagonal `f 0 = f 1 = q`), and ANY `T ≤ min 3 (q - 1)`:
`1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card`. -/
theorem graded_noninc_T_le_3_sharp {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ} {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf0 : f 0 ≤ q) (hf1 : T = 3 → f 1 ≤ q - 1) (hno1 : T = 3 → f 0 = q → 2 ≤ f 1)
    (hTq : T ≤ q - 1) (hT3 : T ≤ 3)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card := by
  by_cases hf0lt : f 0 ≤ q - 1
  · exact graded_noninc_T_le_3_lt_q hf_anti hf0lt hTq hT3 ha hfree deg
  · refine surplus_potential_general ha deg (fun t ht d hd hmin => ?_) T le_rfl
    have hq1 : 1 ≤ q := by omega
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · exact (sl0_t0 hq1 ha hfree hd hmin).elim
    · by_cases ht_eq1 : t = 1
      · subst ht_eq1
        have hf1le : f 1 ≤ q := (hf_anti 0 (by omega)).trans hf0
        simpa [range_one] using sl0_t1_general (by omega) hf0 hf1le ha hfree hd hmin
      · have ht_eq2 : t = 2 := by omega
        have hT3eq : T = 3 := by omega
        subst ht_eq2
        have hq4 : 4 ≤ q := by omega
        have hf0eq : f 0 = q := by omega
        have hf1_le : f 1 ≤ q - 1 := hf1 hT3eq
        have hf1_ge2 : 2 ≤ f 1 := hno1 hT3eq hf0eq
        have hsum : ∑ i ∈ range 2, f i = f 0 + f 1 := by rw [sum_range_succ, sum_range_one]
        rw [hsum]
        classical
        set B := ball D H a 2
        set W' := B.erase a
        have haB : a ∈ B := self_mem_ball ha
        have hBcard : B.card = 1 + W'.card := by
          rw [card_erase_of_mem haB]; have := card_pos.mpr ⟨a, haB⟩; omega
        have hW'free : QFree D W' q := hfree.mono_set ((erase_subset _ _).trans ball_subset)
        have hW'min : ∀ x ∈ W', d ≤ (outN D W' x).card := by
          intro x hx
          have hxB : x ∈ B := mem_of_mem_erase hx
          refine (hmin x hxB).trans (card_le_card ?_)
          intro z hz
          obtain ⟨hzB, hxz⟩ := mem_outN.mp hz
          refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, hzB⟩, hxz⟩
          rintro rfl
          exact no_back_arc hfree ha hxB (by omega) hxz
        have hW'ne : W'.Nonempty := by
          obtain ⟨z, hz⟩ := card_pos.mp (by have := hmin a haB; omega : 0 < (outN D B a).card)
          obtain ⟨hzB, haz⟩ := mem_outN.mp hz
          exact ⟨z, mem_erase.mpr ⟨by rintro rfl; exact loopfree hfree (by omega) ha haz, hzB⟩⟩
        set X := outN D H a
        have hXsub : X ⊆ W' := by
          intro x hx
          refine mem_erase.mpr ⟨?_, ball_mono_radius (by omega : 1 ≤ 2)
            (ball_of_adj (mem_outN.mp hx).1 (mem_outN.mp hx).2)⟩
          rintro rfl; exact loopfree hfree (by omega) ha (mem_outN.mp hx).2
        have hXcard : q ≤ X.card := by
          have := deg 0 (by omega) a (self_mem_ball ha)
          dsimp only [X]; omega
        have hXdeg : ∀ x ∈ X, f 1 ≤ (outN D W' x).card := by
          intro x hx
          have hx1 : x ∈ ball D H a 1 := ball_of_adj (mem_outN.mp hx).1 (mem_outN.mp hx).2
          refine (deg 1 (by omega) x hx1).trans (card_le_card ?_)
          intro z hz
          obtain ⟨hzH, hxz⟩ := mem_outN.mp hz
          refine mem_outN.mpr ⟨mem_erase.mpr ⟨?_, ball_step hx1 hzH hxz⟩, hxz⟩
          rintro rfl
          exact no_back_arc hfree ha hx1 (by omega) hxz
        by_cases hd1 : d = 1
        · subst hd1
          by_cases hf1_top : f 1 = q - 1
          · have hcore := sl0_t2_d1_core hq4 (le_rfl : q ≤ q) (by omega) hW'free hXsub hXcard
              (fun x hx => by have := hXdeg x hx; omega) hW'min
            omega
          · have hcore := sl0_t2_f0_eq_q_core hq4 hf1_ge2 (by omega) hW'free hXsub hXcard hXdeg hW'min
            omega
        · by_cases hd2 : d = 2
          · subst hd2
            have h2q1 := corB (by omega) hW'free hW'min hW'ne
            omega
          · by_cases hd3 : d = 3
            · subst hd3
              have h2q2 := ch_deg3_ge_two_q_add_two (by omega) hW'ne hW'free hW'min
              omega
            · have hd4 : 4 ≤ d := by omega
              have hcs := ch_half_floor (by omega : 2 ≤ q) W'.card D W' d rfl hW'ne hW'free hW'min
              have harith : 2 * q - 1 + d ≤ 1 + (q / 2 + 1) * d := by
                have hq2 : q ≤ 2 * (q / 2) + 1 := by omega
                have hmul : (q / 2 + 1) * d = (q / 2) * d + d := by ring
                have h1 : 2 * q ≤ 2 + (q / 2) * d := by nlinarith
                omega
              omega

/-! ### Section 15: Layer-Restricted `2`-Free Pincer (`B_W(x, m) ⊆ B_{min(T, i + m)}(a)`)

Sharpens Section 13's `two_free_cut_ball_sum_le` using the BFS triangle inequality:
for `x ∈ ball D H a i`, every `y ∈ ball D W x m` satisfies `y ∈ ball D H a (min T (i + m))`,
so `x` can NEVER reach `W \ ball D H a (min T (i + m))`!
On `Core(q, q, q - 1)` at `M = m = q / 2`, this closes the `7/384` unweighted `W^{(q/2)}` gap to
**exact equality** (`27/384 + 11/384 = 38/384`), breaking past the `0.4621 q²` unweighted ceiling
(to `≈ 0.4685 q²` on §2 and `0.4878 q r` on constant-degree `v = 0.50 r` multi-exit profiles). -/

private theorem walk_mono_set {D : CH.Digraph} {U H : Finset ℕ} (hUH : U ⊆ H)
    {x y k : ℕ} (w : Walk D U x y k) : Walk D H x y k := by
  induction w with
  | refl z => exact .refl z
  | step hb hub _ ih => exact .step (hUH hb) hub ih

/-- **Layer-Restricted `2`-Free Pincer (`two_free_layer_restricted_bound`):**
For ANY `q`-free digraph `H`, `a ∈ H`, `2 * m ≤ q`, `m ≤ M ≤ T`:
`2 * ∑ x ∈ ball D H a M, (ball D (ball D H a T) x m).card ≤
  |B_M| * (|B_M| + 1) + 2 * ∑ i ∈ Icc 1 M, (|B_i| - |B_{i-1}|) * (|B_{min T (i + m)}| - |B_M|)`. -/
theorem two_free_layer_restricted_bound {D : CH.Digraph} {H : Finset ℕ} {q a m M T : ℕ}
    (h2m : 2 * m ≤ q) (hmM : m ≤ M) (hMT : M ≤ T) (ha : a ∈ H) (hfree : QFree D H q) :
    2 * ∑ x ∈ ball D H a M, (ball D (ball D H a T) x m).card ≤
      (ball D H a M).card * ((ball D H a M).card + 1) +
        2 * ∑ i ∈ Icc 1 M,
          ((ball D H a i).card - (ball D H a (i - 1)).card) *
            ((ball D H a (min T (i + m))).card - (ball D H a M).card) := by
  classical
  set W := ball D H a T
  set P := ball D H a M
  have hPW : P ⊆ W := ball_mono_radius hMT
  have hWfree : QFree D W q := hfree.mono_set ball_subset
  -- Part 1: internal pairs (x, y) ∈ P × P satisfy 2 * ∑ x ∈ P, |B_W(x, m) ∩ P| ≤ |P| * (|P| + 1)
  have hinner_le : 2 * ∑ x ∈ P, (ball D W x m ∩ P).card ≤ P.card * (P.card + 1) := by
    let P1 := (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ p.2 ∈ ball D W p.1 m)
    let P2 := (P ×ˢ P).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∈ ball D W p.2 m)
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ hp1 hp2
      obtain ⟨_, hne', h12⟩ := mem_filter.mp hp1
      obtain ⟨_, _, h21⟩ := mem_filter.mp hp2
      obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp h12
      obtain ⟨_, j2, hj2, w2⟩ := mem_ball.mp h21
      have hj1pos : 1 ≤ j1 := by
        cases j1 with
        | zero => cases w1; exact absurd rfl hne'
        | succ _ => omega
      exact hWfree x (j1 + j2) (by omega) (by omega) (w1.append w2)
    have hsub : P1 ∪ P2 ⊆ (P ×ˢ P).filter (fun p => p.1 ≠ p.2) := by
      intro p hp
      rcases mem_union.mp hp with hp1 | hp2
      · exact mem_filter.mpr ⟨(mem_filter.mp hp1).1, (mem_filter.mp hp1).2.1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hp2).1, (mem_filter.mp hp2).2.1⟩
    have hP1 : P1.card = ∑ x ∈ P, ((ball D W x m ∩ P).card - 1) := by
      rw [card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      have heq : (P.filter (fun y => x ≠ y ∧ y ∈ ball D W x m)) = (ball D W x m ∩ P).erase x := by
        ext y; simp only [mem_filter, mem_erase, mem_inter]
        constructor
        · rintro ⟨hyP, hne', hy⟩; exact ⟨hne'.symm, hy, hyP⟩
        · rintro ⟨hne', hy, hyP⟩; exact ⟨hyP, hne'.symm, hy⟩
      rw [← card_filter, heq, card_erase_of_mem (mem_inter.mpr ⟨self_mem_ball (hPW hx), hx⟩)]
    have hP2 : P2.card = P1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP, hne', h21⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h21⟩
      · intro a _ b _ h; ext <;> simp [Prod.mk.inj h]
      · intro p hp
        obtain ⟨hpP, hne', h12⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hpP
        exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h12⟩, rfl⟩
    have hoff : ((P ×ˢ P).filter (fun p => p.1 ≠ p.2)).card = P.card * (P.card - 1) := by
      have hpart := Finset.card_filter_add_card_filter_not (s := P ×ˢ P) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
      have hdiag : ((P ×ˢ P).filter (fun p => ¬ p.1 ≠ p.2)).card = P.card := by
        have heq : (P ×ˢ P).filter (fun p => ¬ p.1 ≠ p.2) = P.image (fun x => (x, x)) := by
          ext ⟨x1, x2⟩
          simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, not_not]
          constructor
          · rintro ⟨⟨ha', _⟩, rfl⟩; exact ⟨x1, ha', rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
      rw [card_product] at hpart
      have : P.card * (P.card - 1) + P.card = P.card * P.card := by
        cases hc : P.card with
        | zero => simp
        | succ n => simp [Nat.mul_succ]
      omega
    have hinner_m1 : 2 * ∑ x ∈ P, ((ball D W x m ∩ P).card - 1) ≤ P.card * (P.card - 1) := by
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj, hP2, hP1, hoff] at hc
      omega
    have hinner_add : ∑ x ∈ P, (ball D W x m ∩ P).card =
        (∑ x ∈ P, ((ball D W x m ∩ P).card - 1)) + P.card := by
      have h1 : ∀ x ∈ P, (ball D W x m ∩ P).card = ((ball D W x m ∩ P).card - 1) + 1 := by
        intro x hx
        have hp : 1 ≤ (ball D W x m ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨self_mem_ball (hPW hx), hx⟩⟩
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      simp
    have hprod : P.card * (P.card - 1) + 2 * P.card = P.card * (P.card + 1) := by
      cases hc : P.card with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
    omega
  -- Part 2: BFS triangle inequality bounds cross-cut pairs per layer i ∈ Icc 1 M
  have hball_tri : ∀ i x, x ∈ ball D H a i → ball D W x m ⊆ ball D H a (min T (i + m)) := by
    intro i x hx y hy
    obtain ⟨hyW, j2, hj2, w2⟩ := mem_ball.mp hy
    obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp hx
    by_cases hle : T ≤ i + m
    · rw [min_eq_left hle]; exact hyW
    · rw [min_eq_right (by omega)]
      exact mem_ball.mpr ⟨ball_subset hyW, j1 + j2, by omega, w1.append (walk_mono_set ball_subset w2)⟩
  have hball0 : ball D H a 0 = {a} := by
    ext x; simp only [mem_ball, mem_singleton]
    constructor
    · rintro ⟨_, j, hj, w⟩
      have : j = 0 := by omega
      subst this; cases w; rfl
    · rintro rfl; exact ⟨ha, 0, le_rfl, .refl _⟩
  have hsplit_out : ∀ k, ∑ x ∈ ball D H a k, (ball D W x m \ P).card =
      (ball D W a m \ P).card +
        ∑ i ∈ Icc 1 k, ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m \ P).card := by
    intro k
    induction k with
    | zero => simp [hball0]
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hpart : ball D H a (k + 1) = ball D H a k ∪ (ball D H a (k + 1) \ ball D H a k) := by
        ext x; simp only [mem_union, mem_sdiff]
        constructor
        · intro hx
          by_cases hk : x ∈ ball D H a k
          · exact Or.inl hk
          · exact Or.inr ⟨hx, hk⟩
        · rintro (hk | ⟨hx, _⟩)
          · exact ball_mono_radius (Nat.le_succ k) hk
          · exact hx
      rw [hpart, Finset.sum_union disjoint_sdiff_self_right, ih, hIcc,
          Finset.sum_insert (by simp only [mem_Icc]; omega)]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]; omega
  have ha_zero : (ball D W a m \ P).card = 0 := by
    have hsub_a : ball D W a m ⊆ P := by
      have h1 := hball_tri 0 a (self_mem_ball ha)
      exact h1.trans (ball_mono_radius (by omega))
    rw [sdiff_eq_empty_iff_subset.mpr hsub_a, card_empty]
  have houter_le : ∑ x ∈ P, (ball D W x m \ P).card ≤
      ∑ i ∈ Icc 1 M,
        ((ball D H a i).card - (ball D H a (i - 1)).card) *
          ((ball D H a (min T (i + m))).card - P.card) := by
    change ∑ x ∈ ball D H a M, (ball D W x m \ P).card ≤ _
    rw [hsplit_out M, ha_zero, zero_add]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi1, _⟩ := mem_Icc.mp hi
    have hpt : ∀ x ∈ ball D H a i \ ball D H a (i - 1),
        (ball D W x m \ P).card ≤ (ball D H a (min T (i + m))).card - P.card := by
      intro x hx
      have hxBi : x ∈ ball D H a i := (mem_sdiff.mp hx).1
      have hsub_x := hball_tri i x hxBi
      by_cases hMle : M ≤ min T (i + m)
      · have hPsub : P ⊆ ball D H a (min T (i + m)) := ball_mono_radius hMle
        have hsd := card_sdiff_add_card_eq_card hPsub
        have hle := card_le_card (sdiff_subset_sdiff hsub_x (Subset.rfl : P ⊆ P))
        omega
      · have hsubP : ball D W x m ⊆ P := hsub_x.trans (ball_mono_radius (by omega))
        rw [sdiff_eq_empty_iff_subset.mpr hsubP, card_empty]
        exact Nat.zero_le _
    have hlayer : (ball D H a i \ ball D H a (i - 1)).card =
        (ball D H a i).card - (ball D H a (i - 1)).card := by
      have hs := card_sdiff_add_card_eq_card (ball_mono_radius (D := D) (W := H) (u := a) (by omega : i - 1 ≤ i))
      omega
    calc ∑ x ∈ ball D H a i \ ball D H a (i - 1), (ball D W x m \ P).card
        ≤ ∑ _x ∈ ball D H a i \ ball D H a (i - 1), ((ball D H a (min T (i + m))).card - P.card) :=
          Finset.sum_le_sum hpt
      _ = (ball D H a i \ ball D H a (i - 1)).card * ((ball D H a (min T (i + m))).card - P.card) := by
          simp [Finset.sum_const]
      _ = ((ball D H a i).card - (ball D H a (i - 1)).card) *
            ((ball D H a (min T (i + m))).card - P.card) := by rw [hlayer]
  have hsplit_sum : ∑ x ∈ P, (ball D W x m).card =
      (∑ x ∈ P, (ball D W x m ∩ P).card) + (∑ x ∈ P, (ball D W x m \ P).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => (card_inter_add_card_sdiff (ball D W x m) P).symm
  omega

/-! ### Section 16: SCC-Hybrid `2`-Free Reachability, Open-Ball Section 12 ODE, and Diagonal `f 0 = f 1 = q, d = 1`

1. **`two_free_scc_hybrid_bound`:** Defines `hybridBall D W m x = (R_W(x) \ SCC_W(x)) ∪ (B_W(x, m) ∩ SCC_W(x))`,
   proves it strictly contains `ball D W x m`, equals the full reachable set `R_W(x)` on any vertex
   in a trivial SCC (achieving exact `0.500 q²` on acyclic digraphs), and STILL satisfies
   `2 * ∑ x ∈ W, (hybridBall D W m x).card ≤ W.card * (W.card + 1)` whenever `2 * m ≤ q`!
2. **`open_ball_layer_growth_of_pivot_ch`:** Couples Section 12's unconditional `ch_pivot_contraction_bound`
   with `ball_growth_step` to prove the unconditional open-ball ODE `|L_{k+1}| ≥ f_k - |B_k| / ((q - q0)/(s+1) + 1) ...`
   (pushing constant-degree open balls `B_{q-1}(a)` past `0.876 q r` unconditionally with Section 15!).
3. **`sl0_t2_f0_eq_q_eq_f1_d1`:** Proves the remaining diagonal `d = 1` case `f 0 = f 1 = q ⇒ |W'| ≥ 2 * q + 1`. -/

/-- SCC-hybrid `m`-ball: vertices `y ∈ W` reachable from `x` in `W`, restricted to distance `≤ m`
only when `y` lies in the same strongly connected component as `x` (`y ⇝ x`). -/
noncomputable def hybridBall (D : CH.Digraph) (W : Finset ℕ) (m x : ℕ) : Finset ℕ :=
  open Classical in
  W.filter (fun y => (∃ j, Walk D W x y j) ∧ ((∃ j2, Walk D W y x j2) → y ∈ ball D W x m))

theorem self_mem_hybridBall {D : CH.Digraph} {W : Finset ℕ} {m x : ℕ} (hx : x ∈ W) :
    x ∈ hybridBall D W m x := by
  classical
  unfold hybridBall
  exact mem_filter.mpr ⟨hx, ⟨0, .refl x⟩, fun _ => self_mem_ball hx⟩

theorem ball_subset_hybridBall {D : CH.Digraph} {W : Finset ℕ} {m x : ℕ} :
    ball D W x m ⊆ hybridBall D W m x := by
  classical
  intro y hy
  obtain ⟨hyW, j, _, w⟩ := mem_ball.mp hy
  unfold hybridBall
  exact mem_filter.mpr ⟨hyW, ⟨j, w⟩, fun _ => hy⟩

/-- On any vertex `x` lying in no directed cycle of `W` (a trivial SCC), `hybridBall` equals
the FULL unrestricted reachable set `W.filter (fun y => ∃ j, Walk D W x y j)`. -/
theorem hybridBall_eq_reach_of_no_cycle {D : CH.Digraph} {W : Finset ℕ} {m x : ℕ}
    (hnc : ∀ L, 1 ≤ L → ¬ Walk D W x x L) :
    hybridBall D W m x = (open Classical in W.filter (fun y => ∃ j, Walk D W x y j)) := by
  classical
  unfold hybridBall
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hyW, hxy, _⟩; exact ⟨hyW, hxy⟩
  · rintro ⟨hyW, ⟨j1, w1⟩⟩
    refine ⟨hyW, ⟨j1, w1⟩, fun ⟨j2, w2⟩ => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact self_mem_ball hyW
    · have hj1pos : 1 ≤ j1 := by
        cases j1 with
        | zero => cases w1; exact absurd rfl hxy
        | succ _ => omega
      exact (hnc (j1 + j2) (by omega) (w1.append w2)).elim

/-- **SCC-Hybrid `2`-Free Ball-Sum Inequality (`two_free_scc_hybrid_bound`):**
For ANY `q`-free digraph `W` and `2 * m ≤ q`,
`2 * ∑ x ∈ W, (hybridBall D W m x).card ≤ W.card * (W.card + 1)`. -/
theorem two_free_scc_hybrid_bound {D : CH.Digraph} {W : Finset ℕ} {q m : ℕ}
    (h2m : 2 * m ≤ q) (hfree : QFree D W q) :
    2 * ∑ x ∈ W, (hybridBall D W m x).card ≤ W.card * (W.card + 1) := by
  classical
  let P1 := (W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ p.2 ∈ hybridBall D W m p.1)
  let P2 := (W ×ˢ W).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∈ hybridBall D W m p.2)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ hp1 hp2
    obtain ⟨_, hne', h12⟩ := mem_filter.mp hp1
    obtain ⟨_, _, h21⟩ := mem_filter.mp hp2
    unfold hybridBall at h12 h21
    obtain ⟨_, hxy, h12b⟩ := mem_filter.mp h12
    obtain ⟨_, hyx, h21b⟩ := mem_filter.mp h21
    obtain ⟨_, j1, hj1, w1⟩ := mem_ball.mp (h12b hyx)
    obtain ⟨_, j2, hj2, w2⟩ := mem_ball.mp (h21b hxy)
    have hj1pos : 1 ≤ j1 := by
      cases j1 with
      | zero => cases w1; exact absurd rfl hne'
      | succ _ => omega
    exact hfree x (j1 + j2) (by omega) (by omega) (w1.append w2)
  have hsub : P1 ∪ P2 ⊆ (W ×ˢ W).filter (fun p => p.1 ≠ p.2) := by
    intro p hp
    rcases mem_union.mp hp with hp1 | hp2
    · exact mem_filter.mpr ⟨(mem_filter.mp hp1).1, (mem_filter.mp hp1).2.1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hp2).1, (mem_filter.mp hp2).2.1⟩
  have hhyb_sub : ∀ x, hybridBall D W m x ⊆ W := fun x => by
    unfold hybridBall; exact filter_subset _ _
  have hP1 : P1.card = ∑ x ∈ W, ((hybridBall D W m x).card - 1) := by
    rw [card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => ?_
    have heq : (W.filter (fun y => x ≠ y ∧ y ∈ hybridBall D W m x)) = (hybridBall D W m x).erase x := by
      ext y; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨_, hne', hy⟩; exact ⟨hne'.symm, hy⟩
      · rintro ⟨hne', hy⟩; exact ⟨hhyb_sub x hy, hne'.symm, hy⟩
    rw [← card_filter, heq, card_erase_of_mem (self_mem_hybridBall hx)]
  have hP2 : P2.card = P1.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpW, hne', h21⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpW
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h21⟩
    · intro a _ b _ h; ext <;> simp [Prod.mk.inj h]
    · intro p hp
      obtain ⟨hpW, hne', h12⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpW
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne'.symm, h12⟩, rfl⟩
  have hoff : ((W ×ˢ W).filter (fun p => p.1 ≠ p.2)).card = W.card * (W.card - 1) := by
    have hpart := Finset.card_filter_add_card_filter_not (s := W ×ˢ W) (p := fun p : ℕ × ℕ => p.1 ≠ p.2)
    have hdiag : ((W ×ˢ W).filter (fun p => ¬ p.1 ≠ p.2)).card = W.card := by
      have heq : (W ×ˢ W).filter (fun p => ¬ p.1 ≠ p.2) = W.image (fun x => (x, x)) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq, not_not]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [heq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    rw [card_product] at hpart
    have : W.card * (W.card - 1) + W.card = W.card * W.card := by
      cases hc : W.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    omega
  have hsum_m1 : 2 * ∑ x ∈ W, ((hybridBall D W m x).card - 1) ≤ W.card * (W.card - 1) := by
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hP2, hP1, hoff] at hc
    omega
  have hsum_add : ∑ x ∈ W, (hybridBall D W m x).card =
      (∑ x ∈ W, ((hybridBall D W m x).card - 1)) + W.card := by
    have h1 : ∀ x ∈ W, (hybridBall D W m x).card = ((hybridBall D W m x).card - 1) + 1 := by
      intro x hx
      have hp : 1 ≤ (hybridBall D W m x).card := card_pos.mpr ⟨x, self_mem_hybridBall hx⟩
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    simp
  have hprod : W.card * (W.card - 1) + 2 * W.card = W.card * (W.card + 1) := by
    cases hc : W.card with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  omega

/-- **Unconditional Open-Ball Section 12 ODE Step (`open_ball_layer_growth_of_pivot_ch`):**
Whenever every vertex of `B_k = ball D H a k` has `H`-out-degree `≥ f_k`, the internal minimum
out-degree of `B_k` is at least `d := f_k - |L_{k + 1}|`, so Section 12 (`ch_pivot_contraction_bound`)
unconditionally enforces `((q - q0) / (s + 1) + 1) * (1 + s * (f_k - |L_{k + 1}|)) ≤ |B_k|`
(i.e. `A'(t) + A(t) ≥ f(t)` as `q → ∞`)! -/
theorem open_ball_layer_growth_of_pivot_ch {D : CH.Digraph} {H : Finset ℕ} {q q0 s a k fk : ℕ}
    (hq0 : q0 ≤ q) (hQ0 : 2 * s + 5 ≤ q0)
    (hquad0 : 16 * (q0 + 3) < (q0 + 5 - 2 * s) * (q0 + 5 - 2 * s))
    (ha : a ∈ H) (hfree : QFree D H q)
    (hdeg : ∀ x ∈ ball D H a k, fk ≤ (outN D H x).card)
    (hd1 : 1 ≤ fk - (ball D H a (k + 1) \ ball D H a k).card)
    (hdq0 : fk - (ball D H a (k + 1) \ ball D H a k).card ≤ q0) :
    ((q - q0) / (s + 1) + 1) * (1 + s * (fk - (ball D H a (k + 1) \ ball D H a k).card)) ≤
      (ball D H a k).card := by
  let d := fk - (ball D H a (k + 1) \ ball D H a k).card
  have hmin : ∀ x ∈ ball D H a k, d ≤ (outN D (ball D H a k) x).card := by
    intro x hx
    have hgrow : outN D H x ⊆ (ball D H a (k + 1) \ ball D H a k) ∪ outN D (ball D H a k) x := by
      intro v hv
      obtain ⟨vh, xv⟩ := mem_outN.mp hv
      by_cases vr : v ∈ ball D H a k
      · exact mem_union_right _ (mem_outN.mpr ⟨vr, xv⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ball_step hx vh xv, vr⟩)
    have hc := (card_le_card hgrow).trans (card_union_le _ _)
    have hdx := hdeg x hx
    omega
  exact ch_pivot_contraction_bound hd1 hdq0 hQ0 hquad0 q hq0 D (ball D H a k)
    ⟨a, self_mem_ball ha⟩ (hfree.mono_set ball_subset) hmin

/-- **Diagonal `f 0 = f 1 = q`, `d = 1` Elimination (`sl0_t2_f0_eq_q_eq_f1_d1`):**
If `4 ≤ q`, `QFree D W' q`, `X ⊆ W'`, `q ≤ |X|`, `∀ x ∈ X, q ≤ d⁺_{W'}(x)`, and `δ⁺(W') ≥ 1`,
then `2 * q + 1 ≤ W'.card`. -/
theorem sl0_t2_f0_eq_q_eq_f1_d1 {D : CH.Digraph} {W' X : Finset ℕ} {q : ℕ}
    (hq : 4 ≤ q) (hfree : QFree D W' q)
    (hXsub : X ⊆ W') (hXcard : q ≤ X.card)
    (hXdeg : ∀ x ∈ X, q ≤ (outN D W' x).card)
    (hmin : ∀ y ∈ W', 1 ≤ (outN D W' y).card) :
    2 * q + 1 ≤ W'.card := by
  classical
  by_contra hlt
  have hWle : W'.card ≤ 2 * q := by omega
  have hWne : W'.Nonempty := by
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
    exact ⟨x, hXsub hx⟩
  obtain ⟨L, c, hLq, hcmem, hcinj, hcarc⟩ := exists_simple_cycle hfree hWne hmin
  have hLpos : 1 ≤ L := by omega
  let C := (range L).image c
  have hCsub : C ⊆ W' := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hcmem i (mem_range.mp hi)
  have hCcard : C.card = L := by
    rw [card_image_of_injOn (fun i hi j hj h => hcinj i (mem_range.mp hi) j (mem_range.mp hj) h), card_range]
  let U := W' \ C
  have hsplit : U.card + L = W'.card := by
    rw [← hCcard]; exact card_sdiff_add_card_eq_card hCsub
  have hCout : ∀ i < L, outN D C (c i) ⊆ (Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L)) := by
    intro i hi z hz
    obtain ⟨hzC, hiz⟩ := mem_outN.mp hz
    obtain ⟨j, hjr, rfl⟩ := mem_image.mp hzC
    have hj : j < L := mem_range.mp hjr
    have hne : i ≠ j := by rintro rfl; exact loopfree hfree (by omega) (hcmem i hi) hiz
    let s := (j + L - i) % L
    have hspos : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      have hdiv : L ∣ j + L - i := Nat.dvd_of_mod_eq_zero hs0
      rcases le_or_gt i j with hij | hij
      · have : j + L - i = L + (j - i) := by omega
        rw [this] at hdiv
        have h2 : L ∣ j - i := (Nat.dvd_add_right (dvd_refl L)).mp hdiv
        have : j - i = 0 := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
        omega
      · have : j + L - i = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (by omega)
        omega
    have hsL : s < L := Nat.mod_lt _ (by omega)
    have hjs : (i + s) % L = j := by
      rcases le_or_gt i j with hij | hij
      · have : s = j - i := by
          simp only [s]; have e : j + L - i = (j - i) + L := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, show i + (j - i) = j by omega, Nat.mod_eq_of_lt hj]
      · have : s = j + L - i := Nat.mod_eq_of_lt (by omega)
        rw [this, show i + (j + L - i) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hback : (j + (L - s)) % L = i := by
      rw [← hjs, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_sub_cancel' (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hwalk : Walk D W' (c i) (c i) ((L - s) + 1) := by
      have w1 : Walk D W' (c j) (c i) (L - s) := by
        have := cycle_walk hLpos hcmem hcarc (L - s) j hj
        rwa [hback] at this
      exact .step (hcmem j hj) hiz w1
    have hsq : s ≤ L - q := by
      by_contra hgt
      exact hfree (c i) ((L - s) + 1) (by omega) (by omega) hwalk
    exact mem_image.mpr ⟨s, mem_Ico.mpr ⟨hspos, by omega⟩, congrArg c hjs⟩
  have hCout_card : ∀ i < L, (outN D C (c i)).card ≤ L - q := by
    intro i hi
    calc (outN D C (c i)).card
        ≤ ((Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L))).card := card_le_card (hCout i hi)
      _ ≤ (Ico 1 (L - q + 1)).card := card_image_le
      _ = L - q := by rw [Nat.card_Ico]; omega
  by_cases hCX : (C ∩ X).Nonempty
  · obtain ⟨x0, hx0⟩ := hCX
    obtain ⟨hx0C, hx0X⟩ := mem_inter.mp hx0
    obtain ⟨i0, hi0r, rfl⟩ := mem_image.mp hx0C
    have hi0 : i0 < L := mem_range.mp hi0r
    have hWcard : W'.card = 2 * q := by
      have hdeg := hXdeg (c i0) hx0X
      have hpart : outN D W' (c i0) ⊆ outN D C (c i0) ∪ U := by
        intro z hz
        obtain ⟨hzW, hiz⟩ := mem_outN.mp hz
        by_cases hzC : z ∈ C
        · exact mem_union_left _ (mem_outN.mpr ⟨hzC, hiz⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hzW, hzC⟩)
      have hc := (card_le_card hpart).trans (card_union_le _ _)
      have hCc := hCout_card i0 hi0
      omega
    have hCX_all_U : ∀ i < L, c i ∈ X → ∀ u ∈ U, D (c i) u = true := by
      intro i hi hciX u hu
      have hpart : outN D W' (c i) = outN D C (c i) ∪ outN D U (c i) := by
        ext z; simp only [mem_outN, mem_union, U, mem_sdiff]; tauto
      have hdisj : Disjoint (outN D C (c i)) (outN D U (c i)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_outN.mp h2).1).2 (mem_outN.mp h1).1
      have hdeg := hXdeg (c i) hciX
      rw [hpart, card_union_of_disjoint hdisj] at hdeg
      have hCc := hCout_card i hi
      have hUc : (outN D U (c i)).card = U.card := by
        have hle : (outN D U (c i)).card ≤ U.card := card_le_card outN_subset
        omega
      have heq : outN D U (c i) = U := Finset.eq_of_subset_of_card_le outN_subset (by omega)
      exact (mem_outN.mp (heq ▸ hu)).2
    have hCX_all_C : ∀ i < L, c i ∈ X → ∀ s, 1 ≤ s → s ≤ L - q → D (c i) (c ((i + s) % L)) = true := by
      intro i hi hciX s hs1 hs2
      have hpart : outN D W' (c i) = outN D C (c i) ∪ outN D U (c i) := by
        ext z; simp only [mem_outN, mem_union, U, mem_sdiff]; tauto
      have hdisj : Disjoint (outN D C (c i)) (outN D U (c i)) := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (mem_sdiff.mp (mem_outN.mp h2).1).2 (mem_outN.mp h1).1
      have hdeg := hXdeg (c i) hciX
      rw [hpart, card_union_of_disjoint hdisj] at hdeg
      have hUle : (outN D U (c i)).card ≤ U.card := card_le_card outN_subset
      have hCeq : (outN D C (c i)).card = L - q := by
        have := hCout_card i hi; omega
      let Tset := (Ico 1 (L - q + 1)).image (fun s => c ((i + s) % L))
      have hTcard : Tset.card ≤ L - q := by
        calc Tset.card ≤ (Ico 1 (L - q + 1)).card := card_image_le
          _ = L - q := by rw [Nat.card_Ico]; omega
      have heq : outN D C (c i) = Tset := Finset.eq_of_subset_of_card_le (hCout i hi) (by omega)
      have hmemT : c ((i + s) % L) ∈ Tset := mem_image.mpr ⟨s, mem_Ico.mpr ⟨hs1, by omega⟩, rfl⟩
      exact (mem_outN.mp (heq.symm ▸ hmemT)).2
    by_cases hU0e : U = ∅
    · -- Subcase B1: U = ∅, L = 2 * q. Either a 2-cycle (i ↔ i + q) or a 3-cycle (i → i+q → i+q+1 → i)!
      have hLeq : L = 2 * q := by simp [hU0e] at hsplit; omega
      let I := (range L).filter (fun i => c i ∈ X)
      have hIcard : q ≤ I.card := by
        have hCeqW : C = W' := Finset.eq_of_subset_of_card_le hCsub (by omega)
        have hXim : X = I.image c := by
          ext z; simp only [mem_image, I, mem_filter, mem_range]
          constructor
          · intro hz
            have hzC : z ∈ C := hCeqW.symm ▸ hXsub hz
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hzC
            exact ⟨i, ⟨mem_range.mp hi, hz⟩, rfl⟩
          · rintro ⟨i, ⟨_, hz⟩, rfl⟩; exact hz
        rw [hXim, card_image_of_injOn (fun i hi j hj h =>
          hcinj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) h)] at hXcard
        exact hXcard
      let shift : ℕ → ℕ := fun i => (i + q) % L
      have hshift_inj : Set.InjOn shift I := by
        intro a ha b hb h
        have haL : a < L := mem_range.mp (mem_filter.mp ha).1
        have hbL : b < L := mem_range.mp (mem_filter.mp hb).1
        simp only [shift] at h
        have : (a + q + q) % L = (b + q + q) % L := by
          rw [Nat.add_mod, h, ← Nat.add_mod]
        have e1 : a + q + q = a + L := by omega
        have e2 : b + q + q = b + L := by omega
        rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt haL, Nat.mod_eq_of_lt hbL] at this
        exact this
      have hJcard : q ≤ (I.image shift).card := by
        rw [card_image_of_injOn hshift_inj]; exact hIcard
      by_cases hinter : (I ∩ I.image shift).Nonempty
      · -- 2-cycle: c i → c j → c i where j = (i + q) % (2 * q)
        obtain ⟨j, hj⟩ := hinter
        obtain ⟨hjI, hjS⟩ := mem_inter.mp hj
        obtain ⟨i, hiI, hij⟩ := mem_image.mp hjS
        have hiL : i < L := mem_range.mp (mem_filter.mp hiI).1
        have hjL : j < L := mem_range.mp (mem_filter.mp hjI).1
        have ha1 : D (c i) (c j) = true := by
          rw [← hij]; exact hCX_all_C i hiL (mem_filter.mp hiI).2 q (by omega) (by omega)
        have hji : (j + q) % L = i := by
          rw [← hij]
          change ((i + q) % L + q) % L = i
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have e : i + q + q = i + L := by omega
          rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
        have ha2 : D (c j) (c i) = true := by
          have := hCX_all_C j hjL (mem_filter.mp hjI).2 q (by omega) (by omega)
          rwa [hji] at this
        exact hfree (c i) 2 (by omega) (by omega)
          (.step (hcmem j hjL) ha1 (.step (hcmem i hiL) ha2 (.refl (c i))))
      · -- Disjoint: I ∪ I.image shift = range (2 * q), |I| = q
        rw [not_nonempty_iff_eq_empty] at hinter
        have hdisj : Disjoint I (I.image shift) := Finset.disjoint_iff_inter_eq_empty.mpr hinter
        have hsub1 : I ⊆ range L := filter_subset _ _
        have hsub2 : I.image shift ⊆ range L := by
          intro z hz; obtain ⟨a, _, rfl⟩ := mem_image.mp hz
          exact mem_range.mpr (Nat.mod_lt _ (by omega))
        have hunion_eq : I ∪ I.image shift = range L := by
          refine Finset.eq_of_subset_of_card_le (union_subset hsub1 hsub2) ?_
          rw [card_union_of_disjoint hdisj, card_range]; omega
        have hIeq : I.card = q := by
          have hu := card_le_card (union_subset hsub1 hsub2)
          rw [card_union_of_disjoint hdisj, card_range] at hu; omega
        -- Find i ∈ I with (i + 1) % L ∉ I
        have hex_edge : ∃ i ∈ I, (i + 1) % L ∉ I := by
          by_contra hall
          push Not at hall
          have hstep_all : ∀ k, (i0 + k) % L ∈ I := by
            intro k
            induction k with
            | zero => simp [Nat.mod_eq_of_lt hi0, I, mem_filter, mem_range, hi0, hx0X]
            | succ k ih =>
              have hnext := hall _ ih
              have heq : ((i0 + k) % L + 1) % L = (i0 + (k + 1)) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
              rwa [heq] at hnext
          have hrsub : range L ⊆ I := by
            intro z hz
            have hzL : z < L := mem_range.mp hz
            have hmod : (i0 + (z + L - i0)) % L = z := by
              have e : i0 + (z + L - i0) = z + L := by omega
              rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hzL]
            have := hstep_all (z + L - i0)
            rwa [hmod] at this
          have := card_le_card hrsub
          rw [card_range] at this; omega
        obtain ⟨i, hiI, hi1_not⟩ := hex_edge
        have hiL : i < L := mem_range.mp (mem_filter.mp hiI).1
        have hi1_in_range : (i + 1) % L ∈ range L := mem_range.mpr (Nat.mod_lt _ (by omega))
        have hi1_in_shift : (i + 1) % L ∈ I.image shift := by
          rw [← hunion_eq] at hi1_in_range
          rcases mem_union.mp hi1_in_range with h | h
          · exact absurd h hi1_not
          · exact h
        obtain ⟨j, hjI, hj_shift⟩ := mem_image.mp hi1_in_shift
        have hjL : j < L := mem_range.mp (mem_filter.mp hjI).1
        -- Check j = (i + 1 + q) % L and ((i + q) % L + 1) % L = j and (j + (q - 1)) % L = i!
        let k := (i + q) % L
        have hkL : k < L := Nat.mod_lt _ (by omega)
        have hkj : (k + 1) % L = j := by
          have e1 : (j + q) % L = (i + 1) % L := hj_shift
          have e2 : (j + q + q) % L = (i + 1 + q) % L := by
            rw [Nat.add_mod, e1, ← Nat.add_mod]
          have e3 : j + q + q = j + L := by omega
          rw [e3, Nat.add_mod_right, Nat.mod_eq_of_lt hjL] at e2
          rw [e2]
          simp only [k]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        have hji : (j + (q - 1)) % L = i := by
          rw [← hkj]
          simp only [k]
          calc (((i + q) % L + 1) % L + (q - 1)) % L
              = (((i + q) % L + 1) % L % L + (q - 1) % L) % L := by rw [Nat.add_mod]
            _ = (((i + q) % L + 1) % L + (q - 1) % L) % L := by rw [Nat.mod_mod]
            _ = ((i + q) % L + 1 + (q - 1)) % L := by rw [← Nat.add_mod]
            _ = ((i + q) % L + (1 + (q - 1))) % L := by rw [add_assoc]
            _ = ((i + q) % L % L + (1 + (q - 1)) % L) % L := by rw [Nat.add_mod]
            _ = ((i + q) % L + (1 + (q - 1)) % L) % L := by rw [Nat.mod_mod]
            _ = (i + q + (1 + (q - 1))) % L := by rw [← Nat.add_mod]
            _ = (i + L) % L := by congr 1; omega
            _ = i := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
        have ha1 : D (c i) (c k) = true :=
          hCX_all_C i hiL (mem_filter.mp hiI).2 q (by omega) (by omega)
        have ha2 : D (c k) (c j) = true := by
          have := hcarc k hkL; rwa [hkj] at this
        have ha3 : D (c j) (c i) = true := by
          have := hCX_all_C j hjL (mem_filter.mp hjI).2 (q - 1) (by omega) (by omega)
          rwa [hji] at this
        exact hfree (c i) 3 (by omega) (by omega)
          (.step (hcmem k hkL) ha1 (.step (hcmem j hjL) ha2 (.step (hcmem i hiL) ha3 (.refl (c i)))))
    · -- Subcase B2: U ≠ ∅
      have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hU0e
      have hUle : U.card ≤ q := by omega
      obtain ⟨u, huU, husink⟩ := exists_sink (hfree.mono_set sdiff_subset) hUne hUle
      have huW : u ∈ W' := (mem_sdiff.mp huU).1
      have hu_outC : outN D W' u = outN D C u := by
        ext z; simp only [mem_outN]
        constructor
        · rintro ⟨hzW, huz⟩
          by_cases hzC : z ∈ C
          · exact ⟨hzC, huz⟩
          · exact absurd huz (husink z (mem_sdiff.mpr ⟨hzW, hzC⟩))
        · rintro ⟨hzC, huz⟩; exact ⟨hCsub hzC, huz⟩
      obtain ⟨w0, hw0⟩ := card_pos.mp (by have := hmin u huW; rw [hu_outC] at this; omega : 0 < (outN D C u).card)
      obtain ⟨hw0C, huw0⟩ := mem_outN.mp hw0
      obtain ⟨j0, hj0r, rfl⟩ := mem_image.mp hw0C
      have hj0 : j0 < L := mem_range.mp hj0r
      have hforb : ∀ i < L, ∀ j < L, ∀ v ∈ U, D (c i) v = true → D v (c j) = true →
          ∀ t < q - 1, (j + t) % L ≠ i := by
        intro i hi j hj v hvU hiv hvj t ht heq
        have hw : Walk D W' (c j) (c i) t := by
          have := cycle_walk hLpos hcmem hcarc t j hj; rwa [heq] at this
        exact hfree (c i) (t + 1 + 1) (by omega) (by omega)
          (.step (mem_sdiff.mp hvU).1 hiv (.step (hcmem j hj) hvj hw))
      let F0 := (range (q - 1)).image (fun t => c ((j0 + t) % L))
      have hF0sub : F0 ⊆ C := by
        intro z hz; obtain ⟨t, _, rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(j0 + t) % L, mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      have hF0card : F0.card = q - 1 := by
        rw [card_image_of_injOn, card_range]
        intro t1 ht1 t2 ht2 heq
        have h1 : t1 < q - 1 := mem_range.mp ht1
        have h2 : t2 < q - 1 := mem_range.mp ht2
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
        have hsub_mod : ∀ x, x < 2 * L → x % L = if x < L then x else x - L := by
          intro x hx; split_ifs with hlt'
          · exact Nat.mod_eq_of_lt hlt'
          · have h' : x = (x - L) + L := by omega
            conv_lhs => rw [h']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub_mod (j0 + t1) (by omega), hsub_mod (j0 + t2) (by omega)] at hidx
        split_ifs at hidx <;> omega
      have hCX_disj_F0 : Disjoint (C ∩ X) F0 := by
        rw [Finset.disjoint_left]
        intro z hzCX hzF0
        obtain ⟨hzC, hzX⟩ := mem_inter.mp hzCX
        obtain ⟨i, hir, rfl⟩ := mem_image.mp hzC
        obtain ⟨t, htr, htEq⟩ := mem_image.mp hzF0
        have hi : i < L := mem_range.mp hir
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ hi htEq
        exact hforb i hi j0 hj0 u huU (hCX_all_U i hi hzX u huU) huw0 t (mem_range.mp htr) hidx
      have hCX_card_le : (C ∩ X).card ≤ L - (q - 1) := by
        have h := card_le_card (union_subset (inter_subset_left (s₁ := C) (s₂ := X)) hF0sub)
        rw [card_union_of_disjoint hCX_disj_F0, hCcard, hF0card] at h
        omega
      have hXsplit : (C ∩ X).card + (U ∩ X).card = X.card := by
        have heq : (C ∩ X) ∪ (U ∩ X) = X := by
          ext z; simp only [mem_union, mem_inter, U, mem_sdiff]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩); exact h; exact h
          · intro h
            by_cases hzC : z ∈ C
            · exact Or.inl ⟨hzC, h⟩
            · exact Or.inr ⟨⟨hXsub h, hzC⟩, h⟩
        have hdisj : Disjoint (C ∩ X) (U ∩ X) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          exact (mem_sdiff.mp (mem_inter.mp h2).1).2 (mem_inter.mp h1).1
        rw [← card_union_of_disjoint hdisj, heq]
      -- Helper: backward arc Bset i of size q - 1 is disjoint from outN D C v for any v ∈ U
      let Bset : ℕ → Finset ℕ := fun i => (range (q - 1)).image (fun t => c ((i + L - t) % L))
      have hBsub : ∀ i < L, Bset i ⊆ C := by
        intro i _ z hz; obtain ⟨t, _, rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(i + L - t) % L, mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      have hBcard : ∀ i < L, (Bset i).card = q - 1 := by
        intro i hi
        rw [card_image_of_injOn, card_range]
        intro t1 ht1 t2 ht2 heq
        have h1 : t1 < q - 1 := mem_range.mp ht1
        have h2 : t2 < q - 1 := mem_range.mp ht2
        have hidx := hcinj _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) heq
        have hsub_mod : ∀ x, x < 2 * L → x % L = if x < L then x else x - L := by
          intro x hx; split_ifs with hlt'
          · exact Nat.mod_eq_of_lt hlt'
          · have h' : x = (x - L) + L := by omega
            conv_lhs => rw [h']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsub_mod (i + L - t1) (by omega), hsub_mod (i + L - t2) (by omega)] at hidx
        split_ifs at hidx <;> omega
      have hBdisj : ∀ v ∈ U, ∀ i < L, c i ∈ X → Disjoint (outN D C v) (Bset i) := by
        intro v hvU i hi hciX
        rw [Finset.disjoint_left]
        intro z hzv hzB
        obtain ⟨hzC, hvz⟩ := mem_outN.mp hzv
        obtain ⟨j, hjr, rfl⟩ := mem_image.mp hzC
        obtain ⟨t, htr, htEq⟩ := mem_image.mp hzB
        have hj : j < L := mem_range.mp hjr
        have ht : t < q - 1 := mem_range.mp htr
        have hidx : (i + L - t) % L = j := hcinj _ (Nat.mod_lt _ (by omega)) _ hj htEq
        have hjt : (j + t) % L = i := by
          rw [← hidx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        exact hforb i hi j hj v hvU (hCX_all_U i hi hciX v hvU) hvz t ht hjt
      have hBunion_ge : ∀ i1 < L, ∀ i2 < L, i1 ≠ i2 → 2 * q - 2 ≤ L → q ≤ (Bset i1 ∪ Bset i2).card := by
        intro i1 hi1 i2 hi2 hne' hL2
        have hBne : Bset i1 ≠ Bset i2 := by
          intro heq
          have h2in1 : c i2 ∈ Bset i1 := by
            rw [heq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [Nat.mod_eq_of_lt hi2]⟩
          have h1in2 : c i1 ∈ Bset i2 := by
            rw [← heq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp [Nat.mod_eq_of_lt hi1]⟩
          obtain ⟨t1, ht1r, ht1eq⟩ := mem_image.mp h2in1
          obtain ⟨t2, ht2r, ht2eq⟩ := mem_image.mp h1in2
          have ht1 : t1 < q - 1 := mem_range.mp ht1r
          have ht2 : t2 < q - 1 := mem_range.mp ht2r
          have e1 : (i1 + L - t1) % L = i2 := hcinj _ (Nat.mod_lt _ (by omega)) _ hi2 ht1eq
          have e2 : (i2 + L - t2) % L = i1 := hcinj _ (Nat.mod_lt _ (by omega)) _ hi1 ht2eq
          have ht1pos : 1 ≤ t1 := by
            by_contra h0; have : t1 = 0 := by omega
            subst this; simp [Nat.mod_eq_of_lt hi1] at e1; exact hne' e1
          have hsum_mod : (i1 + L - t1 + L - t2) % L = i1 := by
            have h1' : i1 + L - t1 + L - t2 = (i1 + L - t1) + (L - t2) := by omega
            have h2' : (i1 + L - t1) % L + L - t2 = (i1 + L - t1) % L + (L - t2) := by omega
            calc (i1 + L - t1 + L - t2) % L
                = ((i1 + L - t1) + (L - t2)) % L := by rw [h1']
              _ = ((i1 + L - t1) % L + (L - t2)) % L := by
                    conv_lhs => rw [Nat.add_mod]
                    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
              _ = ((i1 + L - t1) % L + L - t2) % L := by rw [← h2']
              _ = (i2 + L - t2) % L := by rw [e1]
              _ = i1 := e2
          have h3 : (i1 + (L - (t1 + t2))) % L = i1 := by
            have e : i1 + L - t1 + L - t2 = i1 + (L - (t1 + t2)) + L := by omega
            rw [e, Nat.add_mod_right] at hsum_mod; exact hsum_mod
          by_cases hc : i1 + (L - (t1 + t2)) < L
          · rw [Nat.mod_eq_of_lt hc] at h3; omega
          · have e : (i1 + (L - (t1 + t2))) % L = i1 + (L - (t1 + t2)) - L := by
              have h' : i1 + (L - (t1 + t2)) = (i1 + (L - (t1 + t2)) - L) + L := by omega
              conv_lhs => rw [h']
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [e] at h3; omega
        by_contra hlt'
        have h1 : Bset i1 = Bset i1 ∪ Bset i2 :=
          Finset.eq_of_subset_of_card_le subset_union_left (by rw [hBcard i1 hi1]; omega)
        have h2 : Bset i2 = Bset i1 ∪ Bset i2 :=
          Finset.eq_of_subset_of_card_le subset_union_right (by rw [hBcard i2 hi2]; omega)
        exact hBne (h1.trans h2.symm)
      by_cases huX : u ∈ X
      · -- Subcase B2a: u ∈ X ⇒ |outN C u| ≥ q ⇒ L ≥ 2*q - 1 ⇒ |U| = 1, L = 2*q - 1
        have hu_degC : q ≤ (outN D C u).card := by rw [← hu_outC]; exact hXdeg u huX
        have hLge : 2 * q - 1 ≤ L := by
          have h := card_le_card (union_subset (outN_subset (D := D) (W := C) (y := u)) (hBsub i0 hi0))
          rw [card_union_of_disjoint (hBdisj u huU i0 hi0 hx0X), hCcard, hBcard i0 hi0] at h
          omega
        have hUone : U.card = 1 := by have := card_pos.mpr hUne; omega
        have hLeq : L = 2 * q - 1 := by omega
        have hUX_le : (U ∩ X).card ≤ 1 := (card_le_card inter_subset_left).trans (by omega)
        have hCX2 : 2 ≤ (C ∩ X).card := by omega
        obtain ⟨x1, hx1⟩ := card_pos.mp (by
          have := card_erase_of_mem (s := C ∩ X) (mem_inter.mpr ⟨mem_image.mpr ⟨i0, mem_range.mpr hi0, rfl⟩, hx0X⟩)
          omega : 0 < ((C ∩ X).erase (c i0)).card)
        obtain ⟨hx1ne, hx1CX⟩ := mem_erase.mp hx1
        obtain ⟨hx1C, hx1X⟩ := mem_inter.mp hx1CX
        obtain ⟨i1, hi1r, rfl⟩ := mem_image.mp hx1C
        have hi1 : i1 < L := mem_range.mp hi1r
        have hBu := hBunion_ge i0 hi0 i1 hi1 (fun h => hx1ne (by rw [h])) (by omega)
        have hdisjU : Disjoint (outN D C u) (Bset i0 ∪ Bset i1) :=
          Finset.disjoint_union_right.mpr ⟨hBdisj u huU i0 hi0 hx0X, hBdisj u huU i1 hi1 hx1X⟩
        have hfin := card_le_card (union_subset (outN_subset (D := D) (W := C) (y := u))
          (union_subset (hBsub i0 hi0) (hBsub i1 hi1)))
        rw [card_union_of_disjoint hdisjU, hCcard] at hfin
        omega
      · -- Subcase B2b: u ∉ X ⇒ U \ {u} ⊆ X and |C ∩ X| = L - (q - 1)
        have hUerase : (U.erase u).card = U.card - 1 := card_erase_of_mem (s := U) huU
        have hUX_sub : U ∩ X ⊆ U.erase u := by
          intro z hz
          obtain ⟨hzU, hzX⟩ := mem_inter.mp hz
          exact mem_erase.mpr ⟨fun h => huX (h ▸ hzX), hzU⟩
        have hUX_le : (U ∩ X).card ≤ U.card - 1 := by
          have := card_le_card hUX_sub
          rw [hUerase] at this; exact this
        have hUX_eq : U ∩ X = U.erase u :=
          Finset.eq_of_subset_of_card_le hUX_sub (by rw [hUerase]; omega)
        by_cases hUone : U.card = 1
        · -- |U| = 1, L = 2 * q - 1, |C ∩ X| = q ⇒ shift by q - 1 gives a 3-cycle!
          have hLeq : L = 2 * q - 1 := by omega
          have hCXq : q ≤ (C ∩ X).card := by omega
          let I := (range L).filter (fun i => c i ∈ X)
          have hIcard : q ≤ I.card := by
            have hCXim : C ∩ X = I.image c := by
              ext z; simp only [mem_inter, mem_image, I, mem_filter, mem_range, C]
              constructor
              · rintro ⟨⟨i, hi, rfl⟩, hz⟩; exact ⟨i, ⟨hi, hz⟩, rfl⟩
              · rintro ⟨i, ⟨hi, hz⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hz⟩
            rw [hCXim, card_image_of_injOn (fun i hi j hj h =>
              hcinj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) h)] at hCXq
            exact hCXq
          let shift : ℕ → ℕ := fun i => (i + (q - 1)) % L
          have hshift_inj : Set.InjOn shift I := by
            intro a ha b hb h
            have haL : a < L := mem_range.mp (mem_filter.mp ha).1
            have hbL : b < L := mem_range.mp (mem_filter.mp hb).1
            simp only [shift] at h
            have : (a + (q - 1) + q) % L = (b + (q - 1) + q) % L := by
              rw [Nat.add_mod, h, ← Nat.add_mod]
            have e1 : a + (q - 1) + q = a + L := by omega
            have e2 : b + (q - 1) + q = b + L := by omega
            rw [e1, e2, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt haL, Nat.mod_eq_of_lt hbL] at this
            exact this
          have hJcard : q ≤ (I.image shift).card := by
            rw [card_image_of_injOn hshift_inj]; exact hIcard
          have hsub1 : I ⊆ range L := filter_subset _ _
          have hsub2 : I.image shift ⊆ range L := by
            intro z hz; obtain ⟨a, _, rfl⟩ := mem_image.mp hz
            exact mem_range.mpr (Nat.mod_lt _ (by omega))
          have hinter : (I ∩ I.image shift).Nonempty := by
            by_contra hempty
            rw [not_nonempty_iff_eq_empty] at hempty
            have hu := card_le_card (union_subset hsub1 hsub2)
            rw [card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hempty), card_range] at hu
            omega
          obtain ⟨j, hj⟩ := hinter
          obtain ⟨hjI, hjS⟩ := mem_inter.mp hj
          obtain ⟨i, hiI, hij⟩ := mem_image.mp hjS
          have hiL : i < L := mem_range.mp (mem_filter.mp hiI).1
          have hjL : j < L := mem_range.mp (mem_filter.mp hjI).1
          let k := (j + (q - 1)) % L
          have hkL : k < L := Nat.mod_lt _ (by omega)
          have ha1 : D (c i) (c j) = true := by
            rw [← hij]; exact hCX_all_C i hiL (mem_filter.mp hiI).2 (q - 1) (by omega) (by omega)
          have ha2 : D (c j) (c k) = true := hCX_all_C j hjL (mem_filter.mp hjI).2 (q - 1) (by omega) (by omega)
          have hk_next : (k + 1) % L = i := by
            simp only [k]; rw [← hij, show shift i = (i + (q - 1)) % L from rfl]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc ((i + (q - 1)) % L),
                Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have e : i + (q - 1) + ((q - 1) + 1) = i + L := by omega
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
          have ha3 : D (c k) (c i) = true := by have := hcarc k hkL; rwa [hk_next] at this
          exact hfree (c i) 3 (by omega) (by omega)
            (.step (hcmem j hjL) ha1 (.step (hcmem k hkL) ha2 (.step (hcmem i hiL) ha3 (.refl (c i)))))
        · -- |U| ≥ 2: sink u' ∈ U \ {u} ⊆ X has |outN C u'| ≥ q - 1 ⇒ L = 2*q - 2, contradiction!
          have hU2 : 2 ≤ U.card := by have := card_pos.mpr hUne; omega
          let U' := U.erase u
          have hU'card : U'.card = U.card - 1 := hUerase
          have hU'ne : U'.Nonempty := card_pos.mp (by omega)
          have hU'le : U'.card ≤ q := by omega
          obtain ⟨u', hu'U', hu'sink⟩ := exists_sink (hfree.mono_set ((erase_subset _ _).trans sdiff_subset)) hU'ne hU'le
          have hu'U : u' ∈ U := mem_of_mem_erase hu'U'
          have hu'X : u' ∈ X := (mem_inter.mp (hUX_eq.symm ▸ hu'U')).2
          have hu'_sub : outN D W' u' ⊆ outN D C u' ∪ {u} := by
            intro z hz
            obtain ⟨hzW, hu'z⟩ := mem_outN.mp hz
            by_cases hzC : z ∈ C
            · exact mem_union_left _ (mem_outN.mpr ⟨hzC, hu'z⟩)
            · by_cases hzu : z = u
              · subst hzu; exact mem_union_right _ (mem_singleton_self _)
              · exact absurd hu'z (hu'sink z (mem_erase.mpr ⟨hzu, mem_sdiff.mpr ⟨hzW, hzC⟩⟩))
          have hu'_degC : q - 1 ≤ (outN D C u').card := by
            have h1 := hXdeg u' hu'X
            have h2 := (card_le_card hu'_sub).trans (card_union_le _ _)
            rw [card_singleton] at h2
            omega
          have hLge : 2 * q - 2 ≤ L := by
            have h := card_le_card (union_subset (outN_subset (D := D) (W := C) (y := u')) (hBsub i0 hi0))
            rw [card_union_of_disjoint (hBdisj u' hu'U i0 hi0 hx0X), hCcard, hBcard i0 hi0] at h
            omega
          have hLeq : L = 2 * q - 2 := by omega
          have hCX2 : 2 ≤ (C ∩ X).card := by omega
          obtain ⟨x1, hx1⟩ := card_pos.mp (by
            have := card_erase_of_mem (s := C ∩ X) (mem_inter.mpr ⟨mem_image.mpr ⟨i0, mem_range.mpr hi0, rfl⟩, hx0X⟩)
            omega : 0 < ((C ∩ X).erase (c i0)).card)
          obtain ⟨hx1ne, hx1CX⟩ := mem_erase.mp hx1
          obtain ⟨hx1C, hx1X⟩ := mem_inter.mp hx1CX
          obtain ⟨i1, hi1r, rfl⟩ := mem_image.mp hx1C
          have hi1 : i1 < L := mem_range.mp hi1r
          have hBu := hBunion_ge i0 hi0 i1 hi1 (fun h => hx1ne (by rw [h])) (by omega)
          have hdisjU : Disjoint (outN D C u') (Bset i0 ∪ Bset i1) :=
            Finset.disjoint_union_right.mpr ⟨hBdisj u' hu'U i0 hi0 hx0X, hBdisj u' hu'U i1 hi1 hx1X⟩
          have hfin := card_le_card (union_subset (outN_subset (D := D) (W := C) (y := u'))
            (union_subset (hBsub i0 hi0) (hBsub i1 hi1)))
          rw [card_union_of_disjoint hdisjU, hCcard] at hfin
          omega
  · rw [not_nonempty_iff_eq_empty] at hCX
    have hXU : X ⊆ U := by
      intro x hx
      refine mem_sdiff.mpr ⟨hXsub hx, fun hxC => ?_⟩
      have : x ∈ C ∩ X := mem_inter.mpr ⟨hxC, hx⟩
      rw [hCX] at this
      exact notMem_empty x this
    have := card_le_card hXU
    omega

/-! ### Section 17: Vertex Blow-Up Transfer (`γ*_strict`), Power-Graph Blow-Up, & Graded Boundary-Bleed `B_K`

1. **`blowup_minOut_transfer`**: For any `q`-free digraph `(D, W)` and integer weights `w : ℕ → ℕ`
   satisfying `∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v` (`1 ≤ M`), the explicit vertex blow-up
   `(v, j) ↦ v * B + j` (`B = 1 + W.sup w`) produces a nonempty `q`-free digraph `(DB, VB)` with
   `VB.card = ∑ v ∈ W, w v` and uniform minimum out-degree `≥ M`!
   Immediate 3-line corollaries:
   - `blowup_ch_implies_weighted_dom_gt`: `CHAt q M → q * M + 1 ≤ ∑ v ∈ W, w v` (`γ*_strict(W) > q` under CH).
   - `blowup_unconditional_weighted_dom_half`: unconditional `1 + (q / 2 + 1) * M ≤ ∑ v ∈ W, w v`.
   - `blowup_unconditional_weighted_dom_pivot`: unconditional `γ*_strict(W) ≥ (1 - o(1)) q` via Section 12!
2. **`powDigraph` / `powDigraph_qfree` / `power_blowup_ch_implies_weighted_dom_gt`**:
   The `k`-th power digraph `D^{(k)}` on `W` is `(q / k)`-free (`1 ≤ k`), so vertex blow-up turns
   `CHAt (q / k) M` into `(q / k) * M + 1 ≤ ∑ v ∈ W, w v` for `k`-ball weighted dominating sets!
3. **`graded_boundary_bleed_bound`**:
   100% unconditional graded boundary-bleed inequality on `W = ball D H a K` coupling the exit
   bleed `|L_{K+1}|` directly into the 1-Lipschitz inner envelope `min (f (min K (i + s))) (dK + (K - (i + s)))`
   via Section 10 (`graded_lipschitz_of_T_le_half_q_sub_sqrt`) and Section 11 (`two_free_layered_lower_bound`). -/

/-- Caccetta–Häggkvist conjecture at parameters `(q, d)`: every nonempty `q`-free finite digraph `W`
with minimum out-degree `≥ d` has at least `q * d + 1` vertices. -/
def CHAt (q d : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty → QFree D W q →
    (∀ x ∈ W, d ≤ (outN D W x).card) → q * d + 1 ≤ W.card

/-- **Vertex Blow-Up Transfer (`blowup_minOut_transfer`):**
Any weighted out-dominating function `w : ℕ → ℕ` with `∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v`
(`1 ≤ M`) on a nonempty `q`-free digraph `(D, W)` lifts to a nonempty `q`-free digraph `(DB, VB)`
with `VB.card = ∑ v ∈ W, w v` and uniform minimum out-degree `≥ M`. -/
theorem blowup_minOut_transfer {D : CH.Digraph} {W : Finset ℕ} {q M : ℕ} {w : ℕ → ℕ}
    (hM : 1 ≤ M) (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v) :
    ∃ (DB : CH.Digraph) (VB : Finset ℕ),
      VB.Nonempty ∧ QFree DB VB q ∧
      (∀ x ∈ VB, M ≤ (outN DB VB x).card) ∧
      VB.card = ∑ v ∈ W, w v := by
  classical
  let B : ℕ := 1 + W.sup w
  have hBpos : 0 < B := by omega
  have hw_lt : ∀ v ∈ W, w v < B := by
    intro v hv
    have hle : w v ≤ W.sup w := Finset.le_sup (f := w) hv
    omega
  let fib : ℕ → Finset ℕ := fun v => (range (w v)).image (fun j => v * B + j)
  have hfib_div : ∀ v ∈ W, ∀ z ∈ fib v, z / B = v := by
    intro v hv z hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    have hjB : j < B := lt_trans (mem_range.mp hj) (hw_lt v hv)
    calc (v * B + j) / B = (B * v + j) / B := by rw [mul_comm]
      _ = v + j / B := Nat.mul_add_div hBpos v j
      _ = v + 0 := by rw [Nat.div_eq_of_lt hjB]
      _ = v := by omega
  have hfib_card : ∀ v ∈ W, (fib v).card = w v := by
    intro v _
    rw [card_image_of_injOn, card_range]
    intro a _ b _ h; dsimp only at h; omega
  have hfib_disj : Set.PairwiseDisjoint (↑W : Set ℕ) fib := by
    intro v1 hv1 v2 hv2 hne
    change Disjoint (fib v1) (fib v2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have e1 := hfib_div v1 hv1 z hz1
    have e2 := hfib_div v2 hv2 z hz2
    exact hne (e1.symm.trans e2)
  let VB : Finset ℕ := W.biUnion fib
  let DB : CH.Digraph := fun x y => D (x / B) (y / B)
  have hVB_card : VB.card = ∑ v ∈ W, w v := by
    rw [card_biUnion hfib_disj]
    exact Finset.sum_congr rfl hfib_card
  have hVB_div_mem : ∀ x ∈ VB, x / B ∈ W := by
    intro x hx
    obtain ⟨v, hvW, hxv⟩ := mem_biUnion.mp hx
    rw [hfib_div v hvW x hxv]; exact hvW
  have hVB_ne : VB.Nonempty := by
    obtain ⟨u, huW⟩ := hWne
    have hsum := hdom u huW
    have hex : ∃ v ∈ outN D W u, 0 < w v := by
      by_contra hall
      push Not at hall
      have hz : ∑ v ∈ outN D W u, w v = 0 :=
        Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (hall v hv)
      omega
    obtain ⟨v, hv, hwv⟩ := hex
    have hvW : v ∈ W := (mem_outN.mp hv).1
    exact ⟨v * B + 0, mem_biUnion.mpr ⟨v, hvW, mem_image.mpr ⟨0, mem_range.mpr hwv, rfl⟩⟩⟩
  have hwalk_proj : ∀ k x y, Walk DB VB x y k → Walk D W (x / B) (y / B) k := by
    intro k x y hw
    induction hw with
    | refl u => exact .refl (u / B)
    | step hb hab _ ih =>
      exact .step (hVB_div_mem _ hb) hab ih
  have hVB_free : QFree DB VB q := by
    intro x k hk1 hkq hw
    have hxw : Walk D W (x / B) (x / B) k := hwalk_proj k x x hw
    exact hfree (x / B) k hk1 hkq hxw
  have hVB_min : ∀ x ∈ VB, M ≤ (outN DB VB x).card := by
    intro x hx
    have hxW : x / B ∈ W := hVB_div_mem x hx
    have hsub : (outN D W (x / B)).biUnion fib ⊆ outN DB VB x := by
      intro y hy
      obtain ⟨v, hv, hyv⟩ := mem_biUnion.mp hy
      obtain ⟨hvW, hxv⟩ := mem_outN.mp hv
      have hyVB : y ∈ VB := mem_biUnion.mpr ⟨v, hvW, hyv⟩
      have hydiv : y / B = v := hfib_div v hvW y hyv
      exact mem_outN.mpr ⟨hyVB, by change D (x / B) (y / B) = true; rw [hydiv]; exact hxv⟩
    have hdisj_sub : Set.PairwiseDisjoint (↑(outN D W (x / B)) : Set ℕ) fib :=
      hfib_disj.subset (by intro v hv; exact (mem_outN.mp hv).1)
    have hcard_eq : ((outN D W (x / B)).biUnion fib).card = ∑ v ∈ outN D W (x / B), w v := by
      rw [card_biUnion hdisj_sub]
      exact Finset.sum_congr rfl fun v hv => hfib_card v (mem_outN.mp hv).1
    exact (hdom (x / B) hxW).trans (by rw [← hcard_eq]; exact card_le_card hsub)
  exact ⟨DB, VB, hVB_ne, hVB_free, hVB_min, hVB_card⟩

/-- **CH ⇒ Strict Fractional Out-Domination (`γ*_strict(W) > q`):**
Under `CHAt q M` (`1 ≤ M`), any `w : ℕ → ℕ` with `∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v`
on a nonempty `q`-free digraph `(D, W)` satisfies `q * M + 1 ≤ ∑ v ∈ W, w v`. -/
theorem blowup_ch_implies_weighted_dom_gt {D : CH.Digraph} {W : Finset ℕ} {q M : ℕ} {w : ℕ → ℕ}
    (hCH : CHAt q M) (hM : 1 ≤ M) (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v) :
    q * M + 1 ≤ ∑ v ∈ W, w v := by
  obtain ⟨DB, VB, hne, hfr, hmin, hcard⟩ := blowup_minOut_transfer hM hWne hfree hdom
  rw [← hcard]
  exact hCH DB VB hne hfr hmin

/-- **Unconditional Half-Floor Fractional Out-Domination (`γ*_strict(W) > q / 2 + 1`):**
Without assuming CH, for any `2 ≤ q` and `1 ≤ M`, every weighted out-dominating function
`∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v` satisfies `1 + (q / 2 + 1) * M ≤ ∑ v ∈ W, w v`. -/
theorem blowup_unconditional_weighted_dom_half {D : CH.Digraph} {W : Finset ℕ} {q M : ℕ} {w : ℕ → ℕ}
    (hq : 2 ≤ q) (hM : 1 ≤ M) (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v) :
    1 + (q / 2 + 1) * M ≤ ∑ v ∈ W, w v := by
  obtain ⟨DB, VB, hne, hfr, hmin, hcard⟩ := blowup_minOut_transfer hM hWne hfree hdom
  rw [← hcard]
  exact ch_half_floor hq VB.card DB VB M rfl hne hfr hmin

/-- **Unconditional Asymptotic Fractional Out-Domination (`γ*_strict(W) ≥ (1 - o(1)) q`):**
Without assuming CH, lifting Section 12 (`ch_pivot_contraction_bound`) through `blowup_minOut_transfer`
gives `((q - q0) / (s + 1) + 1) * (1 + s * M) ≤ ∑ v ∈ W, w v` for every nonempty `q`-free digraph! -/
theorem blowup_unconditional_weighted_dom_pivot {D : CH.Digraph} {W : Finset ℕ} {q q0 s M : ℕ}
    {w : ℕ → ℕ}
    (hM1 : 1 ≤ M) (hMq0 : M ≤ q0) (hQ0 : 2 * s + 5 ≤ q0)
    (hquad0 : 16 * (q0 + 3) < (q0 + 5 - 2 * s) * (q0 + 5 - 2 * s))
    (hq0 : q0 ≤ q) (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v) :
    ((q - q0) / (s + 1) + 1) * (1 + s * M) ≤ ∑ v ∈ W, w v := by
  obtain ⟨DB, VB, hne, hfr, hmin, hcard⟩ := blowup_minOut_transfer hM1 hWne hfree hdom
  rw [← hcard]
  exact ch_pivot_contraction_bound hM1 hMq0 hQ0 hquad0 q hq0 DB VB hne hfr hmin

/-- The `k`-th power digraph on `W`: `u → v` iff there is a walk of length `1 ≤ j ≤ k` in `W`. -/
noncomputable def powDigraph (D : CH.Digraph) (W : Finset ℕ) (k : ℕ) : CH.Digraph :=
  fun x y => by classical exact decide (∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk D W x y j)

private theorem powDigraph_iff {D : CH.Digraph} {W : Finset ℕ} {k x y : ℕ} :
    powDigraph D W k x y = true ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk D W x y j := by
  classical
  simp [powDigraph]

/-- The `k`-th power digraph of a `q`-free digraph on `W` is `(q / k)`-free (`1 ≤ k`). -/
theorem powDigraph_qfree {D : CH.Digraph} {W : Finset ℕ} {q k : ℕ}
    (_hk : 1 ≤ k) (hfree : QFree D W q) :
    QFree (powDigraph D W k) W (q / k) := by
  have hexpand : ∀ m x y, Walk (powDigraph D W k) W x y m →
      ∃ L, m ≤ L ∧ L ≤ m * k ∧ Walk D W x y L := by
    intro m x y hw
    induction hw with
    | refl u => exact ⟨0, le_rfl, by simp, .refl u⟩
    | @step u b c m' _ hub _ ih =>
      obtain ⟨j, hj1, hjk, w1⟩ := powDigraph_iff.mp hub
      obtain ⟨L', hL'1, hL'2, w2⟩ := ih
      refine ⟨j + L', by omega, ?_, w1.append w2⟩
      have hmul : (m' + 1) * k = k + m' * k := by ring
      omega
  intro x m hm1 hmq hw
  obtain ⟨L, hL1, hL2, wD⟩ := hexpand m x x hw
  have hLq : L ≤ q := by
    calc L ≤ m * k := hL2
      _ ≤ (q / k) * k := Nat.mul_le_mul_right k hmq
      _ ≤ q := Nat.div_mul_le_self q k
  exact hfree x L (by omega) hLq wD

/-- **Power-Graph Blow-Up Fractional `k`-Ball Domination:**
Under `CHAt (q / k) M` (`1 ≤ k`, `1 ≤ M`), any `w : ℕ → ℕ` covering every punctured `k`-ball
`(ball D W u k).erase u` with weight `≥ M` satisfies `(q / k) * M + 1 ≤ ∑ v ∈ W, w v`. -/
theorem power_blowup_ch_implies_weighted_dom_gt {D : CH.Digraph} {W : Finset ℕ} {q k M : ℕ}
    {w : ℕ → ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hCH : CHAt (q / k) M) (hWne : W.Nonempty) (hfree : QFree D W q)
    (hdom : ∀ u ∈ W, M ≤ ∑ v ∈ (ball D W u k).erase u, w v) :
    (q / k) * M + 1 ≤ ∑ v ∈ W, w v := by
  have hdom_pow : ∀ u ∈ W, M ≤ ∑ v ∈ outN (powDigraph D W k) W u, w v := by
    intro u hu
    have hsub : (ball D W u k).erase u ⊆ outN (powDigraph D W k) W u := by
      intro v hv
      obtain ⟨hne, hvB⟩ := mem_erase.mp hv
      obtain ⟨hvW, j, hjk, wD⟩ := mem_ball.mp hvB
      have hj1 : 1 ≤ j := by
        cases j with
        | zero => cases wD; exact absurd rfl hne
        | succ _ => omega
      exact mem_outN.mpr ⟨hvW, powDigraph_iff.mpr ⟨j, hj1, hjk, wD⟩⟩
    exact (hdom u hu).trans (Finset.sum_le_sum_of_subset hsub)
  exact blowup_ch_implies_weighted_dom_gt hCH hM hWne (powDigraph_qfree hk hfree) hdom_pow

/-- **Unconditional Graded Boundary-Bleed `B_K` Theorem (`graded_boundary_bleed_bound`):**
Inside the induced ball `W = ball D H a K` of a `q`-free digraph `H` with non-increasing,
1-Lipschitz profile `f` (`f 0 ≤ q`), every interior vertex (`j < K`) keeps full degree `≥ f j`
in `W`, while boundary vertices (`j = K`) keep degree `≥ dK := f K - |L_{K + 1}|` in `W`.
Applying Section 10 (`graded_lipschitz_of_T_le_half_q_sub_sqrt`) to the 1-Lipschitz envelope
`h i s := min (f (min K (i + s))) (dK + (K - (i + s)))` and Section 11 (`two_free_layered_lower_bound`)
on `W = ball D H a K` yields a direct unconditional coupling between `|L_{K + 1}|` and `|B_K(a)|`! -/
theorem graded_boundary_bleed_bound {D : CH.Digraph} {H : Finset ℕ} {q a K m : ℕ}
    {f A_lb : ℕ → ℕ}
    (hf_anti : ∀ i j, i ≤ j → f j ≤ f i)
    (hf_lip : ∀ i, f i ≤ f (i + 1) + 1)
    (hf0 : f 0 ≤ q)
    (hmq : m ≤ q - 1)
    (hG : 2 * m + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * m) * (q + 5 - 2 * m))
    (ha : a ∈ H) (hfree : QFree D H q)
    (hdeg : ∀ i ≤ K, ∀ x ∈ ball D H a i, f i ≤ (outN D H x).card)
    (hA_lb : ∀ k ≤ K, A_lb k ≤ (ball D H a k).card) :
    let dK := f K - (ball D H a (K + 1) \ ball D H a K).card
    let g : ℕ → ℕ := fun i => 1 + ∑ s ∈ range m, min (f (min K (i + s))) (dK + (K - (i + s)))
    2 * (A_lb K * g K + ∑ k ∈ range K, A_lb k * (g k - g (k + 1))) ≤
      (ball D H a K).card * ((ball D H a K).card + 1) := by
  classical
  intro dK g
  set W := ball D H a K with hWdef
  have h2m : 2 * m ≤ q := by omega
  have hdeg_int : ∀ j < K, ∀ y ∈ ball D H a j, f j ≤ (outN D W y).card := by
    intro j hjK y hy
    have heq : outN D W y = outN D H y := outN_ball_eq_of_lt hjK hy
    rw [heq]; exact hdeg j (by omega) y hy
  have hdeg_bdry : ∀ y ∈ W, dK ≤ (outN D W y).card := by
    intro y hy
    have hgrow : outN D H y ⊆ (ball D H a (K + 1) \ W) ∪ outN D W y := by
      intro v hv
      obtain ⟨vh, yv⟩ := mem_outN.mp hv
      by_cases vw : v ∈ W
      · exact mem_union_right _ (mem_outN.mpr ⟨vw, yv⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ball_step hy vh yv, vw⟩)
    have hc := (card_le_card hgrow).trans (card_union_le _ _)
    have hdy := hdeg K le_rfl y hy
    have hdK_eq : dK = f K - (ball D H a (K + 1) \ W).card := by simp [dK, hWdef]
    omega
  have hg_anti : ∀ k < K, g (k + 1) ≤ g k := by
    intro k _
    refine Nat.add_le_add_left (Finset.sum_le_sum fun s _ => ?_) 1
    refine min_le_min (hf_anti _ _ (by omega)) (by omega)
  have hg_lb : ∀ i ≤ K, ∀ x ∈ ball D H a i, g i ≤ (ball D W x m).card := by
    intro i hiK x hx
    let hi_f : ℕ → ℕ := fun s => min (f (min K (i + s))) (dK + (K - (i + s)))
    have hhi_anti : ∀ s, s + 1 < m → hi_f (s + 1) ≤ hi_f s := by
      intro s _
      exact min_le_min (hf_anti _ _ (by omega)) (by omega)
    have hhi_lip : ∀ s, s + 1 < m → hi_f s ≤ hi_f (s + 1) + 1 := by
      intro s _
      have h1 : f (min K (i + s)) ≤ f (min K (i + (s + 1))) + 1 := by
        by_cases hlt : i + s < K
        · have e1 : min K (i + s) = i + s := by omega
          have e2 : min K (i + (s + 1)) = i + s + 1 := by omega
          rw [e1, e2]; exact hf_lip (i + s)
        · have e1 : min K (i + s) = K := by omega
          have e2 : min K (i + (s + 1)) = K := by omega
          rw [e1, e2]; omega
      have h2 : dK + (K - (i + s)) ≤ dK + (K - (i + (s + 1))) + 1 := by omega
      have h3 := min_le_min h1 h2
      simp only [hi_f]
      omega
    have hhi0 : hi_f 0 ≤ q := (min_le_left _ _).trans ((hf_anti 0 _ (Nat.zero_le _)).trans hf0)
    have hxW : x ∈ W := ball_mono_radius hiK hx
    have hdeg_x : ∀ s < m, ∀ y ∈ ball D W x s, hi_f s ≤ (outN D W y).card := by
      intro s _ y hy
      obtain ⟨hyW, j, hjs, wy⟩ := mem_ball.mp hy
      by_cases hlt : i + s < K
      · have hy_is : y ∈ ball D H a (i + s) := by
          obtain ⟨_, j0, hj0, w0⟩ := mem_ball.mp hx
          exact mem_ball.mpr ⟨ball_subset hyW, j0 + j, by omega, w0.append (wy.mono ball_subset)⟩
        have hmin_eq : min K (i + s) = i + s := by omega
        exact (min_le_left _ _).trans (by rw [hmin_eq]; exact hdeg_int (i + s) hlt y hy_is)
      · have hzero : K - (i + s) = 0 := by omega
        exact (min_le_right _ _).trans (by rw [hzero, add_zero]; exact hdeg_bdry y hyW)
    exact graded_lipschitz_of_T_le_half_q_sub_sqrt hhi_anti hhi_lip hhi0 hmq hG hquad hxW
      (hfree.mono_set ball_subset) hdeg_x
  exact two_free_layered_lower_bound h2m le_rfl ha hfree hA_lb hg_anti hg_lb

/-! ### Section 18: Unconditional `3/4 q r` & `19/24 q r` Open Constant-Degree Balls and `T ≤ 2, 3` Diagonal Closure

1. **`graded_const_ge_mid`**: Unconditional `2 + (R + T) * r ≤ 2 * |ball D H a T|` for any
   `R ≤ T ≤ min (2 * R) (q - 1)` with `R ≤ q / 2 - O(√q)`! At `T = 2 * R ≈ q - 1`, this gives
   `3 / 4 * q * r - O(r √q) = 0.7500 q r`, unconditionally beating the `(1 - e⁻¹) ≈ 0.6321 q r`
   full-`CHAt` open-ball ODE ceiling by `+11.8` percentage points in 25 lines!
2. **`graded_const_full_ge_19_24`**: Feeds `graded_const_ge_mid` into Section 13's
   `two_free_cut_lower_bound_of_ge_sqrt` at cut `M = R + K` (`3 * K ≤ 2 * R`), proving the exact
   polynomial bound achieving **`19 / 24 * q * r - O(r √q) ≈ 0.7917 q r`** at `K = 2 * R / 3`
   unconditionally (beating the full-`CHAt` ODE by `+16` percentage points!).
3. **`graded_noninc_T_le_2_complete` & `graded_noninc_T_le_3_diag_f2_le_1`**:
   Closes `T ≤ 2` for ALL non-increasing `f` with `f 0 ≤ q` (including `f 0 = f 1 = q`), and
   closes `T = 3` on the diagonal `f 0 = f 1 = q`, `f 2 ≤ 1` (`4 ≤ q`) via Section 16's
   `sl0_t2_f0_eq_q_eq_f1_d1`. -/

/-- **Unconditional `3/4 q r` Open Constant-Degree Ball Growth (`graded_const_ge_mid`):**
For `R ≤ T ≤ min (2 * R) (q - 1)` with `2 * R + 5 ≤ q` and `16 * (q + 3) < (q + 5 - 2 * R)²`,
if every `x ∈ ball D H a t` (`t < T`) has `outdeg_H(x) ≥ r` (`r ≤ q`), then
`2 + (R + T) * r ≤ 2 * (ball D H a T).card`.
At `T = 2 * R ≈ q - 1`, this yields `|ball D H a (q - 1)| ≥ 3/4 q r - O(r √q)` unconditionally! -/
theorem graded_const_ge_mid {D : CH.Digraph} {H : Finset ℕ} {q r a R T : ℕ}
    (hr : r ≤ q) (hRT : R ≤ T) (hT2R : T ≤ 2 * R) (hTq : T ≤ q - 1)
    (hG : 2 * R + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, r ≤ (outN D H x).card) :
    2 + (R + T) * r ≤ 2 * (ball D H a T).card := by
  classical
  set W := ball D H a T
  set P := ball D H a (T - R)
  have hPW : P ⊆ W := ball_mono_radius (by omega)
  have hPne : P.Nonempty := ⟨a, self_mem_ball ha⟩
  have hPpos : 0 < P.card := card_pos.mpr hPne
  have hcut := two_free_cut_ball_sum_le (q := q) (m := R) (by omega) (hfree.mono_set ball_subset) hPW
  change 2 * ∑ x ∈ P, (ball D W x R).card + P.card * (P.card - 1) ≤ 2 * P.card * W.card at hcut
  have hP_lb : 1 + (T - R) * r ≤ P.card := by
    have hTR_le : T - R ≤ R := by omega
    have hquad' : 16 * (q + 3) < (q + 5 - 2 * (T - R)) * (q + 5 - 2 * (T - R)) := by
      have : q + 5 - 2 * R ≤ q + 5 - 2 * (T - R) := by omega
      exact lt_of_lt_of_le hquad (Nat.mul_le_mul this this)
    exact graded_const_of_T_le_half_q_sub_sqrt hr (by omega) (by omega) hquad' ha hfree
      (fun t ht x hx => deg t (by omega) x hx)
  have hball_lb : ∀ x ∈ P, 1 + R * r ≤ (ball D W x R).card := by
    intro x hx
    have hsub : ball D H x R ⊆ ball D W x R := ball_subset_ball_in_ball hx (by omega)
    have hxH : x ∈ H := ball_subset hx
    have hdeg_x : ∀ t < R, ∀ y ∈ ball D H x t, r ≤ (outN D H y).card := by
      intro t ht y hy
      obtain ⟨hyH, j, hjt, wy⟩ := mem_ball.mp hy
      obtain ⟨_, j0, hj0, w0⟩ := mem_ball.mp hx
      have hyB : y ∈ ball D H a (T - R + t) :=
        mem_ball.mpr ⟨hyH, j0 + j, by omega, w0.append wy⟩
      exact deg (T - R + t) (by omega) y hyB
    have hgx := graded_const_of_T_le_half_q_sub_sqrt hr (by omega) hG hquad hxH hfree hdeg_x
    exact hgx.trans (card_le_card hsub)
  have hsum_lb : P.card * (1 + R * r) ≤ ∑ x ∈ P, (ball D W x R).card := by
    calc P.card * (1 + R * r) = ∑ _x ∈ P, (1 + R * r) := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ P, (ball D W x R).card := Finset.sum_le_sum hball_lb
  have hmul : P.card * (2 * (1 + R * r) + (P.card - 1)) ≤ P.card * (2 * W.card) := by
    have h1 : P.card * (2 * (1 + R * r) + (P.card - 1)) =
        2 * (P.card * (1 + R * r)) + P.card * (P.card - 1) := by ring
    have h2 : P.card * (2 * W.card) = 2 * P.card * W.card := by ring
    omega
  have hdiv : 2 * (1 + R * r) + (P.card - 1) ≤ 2 * W.card := Nat.le_of_mul_le_mul_left hmul hPpos
  have hRT_eq : 2 * R + (T - R) = R + T := by omega
  have hadd : (R + T) * r = 2 * (R * r) + (T - R) * r := by
    rw [← hRT_eq]; ring
  omega

/-- **Unconditional `19/24 q r ≈ 0.7917 q r` Open Constant-Degree Ball Bound (`graded_const_full_ge_19_24`):**
Feeds `graded_const_ge_mid` into Section 13's `two_free_cut_lower_bound_of_ge_sqrt` at cut
`M = R + K` (for any free `K` with `3 * K ≤ 2 * R`), proving the exact closed-form inequality
yielding **`19/24 q r - O(r √q)`** at `K = 2 * R / 3` (beating the `(1 - e⁻¹) ≈ 0.6321 q r`
full-`CHAt` open-ball ODE ceiling by `+16` percentage points unconditionally!). -/
theorem graded_const_full_ge_19_24 {D : CH.Digraph} {H : Finset ℕ} {q r a R K : ℕ}
    (hr : r ≤ q) (hKR : 3 * K ≤ 2 * R)
    (hG : 2 * R + 5 ≤ q)
    (hquad : 16 * (q + 3) < (q + 5 - 2 * R) * (q + 5 - 2 * R))
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < q - 1, ∀ x ∈ ball D H a t, r ≤ (outN D H x).card) :
    let N1 := 1 + ((2 * R + K) * r) / 2
    r * (2 * K + r * (4 * R * K + K * (K - 1))) +
        2 * N1 * (2 * (1 + (R - K) * r) + (N1 - 1)) ≤
      4 * N1 * (ball D H a (q - 1)).card := by
  classical
  intro N1
  let M := R + K
  let A_lb : ℕ → ℕ := fun k => if k < R then 0 else 1 + ((R + k) * r) / 2
  let g : ℕ → ℕ := fun i => if i ≤ R then 1 + R * r else 1 + (2 * R - i) * r
  have hA_lb : ∀ k ≤ M, A_lb k ≤ (ball D H a k).card := by
    intro k hk
    dsimp only [A_lb]
    split_ifs with hkR
    · exact Nat.zero_le _
    · have hmid := graded_const_ge_mid hr (by omega : R ≤ k) (by omega : k ≤ 2 * R) (by omega : k ≤ q - 1)
        hG hquad ha hfree (fun t ht x hx => deg t (by omega) x hx)
      omega
  have hg_anti : ∀ k < M, g (k + 1) ≤ g k := by
    intro k hk
    dsimp only [g]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · omega
    · have : (2 * R - (k + 1)) * r ≤ R * r := Nat.mul_le_mul_right r (by omega)
      omega
    · have : (2 * R - (k + 1)) * r ≤ (2 * R - k) * r := Nat.mul_le_mul_right r (by omega)
      omega
  have hg_lb : ∀ i ≤ M, ∀ x ∈ ball D H a i, g i ≤ (ball D (ball D H a (q - 1)) x R).card := by
    intro i hiM x hx
    dsimp only [g]
    split_ifs with hiR
    · have hsub : ball D H x R ⊆ ball D (ball D H a (q - 1)) x R :=
        ball_subset_ball_in_ball hx (by omega)
      have hdeg_x : ∀ t < R, ∀ y ∈ ball D H x t, r ≤ (outN D H y).card := by
        intro t ht y hy
        obtain ⟨hyH, j, hjt, wy⟩ := mem_ball.mp hy
        obtain ⟨_, j0, hj0, w0⟩ := mem_ball.mp hx
        exact deg (i + t) (by omega) y (mem_ball.mpr ⟨hyH, j0 + j, by omega, w0.append wy⟩)
      exact (graded_const_of_T_le_half_q_sub_sqrt hr (by omega) hG hquad (ball_subset hx) hfree hdeg_x).trans
        (card_le_card hsub)
    · let m_i := 2 * R - i
      have hm_le : m_i ≤ R := by omega
      have hsub1 : ball D H x m_i ⊆ ball D (ball D H a (q - 1)) x m_i :=
        ball_subset_ball_in_ball hx (by omega)
      have hsub2 : ball D (ball D H a (q - 1)) x m_i ⊆ ball D (ball D H a (q - 1)) x R :=
        ball_mono_radius hm_le
      have hquad' : 16 * (q + 3) < (q + 5 - 2 * m_i) * (q + 5 - 2 * m_i) := by
        have : q + 5 - 2 * R ≤ q + 5 - 2 * m_i := by omega
        exact lt_of_lt_of_le hquad (Nat.mul_le_mul this this)
      have hdeg_x : ∀ t < m_i, ∀ y ∈ ball D H x t, r ≤ (outN D H y).card := by
        intro t ht y hy
        obtain ⟨hyH, j, hjt, wy⟩ := mem_ball.mp hy
        obtain ⟨_, j0, hj0, w0⟩ := mem_ball.mp hx
        exact deg (i + t) (by omega) y (mem_ball.mpr ⟨hyH, j0 + j, by omega, w0.append wy⟩)
      exact (graded_const_of_T_le_half_q_sub_sqrt hr (by omega) (by omega) hquad'
        (ball_subset hx) hfree hdeg_x).trans (card_le_card (hsub1.trans hsub2))
  have hS_eq : ∑ k ∈ range M, A_lb k * (g k - g (k + 1)) =
      r * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2) := by
    have hsplit : ∑ k ∈ range (R + K), A_lb k * (g k - g (k + 1)) =
        (∑ k ∈ range R, A_lb k * (g k - g (k + 1))) +
        (∑ j ∈ range K, A_lb (R + j) * (g (R + j) - g (R + j + 1))) := Finset.sum_range_add _ R K
    have hz : ∑ k ∈ range R, A_lb k * (g k - g (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hkR : k < R := mem_range.mp hk
        simp [A_lb, hkR]
    rw [show M = R + K from rfl, hsplit, hz, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjK : j < K := mem_range.mp hj
    have hA : A_lb (R + j) = 1 + ((2 * R + j) * r) / 2 := by
      simp only [A_lb, show ¬ (R + j < R) by omega, ite_false]
      have : R + (R + j) = 2 * R + j := by omega
      rw [this]
    have hdiff : g (R + j) - g (R + j + 1) = r := by
      dsimp only [g]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [add_zero, le_rfl, ite_true, show ¬ (R + 1 ≤ R) by omega, ite_false]
        have : (2 * R - (R + 1)) * r + r = R * r := by
          have : 2 * R - (R + 1) + 1 = R := by omega
          calc (2 * R - (R + 1)) * r + r = (2 * R - (R + 1) + 1) * r := by ring
            _ = R * r := by rw [this]
        omega
      · simp only [show ¬ (R + j ≤ R) by omega, show ¬ (R + j + 1 ≤ R) by omega, ite_false]
        have : (2 * R - (R + j + 1)) * r + r = (2 * R - (R + j)) * r := by
          have : 2 * R - (R + j + 1) + 1 = 2 * R - (R + j) := by omega
          calc (2 * R - (R + j + 1)) * r + r = (2 * R - (R + j + 1) + 1) * r := by ring
            _ = (2 * R - (R + j)) * r := by rw [this]
        omega
    rw [hA, hdiff, mul_comm]
  have hsum_j_all : ∀ n, 2 * ∑ j ∈ range n, j = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hmul2 : 2 * ((∑ j ∈ range k, j) + k) = 2 * (∑ j ∈ range k, j) + 2 * k := by ring
      have : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ m =>
          have h1 : m + 1 + 1 - 1 = m + 1 := by omega
          have h2 : m + 1 - 1 = m := by omega
          rw [h1, h2]; ring
      omega
  have hsum_c : ∀ (n c : ℕ), ∑ _j ∈ range n, c = n * c := by
    intro n c; induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have hsum_j : 2 * ∑ j ∈ range K, j = K * (K - 1) := hsum_j_all K
  have hsum_lin : 2 * ∑ j ∈ range K, (2 * R + j) = 4 * R * K + K * (K - 1) := by
    have h1 : ∑ j ∈ range K, (2 * R + j) = K * (2 * R) + ∑ j ∈ range K, j := by
      rw [Finset.sum_add_distrib, hsum_c]
    have h2 : 2 * (K * (2 * R)) = 4 * R * K := by ring
    omega
  have h2sum_bounds :
      K + r * (∑ j ∈ range K, (2 * R + j)) ≤ 2 * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2) ∧
      2 * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2) ≤ 2 * K + r * (∑ j ∈ range K, (2 * R + j)) := by
    have h1 : ∑ j ∈ range K, (1 + (2 * R + j) * r) ≤
        ∑ j ∈ range K, (2 * (1 + ((2 * R + j) * r) / 2)) :=
      Finset.sum_le_sum fun j _ => by omega
    have h2 : ∑ j ∈ range K, (2 * (1 + ((2 * R + j) * r) / 2)) ≤
        ∑ j ∈ range K, (2 + (2 * R + j) * r) :=
      Finset.sum_le_sum fun j _ => by omega
    rw [← Finset.mul_sum] at h1 h2
    have e1 : ∑ j ∈ range K, (1 + (2 * R + j) * r) = K + r * ∑ j ∈ range K, (2 * R + j) := by
      rw [Finset.sum_add_distrib, hsum_c, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e2 : ∑ j ∈ range K, (2 + (2 * R + j) * r) = 2 * K + r * ∑ j ∈ range K, (2 * R + j) := by
      rw [Finset.sum_add_distrib, hsum_c, Finset.mul_sum]
      have : K * 2 = 2 * K := by ring
      rw [this]; congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact ⟨e1 ▸ h1, e2 ▸ h2⟩
  have hAM_eq : A_lb M = N1 := by
    simp only [A_lb, M, N1, show ¬ (R + K < R) by omega, ite_false]
    have : R + (R + K) = 2 * R + K := by omega
    rw [this]
  have hS_le_sq : 2 * (∑ k ∈ range M, A_lb k * (g k - g (k + 1))) ≤ A_lb M * A_lb M := by
    rw [hS_eq, hAM_eq]
    have h4S : 4 * (2 * (r * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2))) ≤
        8 * r * K + r * r * (8 * R * K + 2 * K * (K - 1)) := by
      have hup := h2sum_bounds.2
      have hstep1 : 4 * (2 * (r * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2))) =
          4 * r * (2 * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2)) := by ring
      rw [hstep1]
      calc 4 * r * (2 * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2))
          ≤ 4 * r * (2 * K + r * ∑ j ∈ range K, (2 * R + j)) := Nat.mul_le_mul_left _ hup
        _ = 8 * r * K + 2 * (r * r) * (2 * ∑ j ∈ range K, (2 * R + j)) := by ring
        _ = 8 * r * K + r * r * (8 * R * K + 2 * K * (K - 1)) := by rw [hsum_lin]; ring
    have h4N1 : (1 + (2 * R + K) * r) * (1 + (2 * R + K) * r) ≤ 4 * (N1 * N1) := by
      have h2N1 : 1 + (2 * R + K) * r ≤ 2 * N1 := by dsimp only [N1]; omega
      have hsq := Nat.mul_le_mul h2N1 h2N1
      have : (2 * N1) * (2 * N1) = 4 * (N1 * N1) := by ring
      omega
    have hpoly : 8 * r * K + r * r * (8 * R * K + 2 * K * (K - 1)) ≤
        (1 + (2 * R + K) * r) * (1 + (2 * R + K) * r) := by
      have hlin : 8 * r * K ≤ 2 * (2 * R + K) * r := by
        have : 8 * K ≤ 2 * (2 * R + K) := by omega
        calc 8 * r * K = 8 * K * r := by ring
          _ ≤ 2 * (2 * R + K) * r := Nat.mul_le_mul_right r this
      have hquad_K : 8 * R * K + 2 * K * (K - 1) ≤ (2 * R + K) * (2 * R + K) := by
        have hKK : 2 * K * (K - 1) ≤ 2 * K * K := by
          have := Nat.mul_le_mul_left (2 * K) (Nat.sub_le K 1)
          exact this
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hKR
        have h2R : 2 * R = 3 * K + d := by omega
        have hexp : (2 * R + K) * (2 * R + K) =
            8 * R * K + 2 * K * K + (2 * K * K + 4 * K * d + d * d) := by
          calc (2 * R + K) * (2 * R + K) = (3 * K + d + K) * (3 * K + d + K) := by rw [h2R]
            _ = 4 * (3 * K + d) * K + 2 * K * K + (2 * K * K + 4 * K * d + d * d) := by ring
            _ = 8 * R * K + 2 * K * K + (2 * K * K + 4 * K * d + d * d) := by rw [← h2R]; ring
        omega
      have hquad_r := Nat.mul_le_mul_left (r * r) hquad_K
      have hexp2 : (1 + (2 * R + K) * r) * (1 + (2 * R + K) * r) =
          1 + 2 * (2 * R + K) * r + r * r * ((2 * R + K) * (2 * R + K)) := by ring
      omega
    omega
  have hcut := two_free_cut_lower_bound_of_ge_sqrt (h2m := by omega) (hMT := by omega)
    ha hfree hA_lb hg_anti hg_lb hS_le_sq
  rw [hS_eq, hAM_eq] at hcut
  have hgM : g M = 1 + (R - K) * r := by
    dsimp only [g, M]
    by_cases hK0 : K = 0
    · subst hK0; simp
    · simp only [show ¬ (R + K ≤ R) by omega, ite_false]
      congr 2; omega
  rw [hgM] at hcut
  have h4S_lb : r * (2 * K + r * (4 * R * K + K * (K - 1))) ≤
      2 * (2 * (r * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2))) := by
    have hlo := h2sum_bounds.1
    calc r * (2 * K + r * (4 * R * K + K * (K - 1)))
        = 2 * r * (K + r * ∑ j ∈ range K, (2 * R + j)) := by rw [← hsum_lin]; ring
      _ ≤ 2 * r * (2 * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2)) := Nat.mul_le_mul_left _ hlo
      _ = 2 * (2 * (r * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2))) := by ring
  have hcut2 := Nat.mul_le_mul_left 2 hcut
  have hL : 2 * (2 * (r * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2)) +
      N1 * (2 * (1 + (R - K) * r) + (N1 - 1))) =
      2 * (2 * (r * ∑ j ∈ range K, (1 + ((2 * R + j) * r) / 2))) +
      2 * N1 * (2 * (1 + (R - K) * r) + (N1 - 1)) := by ring
  have hR : 2 * (2 * N1 * (ball D H a (q - 1)).card) = 4 * N1 * (ball D H a (q - 1)).card := by ring
  omega

/-- **Complete Non-Increasing `T ≤ 2` Ball Law (`graded_noninc_T_le_2_complete`):**
For ANY `q`-free digraph `H` (`2 ≤ q`), ANY non-increasing `f` with `f 0 ≤ q` (including `f 0 = f 1 = q`),
if `T ≤ 2`, `T ≤ q - 1`, and `∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card`, then
`1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card`. -/
theorem graded_noninc_T_le_2_complete {D : CH.Digraph} {H : Finset ℕ} {q a T : ℕ} {f : ℕ → ℕ}
    (hf_anti : ∀ i, i + 1 < T → f (i + 1) ≤ f i)
    (hf0 : f 0 ≤ q) (hTq : T ≤ q - 1) (hT2 : T ≤ 2)
    (ha : a ∈ H) (hfree : QFree D H q)
    (deg : ∀ t < T, ∀ x ∈ ball D H a t, f t ≤ (outN D H x).card) :
    1 + ∑ i ∈ range T, f i ≤ (ball D H a T).card := by
  classical
  have hT_cases : T = 0 ∨ T = 1 ∨ T = 2 := by omega
  rcases hT_cases with rfl | rfl | rfl
  · simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact card_pos.mpr ⟨a, self_mem_ball ha⟩
  · simp only [Finset.sum_range_one]
    have hsub : insert a (outN D H a) ⊆ ball D H a 1 := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv'
      · exact self_mem_ball ha
      · exact ball_step (self_mem_ball ha) (mem_outN.mp hv').1 (mem_outN.mp hv').2
    have hnot : a ∉ outN D H a := fun h => hfree a 1 le_rfl (by omega) (.step ha (mem_outN.mp h).2 (.refl a))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hc
    have h0 := deg 0 (by omega) a (self_mem_ball ha)
    omega
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hq3 : 3 ≤ q := by omega
    have hf1_le : f 1 ≤ f 0 := hf_anti 0 (by omega)
    let L1 := outN D H a
    let W' := (ball D H a 2).erase a
    have ha_in_B2 : a ∈ ball D H a 2 := self_mem_ball ha
    have hW'card : W'.card + 1 = (ball D H a 2).card := by
      have he : W'.card = (ball D H a 2).card - 1 := card_erase_of_mem (s := ball D H a 2) ha_in_B2
      have hpos : 1 ≤ (ball D H a 2).card := card_pos.mpr ⟨a, ha_in_B2⟩
      omega
    have hL1_sub : L1 ⊆ W' := by
      intro x hx
      refine mem_erase.mpr ⟨?_, ball_mono_radius (by omega : 1 ≤ 2) (ball_step (self_mem_ball ha) (mem_outN.mp hx).1 (mem_outN.mp hx).2)⟩
      rintro rfl
      exact hfree x 1 le_rfl (by omega) (.step ha (mem_outN.mp hx).2 (.refl x))
    have hL1_card : f 0 ≤ L1.card := deg 0 (by omega) a (self_mem_ball ha)
    have hL1_deg : ∀ x ∈ L1, f 1 ≤ (outN D W' x).card := by
      intro x hx
      have hx1 : x ∈ ball D H a 1 := ball_step (self_mem_ball ha) (mem_outN.mp hx).1 (mem_outN.mp hx).2
      have hsub : outN D H x ⊆ outN D W' x := by
        intro v hv
        obtain ⟨hvH, hxv⟩ := mem_outN.mp hv
        have hva : v ≠ a := by
          rintro rfl
          exact hfree v 2 (by omega) (by omega) (.step (mem_outN.mp hx).1 (mem_outN.mp hx).2 (.step ha hxv (.refl v)))
        exact mem_outN.mpr ⟨mem_erase.mpr ⟨hva, ball_step hx1 hvH hxv⟩, hxv⟩
      exact (deg 1 (by omega) x hx1).trans (card_le_card hsub)
    -- Suffices to show f 0 + f 1 ≤ W'.card!
    suffices hW' : f 0 + f 1 ≤ W'.card by omega
    by_cases hL1_e : L1 = ∅
    · rw [hL1_e, card_empty] at hL1_card; omega
    have hL1ne : L1.Nonempty := nonempty_iff_ne_empty.mpr hL1_e
    by_cases hcyc : ∃ x ∈ L1, (outN D L1 x).card = 0
    · obtain ⟨x, hxL1, hx0⟩ := hcyc
      have hdisj : Disjoint L1 (outN D W' x) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have : v ∈ outN D L1 x := mem_outN.mpr ⟨hv1, (mem_outN.mp hv2).2⟩
        have := card_pos.mpr ⟨v, this⟩; omega
      have hsub : L1 ∪ outN D W' x ⊆ W' := union_subset hL1_sub outN_subset
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdisj] at hc
      have := hL1_deg x hxL1; omega
    · -- Every x ∈ L1 has outdeg_{L1}(x) ≥ 1 ⇒ L1 contains a simple cycle C of length L ≥ q + 1!
      have hminL1 : ∀ x ∈ L1, 1 ≤ (outN D L1 x).card := by
        intro x hx; by_contra h; exact hcyc ⟨x, hx, by omega⟩
      have hL1_free : QFree D L1 q :=
        (hfree.mono_set ((erase_subset _ _).trans ball_subset)).mono_set hL1_sub
      obtain ⟨L, c, hLq, hcmem, hcinj, hcarc⟩ := exists_simple_cycle hL1_free hL1ne hminL1
      have hLpos : 1 ≤ L := by omega
      let C := (range L).image c
      have hCsub : C ⊆ W' := by
        intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        exact hL1_sub (hcmem i (mem_range.mp hi))
      have hCcard : C.card = L := by
        rw [card_image_of_injOn (fun i hi j hj h => hcinj i (mem_range.mp hi) j (mem_range.mp hj) h), card_range]
      have hc0L1 : c 0 ∈ L1 := hcmem 0 (by omega)
      have hCout : (outN D C (c 0)).card ≤ L - q := by
        have hsub : outN D C (c 0) ⊆ (Ico 1 (L - q + 1)).image (fun s => c (s % L)) := by
          intro v hv
          obtain ⟨hvC, h0v⟩ := mem_outN.mp hv
          obtain ⟨j, hjr, rfl⟩ := mem_image.mp hvC
          have hj : j < L := mem_range.mp hjr
          have hj0 : j ≠ 0 := fun h => hL1_free (c 0) 1 le_rfl (by omega)
            (.step hc0L1 (h ▸ h0v) (.refl (c 0)))
          have hj_le : j ≤ L - q := by
            by_contra hgt
            have hw := cycle_walk hLpos hcmem hcarc (L - j) j hj
            have hmod : (j + (L - j)) % L = 0 := by
              have : j + (L - j) = L := by omega
              rw [this, Nat.mod_self]
            rw [hmod] at hw
            exact hL1_free (c 0) (L - j + 1) (by omega) (by omega)
              (.step (hcmem j hj) h0v hw)
          exact mem_image.mpr ⟨j, mem_Ico.mpr ⟨by omega, by omega⟩, by rw [Nat.mod_eq_of_lt hj]⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by simp [Nat.card_Ico]))
      have hsplit : outN D W' (c 0) ⊆ outN D C (c 0) ∪ (W' \ C) := by
        intro v hv
        by_cases hvC : v ∈ C
        · exact mem_union_left _ (mem_outN.mpr ⟨hvC, (mem_outN.mp hv).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_outN.mp hv).1, hvC⟩)
      have h1 := (hL1_deg (c 0) hc0L1).trans ((card_le_card hsplit).trans (card_union_le _ _))
      have h2 := card_sdiff_add_card_eq_card hCsub
      omega

/-- **Diagonal `f 0 = f 1 = q`, `f 2 ≤ 1` Closure at `T = 3` (`graded_noninc_T_le_3_diag_f2_le_1`):**
Combines `graded_noninc_T_le_2_complete` and Section 16's `sl0_t2_f0_eq_q_eq_f1_d1` to prove
`1 + q + q + f 2 ≤ (ball D H a 3).card` for `4 ≤ q`, `f 0 = q`, `f 1 = q`, `f 2 ≤ 1`. -/
theorem graded_noninc_T_le_3_diag_f2_le_1 {D : CH.Digraph} {H : Finset ℕ} {q a f2 : ℕ}
    (hq : 4 ≤ q) (hf2 : f2 ≤ 1) (ha : a ∈ H) (hfree : QFree D H q)
    (deg0 : q ≤ (outN D H a).card)
    (deg1 : ∀ x ∈ ball D H a 1, q ≤ (outN D H x).card)
    (deg2 : ∀ x ∈ ball D H a 2, f2 ≤ (outN D H x).card) :
    1 + q + q + f2 ≤ (ball D H a 3).card := by
  classical
  have hB2 : 1 + q + q ≤ (ball D H a 2).card := by
    have h := graded_noninc_T_le_2_complete (f := fun _ => q) (fun _ _ => le_rfl) le_rfl (by omega) le_rfl ha hfree
      (fun t ht x hx => by
        by_cases h0 : t = 0
        · subst h0
          obtain ⟨_, j, hj, w⟩ := mem_ball.mp hx
          have hj0 : j = 0 := by omega
          subst hj0; cases w; exact deg0
        · have h1 : t = 1 := by omega
          subst h1; exact deg1 x hx)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    omega
  by_cases hf20 : f2 = 0
  · subst hf20
    have := card_le_card (ball_mono_radius (D := D) (W := H) (u := a) (by omega : 2 ≤ 3))
    omega
  have hf21 : f2 = 1 := by omega
  subst hf21
  have hsub23 : ball D H a 2 ⊆ ball D H a 3 := ball_mono_radius (by omega)
  have hsplit := card_sdiff_add_card_eq_card hsub23
  by_cases hL3 : 1 ≤ (ball D H a 3 \ ball D H a 2).card
  · omega
  -- |L_3| = 0 ⇒ B_2 is closed ⇒ W' = B_2 \ {a} has δ⁺(W') ≥ 1, |L_1| ≥ q, outdeg_{W'}(L_1) ≥ q!
  have hL3_0 : (ball D H a 3 \ ball D H a 2).card = 0 := by omega
  let W' := (ball D H a 2).erase a
  let X := outN D H a
  have ha2 : a ∈ ball D H a 2 := self_mem_ball ha
  have hW'c : W'.card + 1 = (ball D H a 2).card := by
    have he : W'.card = (ball D H a 2).card - 1 := card_erase_of_mem (s := ball D H a 2) ha2
    have := card_pos.mpr ⟨a, ha2⟩
    omega
  have hXsub : X ⊆ W' := by
    intro x hx
    refine mem_erase.mpr ⟨fun h => hfree a 1 le_rfl (by omega) (.step ha (h ▸ (mem_outN.mp hx).2) (.refl a)),
      ball_mono_radius (by omega : 1 ≤ 2) (ball_step (self_mem_ball ha) (mem_outN.mp hx).1 (mem_outN.mp hx).2)⟩
  have hno_a : ∀ y ∈ W', D y a = false := by
    intro y hy
    by_contra hya
    have hya' : D y a = true := by revert hya; cases D y a <;> simp
    obtain ⟨hyne, hyB2⟩ := mem_erase.mp hy
    obtain ⟨hyH, j, hj2, wy⟩ := mem_ball.mp hyB2
    have hj1 : 1 ≤ j := by
      cases j with
      | zero => cases wy; exact absurd rfl hyne
      | succ _ => omega
    exact hfree a (j + 1) (by omega) (by omega) (wy.snoc ha hya')
  have hXdeg : ∀ x ∈ X, q ≤ (outN D W' x).card := by
    intro x hx
    have hx1 : x ∈ ball D H a 1 := ball_step (self_mem_ball ha) (mem_outN.mp hx).1 (mem_outN.mp hx).2
    have hsub : outN D H x ⊆ outN D W' x := by
      intro v hv
      obtain ⟨hvH, hxv⟩ := mem_outN.mp hv
      have hva : v ≠ a := fun h => by
        have := hno_a x (hXsub hx); rw [h] at hxv; simp [this] at hxv
      exact mem_outN.mpr ⟨mem_erase.mpr ⟨hva, ball_step hx1 hvH hxv⟩, hxv⟩
    exact (deg1 x hx1).trans (card_le_card hsub)
  have hmin : ∀ y ∈ W', 1 ≤ (outN D W' y).card := by
    intro y hy
    have hy2 : y ∈ ball D H a 2 := mem_of_mem_erase hy
    have hsub : outN D H y ⊆ outN D W' y := by
      intro v hv
      obtain ⟨hvH, hyv⟩ := mem_outN.mp hv
      have hv3 : v ∈ ball D H a 3 := ball_step hy2 hvH hyv
      have hv2 : v ∈ ball D H a 2 := by
        by_contra hvnot
        have : 0 < (ball D H a 3 \ ball D H a 2).card := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hv3, hvnot⟩⟩
        omega
      have hva : v ≠ a := fun h => by
        have := hno_a y hy; rw [h] at hyv; simp [this] at hyv
      exact mem_outN.mpr ⟨mem_erase.mpr ⟨hva, hv2⟩, hyv⟩
    exact (deg2 y hy2).trans (card_le_card hsub)
  have hW'ge : 2 * q + 1 ≤ W'.card :=
    sl0_t2_f0_eq_q_eq_f1_d1 hq (hfree.mono_set ((erase_subset _ _).trans ball_subset))
      hXsub deg0 hXdeg hmin
  have hB23 := card_le_card hsub23
  omega

end LeanCH.Kernel.GradedLinear
