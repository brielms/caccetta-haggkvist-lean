import checkpoints.pair_count_20261130.ext_pair_boundary
import checkpoints.pair_count_20261130.ext_pair_constant
import checkpoints.pair_count_20261130.ext_pair_order

/-!
# Core-Surplus Boosted Pair-Count Region (`kn_PairBoost.lean`)

Upgrades the pair-count column cap (`ExtCompletedInball.completed_inball_cut` + `ExtPairCap.pair_column_cap`)
by exploiting a structural fact already present in the retained puncture `W = U ∪ S`:
every vertex in `bfs D V u 1 ∪ ... ∪ bfs D V u (k - 1)` retains full out-degree `r` inside `W`
(and inside its `d`-deficiency completion `(F, U_comp)` — including any dummy clone whose projection
lies in `puncture D V u (k - 1)`).

Consequently, for any `z ∈ bfs D V u (k - t)` (`0 ≤ t < k`), the `a`-step out-ball inside the
`d`-completion `U_comp` preserves an extra core surplus `t_eff * (r - d)` on top of `d * a`:
  `(inBall D W z k).card + t_eff * (r - d) + d * (q - k) ≤ W.card + ∑ x ∈ W, (d - (outN D W x).card)`
for every `t_eff ≤ min t (q - k - 1)` with `t_eff * (r - d) + (q - k - 2) * d + d * d ≤ q * d`.

In `cap_count`, this replaces the uniform ramp slope `-r` by the two-piece slope `-d` on the top
`tcap + 1` layers (and `-r` below), cutting the finite strip frontier above the diagonal from:
- `r ≥ 232` (`from_degree_232`)          → **`r ≥ 80`** (`ch_from_80`; pure 2-piece poly gives `r ≥ 90`, `ch_from_90`)
- `q ≥ r + 32` (`above_diagonal_32`)     → **`q ≥ r + 10`** (`ch_above_diagonal_10`; poly gives `q ≥ r + 13`)
- `231 * r^2 < q^3` (`ch_cubic_231`)     → **`80 * r^2 < q^3`** (`ch_cubic_80`; poly gives `89 * r^2 < q^3`)
eliminating `4,450 / 4,988` previously open `(q, r)` cells (`89.2%` / `492,696` `(n, r)` orders for `r ≥ 10`)!
-/

set_option linter.style.longLine false

namespace LeanCH.Kernel.PairBoost

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3
open LeanCH.BR.ExtMarkedPuncture LeanCH.BR.ExtTightDipAndWindow
open LeanCH.BR.ExtRowInduction LeanCH.BR.ExtDeepFloor LeanCH.BR.ExtResidualFloor
open LeanCH.BR.ExtPairPaths LeanCH.BR.ExtPairSharp LeanCH.BR.ExtPairMoments
open LeanCH.BR.ExtPairBoundary

/-! ### 1. Deficiency completion exposing the projection `p : ℕ → ℕ` -/

/-- Exact same `d`-deficiency completion as `BRsGen.exists_deficiency_completion_embedding`,
additionally exposing the projection `p : ℕ → ℕ` (`p (e v) = v`, `p x ∈ V`, `F x y = D (p x) (p y)`). -/
theorem exists_deficiency_completion_proj {D : CH.Digraph} {V : Finset ℕ} {q d : ℕ}
    (hf : QFree D V q) (hmin : ∀ v ∈ V, 1 ≤ (outN D V v).card) :
    ∃ (F : CH.Digraph) (U : Finset ℕ) (e p : ℕ → ℕ),
      QFree F U q ∧
      (∀ v ∈ U, d ≤ (outN F U v).card) ∧
      U.card = V.card + ∑ v ∈ V, (d - (outN D V v).card) ∧
      Function.Injective e ∧
      (∀ v ∈ V, e v ∈ U) ∧
      (∀ v, p (e v) = v) ∧
      (∀ x ∈ U, p x ∈ V) ∧
      (∀ x y, F x y = D (p x) (p y)) := by
  classical
  have hchoose : ∀ v, ∃ w, v ∈ V → w ∈ V ∧ D v w = true := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (hmin v hv)
      exact ⟨w, fun _ => mem_outN.mp hw⟩
    · exact ⟨v, fun h => (hv h).elim⟩
  choose f hfspec using hchoose
  let gap := fun v => d - (outN D V v).card
  let S : Finset (Σ _ : ℕ, ℕ) := V.sigma (fun v => Finset.range (gap v + 1))
  let enc : (Σ _ : ℕ, ℕ) → ℕ := fun pr => Nat.pair pr.1 pr.2
  let U := S.image enc
  let p : ℕ → ℕ := fun x =>
    if (Nat.unpair x).2 = 0 then (Nat.unpair x).1 else f (Nat.unpair x).1
  let F : CH.Digraph := fun x y => D (p x) (p y)
  have henc : Function.Injective enc := by
    rintro ⟨v, i⟩ ⟨w, j⟩ heq
    have hh := Nat.pair_eq_pair.mp heq
    rcases hh with ⟨rfl, rfl⟩
    rfl
  have hmem (v i : ℕ) (hv : v ∈ V) (hi : i ≤ gap v) : Nat.pair v i ∈ U := by
    apply Finset.mem_image.mpr
    exact ⟨⟨v, i⟩, Finset.mem_sigma.mpr
      ⟨hv, Finset.mem_range.mpr (by change i < gap v + 1; omega)⟩, rfl⟩
  have hp0 (v : ℕ) : p (Nat.pair v 0) = v := by simp [p]
  have hpi (v i : ℕ) (hi : i ≠ 0) : p (Nat.pair v i) = f v := by simp [p, hi]
  have hpV : ∀ x ∈ U, p x ∈ V := by
    intro x hx
    obtain ⟨⟨v, i⟩, hvi, rfl⟩ := Finset.mem_image.mp hx
    have hv := (Finset.mem_sigma.mp hvi).1
    change p (Nat.pair v i) ∈ V
    by_cases hi : i = 0
    · subst i; rw [hp0]; exact hv
    · rw [hpi v i hi]; exact (hfspec v hv).1
  have hwalk : ∀ {a b m}, Walk F U a b m → Walk D V (p a) (p b) m := by
    intro a b m w
    induction w with
    | refl a => exact .refl (p a)
    | step hb hab _ ih => exact .step (hpV _ hb) hab ih
  refine ⟨F, U, (fun v => Nat.pair v 0), p,
    (fun a m hm hmq w => hf (p a) m hm hmq (hwalk w)), ?_, ?_, ?_, ?_, hp0, hpV, fun _ _ => rfl⟩
  · intro x hx
    have hv := hpV x hx
    let A := (outN D V (p x)).image (fun w => Nat.pair w 0)
    let B := (Finset.range (gap (p x))).image (fun i => Nat.pair (p x) (i + 1))
    have hAc : A.card = (outN D V (p x)).card :=
      Finset.card_image_of_injective _ (fun a b h => (Nat.pair_eq_pair.mp h).1)
    have hBc : B.card = gap (p x) := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro i j h; have := (Nat.pair_eq_pair.mp h).2; omega
    have hAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro y hyA hyB
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hyA
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hyB
      have := (Nat.pair_eq_pair.mp (hw.trans hi.symm)).2
      omega
    have hsub : A ∪ B ⊆ outN F U x := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyA | hyB
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyA
        refine mem_outN.mpr ⟨hmem w 0 (outN_subset hw) (by omega), ?_⟩
        change D (p x) (p (Nat.pair w 0)) = true
        rw [hp0]; exact (mem_outN.mp hw).2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyB
        have hi' := Finset.mem_range.mp hi
        refine mem_outN.mpr ⟨hmem (p x) (i + 1) hv (by omega), ?_⟩
        change D (p x) (p (Nat.pair (p x) (i + 1))) = true
        rw [hpi _ _ (by omega)]; exact (hfspec (p x) hv).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hAB, hAc, hBc] at hc
    dsimp only [gap] at hc; omega
  · change (S.image enc).card = _
    rw [Finset.card_image_of_injective _ henc]
    change (V.sigma (fun v => Finset.range (gap v + 1))).card = _
    rw [Finset.card_sigma]
    simp only [Finset.card_range, Finset.sum_add_distrib, gap]
    rw [Finset.sum_const_nat (fun _ _ => rfl)]
    omega
  · intro v w heq; exact (Nat.pair_eq_pair.mp heq).1
  · intro v hv; exact hmem v 0 hv (by omega)

/-! ### 2. Shifted core-surplus puncture growth inside a `d`-completed digraph -/

private theorem puncture_mono_radius {D : CH.Digraph} {V : Finset ℕ} {u i j : ℕ} (ij : i ≤ j) :
    puncture D V u i ⊆ puncture D V u j := by
  intro x hx
  obtain ⟨m, hm, mx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans ij⟩, mx⟩

private theorem puncture_sub_V {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} (hu : u ∈ V) :
    puncture D V u k ⊆ V := by
  intro x hx
  obtain ⟨m, _, mx⟩ := mem_biUnion.mp hx
  exact bfs_sub hu m mx

/-- Generalized `failure_retained_budget` allowing the inner prefix `puncture D V u k` to have
higher degree `r` while the top layer `bfs D V u (k + 1)` only has degree `d`. -/
private theorem mixed_failure_cost {D : CH.Digraph} {V : Finset ℕ} {u q r k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V)
    (degU : ∀ v ∈ puncture D V u k, r ≤ (outN D V v).card)
    (degN : ∀ v ∈ bfs D V u (k + 1), d ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (d1 : 1 ≤ d) (short : (bfs D V u (k + 2)).card + e < d)
    (ch : CHdegAt q d) :
    q * d < (puncture D V u k).card + h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) := by
  classical
  let U := puncture D V u k
  let N := bfs D V u (k + 1)
  let T := bfs D V u (k + 2)
  change N.card ≤ 2 * q at nq
  change h ≤ N.card at hsize
  change N.card + d ≤ r + h at width
  change 1 ≤ e ∨ N.card ≤ q at safe
  change T.card + e < d at short
  change q * d < U.card + h + h * (d - (e + 1)) + (N.card - q)
  have uv : U ⊆ V := puncture_sub_V hu
  have nv : N ⊆ V := bfs_sub hu _
  have un : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨i, hi, ix⟩ := mem_biUnion.mp xu
    exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) ix xn
  obtain ⟨S, sn, sc, one, total⟩ :=
    LeanCH.BR.ExtWideSegment.cheap_segment (by omega) (free.mono_set nv) nq h hsize
  have ds := un.mono_right sn
  have wv : U ∪ S ⊆ V := union_subset uv (sn.trans nv)
  have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨xa, xmiss⟩ := mem_sdiff.mp hx
      have loc := puncture_step (k := k) free hu (by omega) vu xa
      rw [puncture_succ] at loc
      refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
      rcases mem_union.mp loc with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (mem_sdiff.mpr ⟨a, xs⟩)).elim
    have hcap := card_le_card hsub
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card sn
    have := degU v vu
    omega
  have keep : ∀ z ∈ S, e + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro z zs
    have loc : ∀ x ∈ outN D V z, x ∈ U ∪ N ∪ T := by
      intro x hx
      have z5 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ (sn zs)
      have hl := puncture_step (k := k + 1) free hu (by omega) z5 hx
      rw [puncture_succ (k := k + 1), puncture_succ (k := k)] at hl
      exact hl
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (loc x hx) with a | xt
      · apply mem_union_left
        rcases mem_union.mp a with xu | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have lc := (card_le_card splitHeads).trans (card_union_le _ _)
    have uc := card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)
    have := degN z (sn zs)
    omega
  have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with a | a
    · have := core v a; omega
    · have := keep v a
      rcases safe with e1 | narrow
      · have := one v a; omega
      · have row := Finset.single_le_sum (f := fun z => (outN D (N \ S) z).card)
          (fun _ _ => Nat.zero_le _) a
        omega
  have ne : (U ∪ S).Nonempty := (card_pos.mp (by omega : 0 < S.card)).mono subset_union_right
  have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
    sum_eq_zero (fun z hz => Nat.sub_eq_zero_of_le (core z hz))
  have costs : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ h * (d - (e + 1)) + (N.card - q) := by
    calc _ ≤ ∑ z ∈ S, (d - (e + 1) + (outN D (N \ S) z).card) :=
          sum_le_sum (fun z hz => by have := keep z hz; omega)
      _ = h * (d - (e + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
          rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), sc]
      _ ≤ _ := Nat.add_le_add_left total _
  have lb := LeanCH.BR.BRsGen.deficiency_bound_of_size (d := d) (n := q * d + 1)
    (fun F A hf hm hn => ch F A hn hm hf) (free.mono_set wv) pos ne
  rw [card_union_of_disjoint ds, sum_union ds, zero, zero_add, sc] at lb
  omega

/-- **Core-Surplus Puncture Growth (`boosted_puncture_floor`):**
In a `q`-free digraph `(F, U)` with `∀ x ∈ U, d ≤ (outN F U x).card` (`2 ≤ d ≤ r ≤ q`, `2*d - 5 ≤ q`),
if `z0 ∈ U` satisfies:
- every vertex in `puncture F U z0 (t_eff - 1)` (and `z0` when `1 ≤ t_eff`) has `outdeg ≥ r`,
- `∀ s ≤ t_eff, r * s ≤ (puncture F U z0 s).card`,
- `t_eff + 1 ≤ a`, `a ≤ q`, and `t_eff * (r - d) + (a - 2) * d + d * d ≤ q * d`,
then `t_eff * (r - d) + a * d ≤ (puncture F U z0 a).card`. -/
theorem boosted_puncture_floor {F : CH.Digraph} {U : Finset ℕ} {z0 q r d a t_eff : ℕ}
    (free : QFree F U q) (hz0 : z0 ∈ U)
    (degD : ∀ x ∈ U, d ≤ (outN F U x).card)
    (degR : ∀ x ∈ puncture F U z0 (t_eff - 1), r ≤ (outN F U x).card)
    (pref : ∀ s ≤ t_eff, r * s ≤ (puncture F U z0 s).card)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q)
    (ta : t_eff + 1 ≤ a) (aq : a ≤ q)
    (reach : t_eff * (r - d) + (a - 2) * d + d * d ≤ q * d) :
    t_eff * (r - d) + a * d ≤ (puncture F U z0 a).card := by
  classical
  have ch_d : CHdegAt q d := LeanCH.BR.ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win
  by_cases ht0 : t_eff = 0
  · subst ht0
    simp only [zero_mul, zero_add] at reach ⊢
    have hdep : a ≤ LeanCH.BR.ExtFloorDepth.depth q d d := by
      unfold LeanCH.BR.ExtFloorDepth.depth
      apply le_min aq
      have hdpos : 0 < d := by omega
      have hprod : (a - 2) * d ≤ d * (q - d) := by
        have h1 : d * (q - d) + d * d = q * d := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
        omega
      have hdiv := (Nat.le_div_iff_mul_le hdpos).mpr hprod
      omega
    have hsq : 2 * d - 1 ≤ d * d := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right d d2)
    have hf := LeanCH.BR.ExtFloorDepth.floor_to_depth free hz0 degD d2 le_rfl (dr.trans rq) win hsq hdep
    rw [← puncture_card] at hf
    rw [Nat.mul_comm]; exact hf
  -- Now 1 ≤ t_eff (hence 2 ≤ a)! Prove for all j with t_eff ≤ j ≤ a by strong induction on j.
  have ht1 : 1 ≤ t_eff := by omega
  let P0 := t_eff * (r - d)
  change P0 + (a - 2) * d + d * d ≤ q * d at reach
  have hqd_ge : P0 + a * d ≤ q * d := by
    have h2d : 2 * d ≤ d * d := Nat.mul_le_mul_right d d2
    have ha2 : a * d = (a - 2) * d + 2 * d := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ a)]
    omega
  have hbase_eq : P0 + t_eff * d = r * t_eff := by
    dsimp only [P0]
    rw [← Nat.mul_add, Nat.sub_add_cancel dr, Nat.mul_comm]
  suffices hall : ∀ j, j ≤ a → t_eff ≤ j → P0 + j * d ≤ (puncture F U z0 j).card by
    exact hall a le_rfl (by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hja htj
    by_cases hjeq : j = t_eff
    · rw [hjeq, hbase_eq]; exact pref t_eff le_rfl
    by_cases hj1 : j = t_eff + 1
    · -- First step j = t_eff + 1
      subst hj1
      by_cases hteq1 : t_eff = 1
      · -- t_eff = 1, j = 2
        subst hteq1
        have hnext : (puncture F U z0 2).card = (puncture F U z0 1).card + (bfs F U z0 2).card :=
          LeanCH.BR.ExtFloorDepth.next_card (D := F) (V := U) (u := z0) (k := 1)
        have hp1 : (puncture F U z0 1).card = (bfs F U z0 1).card := by
          rw [puncture_card]; simp
        have hrN : r ≤ (bfs F U z0 1).card := by
          have := pref 1 le_rfl; omega
        by_contra hlt
        change ¬ (P0 + 2 * d ≤ (puncture F U z0 2).card) at hlt
        let e0 := (bfs F U z0 1).card - r
        have he0_eq : (bfs F U z0 1).card = r + e0 := by omega
        have hshort : (bfs F U z0 2).card + e0 < d := by
          have : P0 + 2 * d = r + d := by dsimp only [P0]; omega
          omega
        -- Every x ∈ bfs 1 has all out-neighbors inside bfs 1 ∪ bfs 2
        have hminN1 : ∀ x ∈ bfs F U z0 1, e0 + 1 ≤ (outN F (bfs F U z0 1) x).card := by
          intro x hx
          have hxP1 : x ∈ puncture F U z0 1 := mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hx⟩
          have hsub : outN F U x ⊆ outN F (bfs F U z0 1) x ∪ bfs F U z0 2 := by
            intro y hy
            have hyP2 := puncture_step free hz0 (by omega : 1 + 1 ≤ q) hxP1 hy
            rw [puncture_succ] at hyP2
            rcases mem_union.mp hyP2 with hy1 | hy2
            · have hyB1 : y ∈ bfs F U z0 1 := by
                obtain ⟨m, hm, my⟩ := mem_biUnion.mp hy1
                have : m = 1 := by have := mem_Icc.mp hm; omega
                rwa [this] at my
              exact mem_union_left _ (mem_outN.mpr ⟨hyB1, (mem_outN.mp hy).2⟩)
            · exact mem_union_right _ hy2
          have hc := (card_le_card hsub).trans (card_union_le _ _)
          have hdx := degD x (bfs_sub hz0 1 hx)
          omega
        have hN1_ne : (bfs F U z0 1).Nonempty := card_pos.mp (by omega)
        by_cases he0z : e0 = 0
        · obtain ⟨x, hx, hsink⟩ := exists_sink (free.mono_set (bfs_sub hz0 1)) hN1_ne (by omega)
          obtain ⟨y, hy⟩ := card_pos.mp (by have := hminN1 x hx; omega : 0 < (outN F (bfs F U z0 1) x).card)
          exact hsink y (mem_outN.mp hy).1 (mem_outN.mp hy).2
        · have ch_e : CHdegAt q (e0 + 1) :=
            LeanCH.BR.ExtCapstoneDegree.capstone_degree (by omega) (by omega) (by omega)
          have hbig := ch_e F (bfs F U z0 1) hN1_ne hminN1 (free.mono_set (bfs_sub hz0 1))
          have hq2 : 2 * q ≤ q * (e0 + 1) := by
            have h2e : 2 ≤ e0 + 1 := by omega
            have := Nat.mul_le_mul_left q h2e
            rw [Nat.mul_comm q 2] at this
            exact this
          omega
      · -- 2 ≤ t_eff, j = t_eff + 1
        let k0 := t_eff - 1
        have hk01 : 1 ≤ k0 := by omega
        have hk0_eq : k0 + 1 = t_eff := by omega
        have hPprev : k0 * r ≤ (puncture F U z0 k0).card := by
          have := pref k0 (by omega); rwa [Nat.mul_comm] at this
        have hPcurr : t_eff * r ≤ (puncture F U z0 t_eff).card := by
          have := pref t_eff le_rfl; rwa [Nat.mul_comm] at this
        have hnext1 : (puncture F U z0 t_eff).card = (puncture F U z0 k0).card + (bfs F U z0 t_eff).card := by
          rw [← hk0_eq]; exact LeanCH.BR.ExtFloorDepth.next_card
        have hnext2 : (puncture F U z0 (t_eff + 1)).card = (puncture F U z0 t_eff).card + (bfs F U z0 (t_eff + 1)).card :=
          LeanCH.BR.ExtFloorDepth.next_card
        by_cases hU0big : q * d < (puncture F U z0 k0).card
        · have hmono := card_le_card (puncture_mono_radius (D := F) (V := U) (u := z0) (by omega : k0 ≤ t_eff + 1))
          have hle : P0 + (t_eff + 1) * d ≤ P0 + a * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hja) P0
          omega
        by_contra hlt
        let p := (puncture F U z0 k0).card - k0 * r
        let e0 := (puncture F U z0 t_eff).card - t_eff * r
        have hN_eq : (bfs F U z0 t_eff).card + p = r + e0 := by
          have : t_eff * r = k0 * r + r := by rw [← hk0_eq, Nat.add_mul, one_mul]
          omega
        have hshort : (bfs F U z0 (t_eff + 1)).card + e0 < d := by
          have : P0 + (t_eff + 1) * d = t_eff * r + d := by
            rw [Nat.add_mul, one_mul, ← add_assoc, hbase_eq, Nat.mul_comm r t_eff]
          omega
        by_cases hpbig : d + e0 ≤ p
        · -- Every v ∈ U0 has outdeg_{U0}(v) ≥ d ⇒ U0 is closed with minOut ≥ d ⇒ q*d < |U0|!
          have hNsmall : (bfs F U z0 t_eff).card ≤ r - d := by omega
          have hU0_ne : (puncture F U z0 k0).Nonempty := card_pos.mp (by
            have : 1 * d ≤ k0 * r := Nat.mul_le_mul hk01 dr
            omega)
          have hU0_deg : ∀ v ∈ puncture F U z0 k0, d ≤ (outN F (puncture F U z0 k0) v).card := by
            intro v hv
            have hsub : outN F U v ⊆ outN F (puncture F U z0 k0) v ∪ bfs F U z0 t_eff := by
              intro y hy
              have hy1 := puncture_step free hz0 (by omega) hv hy
              rw [puncture_succ, hk0_eq] at hy1
              rcases mem_union.mp hy1 with a | b
              · exact mem_union_left _ (mem_outN.mpr ⟨a, (mem_outN.mp hy).2⟩)
              · exact mem_union_right _ b
            have hc := (card_le_card hsub).trans (card_union_le _ _)
            have hdv := degR v hv
            omega
          have hbig := ch_d F (puncture F U z0 k0) hU0_ne hU0_deg (free.mono_set (puncture_sub_V hz0))
          omega
        · -- p < d + e0: apply mixed_failure_cost with h0 := d + e0 - p!
          let h0 := d + e0 - p
          have hcost := mixed_failure_cost (k := k0) (r := r) (d := d) (h := h0) (e := e0)
            free hz0 degR (fun v hv => degD v (bfs_sub hz0 _ hv))
            (by omega) (by rw [hk0_eq]; omega) (by dsimp only [h0]; omega)
            (by rw [hk0_eq]; dsimp only [h0]; omega) (by rw [hk0_eq]; dsimp only [h0]; omega)
            (by
              rw [hk0_eq]
              by_cases hz : e0 = 0
              · exact Or.inr (by omega)
              · exact Or.inl (by omega))
            (by omega) (by rw [show k0 + 2 = t_eff + 1 by omega]; exact hshort) ch_d
          rw [hk0_eq] at hcost
          -- Show RHS ≤ k0 * r + d * d ≤ P0 + (a - 2) * d + d * d ≤ q * d!
          have hident : p + h0 + h0 * (d - (e0 + 1)) + e0 * e0 + p * (d - (e0 + 1)) = d * d := by
            let a' := d - (e0 + 1)
            have ha' : d = a' + (e0 + 1) := by omega
            have hhp : h0 + p = d + e0 := by dsimp only [h0]; omega
            calc p + h0 + h0 * a' + e0 * e0 + p * a'
                = (h0 + p) * (a' + 1) + e0 * e0 := by ring
              _ = (d + e0) * (a' + 1) + e0 * e0 := by rw [hhp]
              _ = d * d := by
                conv_lhs => rw [ha']
                conv_rhs => rw [ha']
                ring
          have hcard : (puncture F U z0 k0).card = k0 * r + p := by dsimp only [p]; omega
          have hbound : (puncture F U z0 k0).card + h0 + h0 * (d - (e0 + 1)) +
              ((bfs F U z0 t_eff).card - q) ≤ k0 * r + d * d := by
            by_cases hNq : (bfs F U z0 t_eff).card ≤ q
            · have hz : (bfs F U z0 t_eff).card - q = 0 := by omega
              rw [hz, add_zero]; omega
            · have he1 : 1 ≤ e0 := by omega
              have hesq : e0 ≤ e0 * e0 := by simpa using Nat.mul_le_mul_left e0 he1
              have hdiff : (bfs F U z0 t_eff).card - q ≤ e0 - p := by omega
              omega
          have hk0_le : k0 * r ≤ P0 + (a - 2) * d := by
            have h1 : k0 * r + r = t_eff * r := by rw [← hk0_eq, Nat.add_mul, one_mul]
            have h2 : (t_eff - 1) * d ≤ (a - 2) * d := Nat.mul_le_mul_right d (by omega)
            have h3 : (t_eff - 1) * d + d = t_eff * d := by
              rw [show (t_eff - 1) * d + d = ((t_eff - 1) + 1) * d by ring, Nat.sub_add_cancel ht1]
            have h4 : P0 + t_eff * d = t_eff * r := by rw [hbase_eq, Nat.mul_comm r t_eff]
            omega
          omega
    · -- Inductive step: j = s + 2 with t_eff ≤ s and s + 2 ≤ a!
      let s := j - 2
      have hs_eq : s + 2 = j := by omega
      have hts : t_eff ≤ s := by omega
      have hPs : P0 + s * d ≤ (puncture F U z0 s).card := ih s (by omega) (by omega) hts
      have hPs1 : P0 + (s + 1) * d ≤ (puncture F U z0 (s + 1)).card := ih (s + 1) (by omega) (by omega) (by omega)
      by_cases hSbig : q * d < (puncture F U z0 (s + 1)).card
      · have hmono := card_le_card (puncture_mono_radius (D := F) (V := U) (u := z0) (by omega : s + 1 ≤ j))
        have hle : P0 + j * d ≤ P0 + a * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hja) P0
        omega
      have hnext1 : (puncture F U z0 (s + 1)).card = (puncture F U z0 s).card + (bfs F U z0 (s + 1)).card :=
        LeanCH.BR.ExtFloorDepth.next_card
      have hnext2 : (puncture F U z0 j).card = (puncture F U z0 (s + 1)).card + (bfs F U z0 j).card := by
        rw [← hs_eq]; exact LeanCH.BR.ExtFloorDepth.next_card
      by_contra hlt
      let p := (puncture F U z0 s).card - (P0 + s * d)
      let es := (puncture F U z0 (s + 1)).card - (P0 + (s + 1) * d)
      have hN_eq : (bfs F U z0 (s + 1)).card + p = d + es := by
        have : (s + 1) * d = s * d + d := by rw [Nat.add_mul, one_mul]
        omega
      have hshort : (bfs F U z0 j).card + es < d := by
        have : j * d = (s + 1) * d + d := by rw [← hs_eq]; ring
        omega
      by_cases hde : d ≤ es + 1
      · -- bfs j = 0 ⇒ puncture (s + 1) is closed with minOut ≥ d ⇒ q*d < |puncture (s+1)|!
        have hTj0 : (bfs F U z0 j).card = 0 := by omega
        have hne : (puncture F U z0 (s + 1)).Nonempty := card_pos.mp (by
          have : 1 * d ≤ (s + 1) * d := Nat.mul_le_mul_right d (by omega)
          omega)
        have hminP : ∀ v ∈ puncture F U z0 (s + 1), d ≤ (outN F (puncture F U z0 (s + 1)) v).card := by
          intro v hv
          have hsub : outN F U v ⊆ outN F (puncture F U z0 (s + 1)) v := by
            intro y hy
            have hy2 := puncture_step free hz0 (by omega) hv hy
            rw [puncture_succ, show s + 1 + 1 = j by omega] at hy2
            rcases mem_union.mp hy2 with a | b
            · exact mem_outN.mpr ⟨a, (mem_outN.mp hy).2⟩
            · exact absurd (card_pos.mpr ⟨y, b⟩) (by omega)
          exact (degD v (puncture_sub_V hz0 hv)).trans (card_le_card hsub)
        have hbig := ch_d F (puncture F U z0 (s + 1)) hne hminP (free.mono_set (puncture_sub_V hz0))
        omega
      by_cases hpbig : d + es ≤ p
      · -- bfs (s + 1) = 0 ⇒ puncture s is closed with minOut ≥ d ⇒ q*d < |puncture s| ≤ |puncture (s+1)|!
        have hN0 : (bfs F U z0 (s + 1)).card = 0 := by omega
        have hne : (puncture F U z0 s).Nonempty := card_pos.mp (by
          have : 1 * d ≤ s * d := Nat.mul_le_mul_right d (by omega)
          omega)
        have hminP : ∀ v ∈ puncture F U z0 s, d ≤ (outN F (puncture F U z0 s) v).card := by
          intro v hv
          have hsub : outN F U v ⊆ outN F (puncture F U z0 s) v := by
            intro y hy
            have hy1 := puncture_step free hz0 (by omega) hv hy
            rw [puncture_succ] at hy1
            rcases mem_union.mp hy1 with a | b
            · exact mem_outN.mpr ⟨a, (mem_outN.mp hy).2⟩
            · exact absurd (card_pos.mpr ⟨y, b⟩) (by omega)
          exact (degD v (puncture_sub_V hz0 hv)).trans (card_le_card hsub)
        have hbig := ch_d F (puncture F U z0 s) hne hminP (free.mono_set (puncture_sub_V hz0))
        omega
      -- es + 1 < d and p < d + es: apply mixed_failure_cost with r := d, d := d, hs := d + es - p!
      let hs := d + es - p
      have hcost := mixed_failure_cost (k := s) (r := d) (d := d) (h := hs) (e := es)
        free hz0 (fun v hv => degD v (puncture_sub_V hz0 hv))
        (fun v hv => degD v (bfs_sub hz0 _ hv))
        (by omega) (by omega) (by dsimp only [hs]; omega)
        (by dsimp only [hs]; omega) (by dsimp only [hs]; omega)
        (by
          by_cases hz : es = 0
          · exact Or.inr (by omega)
          · exact Or.inl (by omega))
        (by omega) (by rw [hs_eq]; exact hshort) ch_d
      have hident : p + hs + hs * (d - (es + 1)) + es * es + p * (d - (es + 1)) = d * d := by
        let a' := d - (es + 1)
        have ha' : d = a' + (es + 1) := by omega
        have hhp : hs + p = d + es := by dsimp only [hs]; omega
        calc p + hs + hs * a' + es * es + p * a'
            = (hs + p) * (a' + 1) + es * es := by ring
          _ = (d + es) * (a' + 1) + es * es := by rw [hhp]
          _ = d * d := by
            conv_lhs => rw [ha']
            conv_rhs => rw [ha']
            ring
      have hcard : (puncture F U z0 s).card = P0 + s * d + p := by dsimp only [p]; omega
      have hbound : (puncture F U z0 s).card + hs + hs * (d - (es + 1)) +
          ((bfs F U z0 (s + 1)).card - q) ≤ P0 + s * d + d * d := by
        by_cases hNq : (bfs F U z0 (s + 1)).card ≤ q
        · have hz : (bfs F U z0 (s + 1)).card - q = 0 := by omega
          rw [hz, add_zero]; omega
        · have he1 : 1 ≤ es := by omega
          have hesq : es ≤ es * es := by simpa using Nat.mul_le_mul_left es he1
          have hdiff : (bfs F U z0 (s + 1)).card - q ≤ es - p := by omega
          omega
      have hs_le : s * d ≤ (a - 2) * d := Nat.mul_le_mul_right d (by omega)
      omega

/-! ### 3. Core-surplus boosted in-ball column cap -/

private theorem lift_walk {D F : CH.Digraph} {W U : Finset ℕ} {e : ℕ → ℕ}
    (mem : ∀ x ∈ W, e x ∈ U) (arc : ∀ x y, F (e x) (e y) = D x y)
    {x y n : ℕ} (w : Walk D W x y n) : Walk F U (e x) (e y) n := by
  induction w with
  | refl => exact .refl _
  | step vy xy _ ih => exact .step (mem _ vy) ((arc _ _).trans xy) ih

private theorem proj_walk {D F : CH.Digraph} {W U : Finset ℕ} {p : ℕ → ℕ}
    (mem : ∀ x ∈ U, p x ∈ W) (arc : ∀ x y, F x y = D (p x) (p y))
    {x y n : ℕ} (w : Walk F U x y n) : Walk D W (p x) (p y) n := by
  induction w with
  | refl => exact .refl _
  | step vy xy _ ih => exact .step (mem _ vy) ((arc _ _).symm.trans xy) ih

private theorem walk_in_puncture {D : CH.Digraph} {V : Finset ℕ} {u q k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k ≤ q) :
    ∀ {m j x y}, x ∈ puncture D V u j → j + m ≤ k → Walk D V x y m →
      y ∈ puncture D V u (j + m) ∧ Walk D (puncture D V u k) x y m := by
  intro m
  induction m with
  | zero =>
    intro j x y hx _ w
    cases w; exact ⟨hx, .refl _⟩
  | succ m ih =>
    intro j x y hx hjm w
    cases w with
    | step hv hxv w' =>
      have hv1 : _ ∈ puncture D V u (j + 1) := puncture_step free hu (by omega) hx (mem_outN.mpr ⟨hv, hxv⟩)
      have hvU : _ ∈ puncture D V u k := puncture_mono_radius (by omega) hv1
      obtain ⟨hy, hw'⟩ := ih hv1 (by omega) w'
      rw [show j + 1 + m = j + (m + 1) by omega] at hy
      exact ⟨hy, .step hvU hxv hw'⟩

/-- **Boosted Column Cap (`pair_column_cap_boost`):**
For `z ∈ bfs D V u j` (`1 ≤ j ≤ k`) and any `t_eff ≤ k - j` with `t_eff + 1 ≤ q - k` and
`t_eff * (r - d) + (q - k - 2) * d + d * d ≤ q * d`:
  `Pred.card + 1 + t_eff * (r - d) + d * (q - k) ≤ |U| + h + h * (d - (e + 1)) + (|N| - q)`. -/
theorem pair_column_cap_boost {D : CH.Digraph} {V Pred : Finset ℕ} {u q r k h e d j t_eff z : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hp : 1 ≤ h) (hn : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q)
    (short : (bfs D V u (k + 2)).card + e < r)
    (low : ∀ v ∈ V, ∀ s, s < k + 2 → r * s ≤ (puncture D V v s).card)
    (j1 : 1 ≤ j) (jk : j ≤ k) (zj : z ∈ bfs D V u j)
    (htj : t_eff ≤ k - j) (hta : t_eff + 1 ≤ q - k)
    (hreach : t_eff * (r - d) + (q - k - 2) * d + d * d ≤ q * d)
    (pred : ∀ y ∈ Pred, y ∈ puncture D V u k ∧ y ≠ z ∧
      ∃ n ≤ k, Walk D (puncture D V u k) y z n) :
    Pred.card + 1 + t_eff * (r - d) + d * (q - k) ≤
      (puncture D V u k).card + h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) := by
  classical
  have zu : z ∈ puncture D V u k := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨j1, jk⟩, zj⟩
  have zjP : z ∈ puncture D V u j := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨j1, le_rfl⟩, zj⟩
  obtain ⟨W, uw, wv, _, pos, cost⟩ := LeanCH.BR.ExtWideSegment.failure_retained_budget_of_budget
    free hu deg kq nq hp hn width safe (by omega : 1 ≤ d) short
  obtain ⟨F, Uc, eMap, pMap, hf, degUc, sz, hinj, hmem, hp0, hpW, harc⟩ :=
    exists_deficiency_completion_proj (d := d) (free.mono_set wv) pos
  have hdeg_proj : ∀ x ∈ Uc, pMap x ∈ puncture D V u (k - 1) → r ≤ (outN F Uc x).card := by
    intro x _ hpx
    have hsub : (outN D V (pMap x)).image eMap ⊆ outN F Uc x := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      have hwU : w ∈ puncture D V u k := by
        have := puncture_step free hu (by omega) hpx hw
        rwa [show k - 1 + 1 = k by omega] at this
      exact mem_outN.mpr ⟨hmem w (uw hwU), by rw [harc, hp0]; exact (mem_outN.mp hw).2⟩
    have h1 := deg (pMap x) (puncture_sub_V hu hpx)
    have h2 := card_le_card hsub
    rw [card_image_of_injective _ hinj] at h2
    omega
  have degR : ∀ x ∈ puncture F Uc (eMap z) (t_eff - 1), r ≤ (outN F Uc x).card := by
    intro x hx
    have hxUc : x ∈ Uc := puncture_sub_V (hmem z (uw zu)) hx
    obtain ⟨m, hm, mx⟩ := mem_biUnion.mp hx
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_le : m ≤ t_eff - 1 := (mem_Icc.mp hm).2
    have wF : Walk F Uc (eMap z) x m := bfs_depth m x mx
    have wD : Walk D V z (pMap x) m := by
      have := proj_walk hpW harc wF
      rw [hp0] at this
      exact this.mono wv
    have hpx_m : pMap x ∈ puncture D V u (j + m) := (walk_in_puncture (k := k) free hu (by omega) zjP (by omega) wD).1
    exact hdeg_proj x hxUc (puncture_mono_radius (by omega : j + m ≤ k - 1) hpx_m)
  have pref : ∀ s ≤ t_eff, r * s ≤ (puncture F Uc (eMap z) s).card := by
    intro s hs
    have hsub : (ball D V z s).image eMap ⊆ ball F Uc (eMap z) s := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨_, m, hms, wD⟩ := mem_ball.mp hw
      obtain ⟨hwP, wU⟩ := walk_in_puncture free hu (by omega) zjP (by omega : j + m ≤ k) wD
      have hwU : w ∈ puncture D V u k := puncture_mono_radius (by omega) hwP
      exact mem_ball.mpr ⟨hmem w (uw hwU), m, hms, lift_walk (F := F) hmem (fun a b => by rw [harc, hp0, hp0]) (wU.mono uw)⟩
    have hc := card_le_card hsub
    rw [card_image_of_injective _ hinj, ball_card_bfs (bfs_sub hu j zj),
        ball_card_bfs (hmem z (uw zu)), ← puncture_card, ← puncture_card] at hc
    have hlow := low z (bfs_sub hu j zj) s (by omega)
    omega
  have hgrowth := boosted_puncture_floor hf (hmem z (uw zu)) degUc degR pref
    d2 dr rq win hta (by omega) hreach
  have hincoming : (insert z Pred).image eMap ⊆ inBall F Uc (eMap z) k := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp hy with hyz | hyP
    · rw [hyz]
      exact mem_filter.mpr ⟨hmem z (uw zu), decide_eq_true (mem_ball.mpr ⟨hmem z (uw zu), 0, by omega, .refl _⟩)⟩
    · obtain ⟨yu, _, n, nk, wU⟩ := pred y hyP
      have wF := lift_walk (F := F) hmem (fun a b => by rw [harc, hp0, hp0]) (wU.mono uw)
      exact mem_filter.mpr ⟨hmem y (uw yu), decide_eq_true (mem_ball.mpr ⟨hmem z (uw zu), n, nk, wF⟩)⟩
  have hold := card_le_card hincoming
  have hfresh : z ∉ Pred := fun h => (pred z h).2.1 rfl
  rw [card_image_of_injective _ hinj, card_insert_of_notMem hfresh] at hold
  have hballs := single_vertex_two_balls (i := q - k) (j := k) hf (by omega) (hmem z (uw zu))
  rw [ball_card_bfs (hmem z (uw zu)), ← puncture_card, sz] at hballs
  rw [Nat.mul_comm (q - k) d] at hgrowth
  omega

/-! ### 4. Variable-`Δ` cap count and boosted pair-count budget -/

/-- Vertex-dependent cap count: allows `Δ : α → ℤ` to vary with the vertex `x ∈ U`. -/
theorem cap_count_var {α : Type*} [DecidableEq α] {U : Finset α} {R : α → α → Prop} [DecidableRel R]
    (irrefl : ∀ x ∈ U, ¬ R x x) (asymm : ∀ x ∈ U, ∀ y ∈ U, R x y → ¬ R y x)
    (ℓ Δ : α → ℤ)
    (low : ∀ x ∈ U, ℓ x ≤ (LeanCH.BR.ClaudePair.outR U R x).card)
    (cap : ∀ x ∈ U, ((LeanCH.BR.ClaudePair.inR U R x).card : ℤ) + Δ x ≤ (U.card : ℤ) - 1) :
    ∑ x ∈ U, max 0 (Δ x - ℓ x) ≤ (U.card : ℤ) * ((U.card : ℤ) - 1) - 2 * ∑ x ∈ U, ℓ x := by
  rw [← LeanCH.BR.ClaudePair.pair_budget_delta irrefl asymm ℓ, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have s := LeanCH.BR.ClaudePair.split_card irrefl asymm hx
  have s' : ((LeanCH.BR.ClaudePair.outR U R x).card : ℤ) + (LeanCH.BR.ClaudePair.inR U R x).card +
      (LeanCH.BR.ClaudePair.incR U R x).card + 1 = U.card := by exact_mod_cast s
  have l := low x hx
  have c := cap x hx
  apply max_le <;> linarith

private theorem sum_shell_boost {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} {F g : ℕ → ℤ}
    (constant : ∀ i, i < k → ∀ v ∈ bfs D V u (i + 1), F v = g i) :
    ∑ v ∈ puncture D V u k, F v =
      ∑ i ∈ range k, ((bfs D V u (i + 1)).card : ℤ) * g i := by
  classical
  induction k with
  | zero => simp [puncture]
  | succ k ih =>
    have dis : Disjoint (puncture D V u k) (bfs D V u (k + 1)) := by
      apply disjoint_left.mpr
      intro x hx nx
      obtain ⟨j, hj, xj⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (bfs_disj j (k + 1) (by have := (mem_Icc.mp hj).2; omega)) xj nx
    rw [puncture_succ, sum_union dis, ih (fun i hi => constant i (by omega)), sum_range_succ]
    congr 1
    calc _ = ∑ _v ∈ bfs D V u (k + 1), g k := sum_congr rfl (constant k (by omega))
      _ = _ := by simp

private theorem weighted_prefix_boost (w P : ℕ → ℤ) (h0 : P 0 = 0)
    (step : ∀ i, P (i + 1) = P i + w i) (k : ℕ) :
    ∑ i ∈ range k, w i * ((k : ℤ) - 1 - i) = ∑ i ∈ range k, P i := by
  have mass (m : ℕ) : ∑ i ∈ range m, w i = P m := by
    induction m with
    | zero => simp [h0]
    | succ m im => rw [sum_range_succ, im, step]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    have term (i : ℕ) : w i * ((k : ℤ) + 1 - 1 - i) = w i * ((k : ℤ) - 1 - i) + w i := by ring
    simp_rw [term]
    rw [sum_add_distrib, ih, mass]; ring

private theorem twice_prefix_boost (P X : ℕ → ℤ) (r : ℤ) (bal : ∀ i, P i = r * i + X i) (k : ℕ) :
    2 * (∑ i ∈ range k, P i) = r * k * ((k : ℤ) - 1) + 2 * (∑ i ∈ range k, X i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ, bal]
    linarith only [ih, show r * ((k : ℤ) + 1) * (k + 1 - 1) = r * k * (k - 1) + 2 * (r * k) by ring]

/-- Boosted two-piece ramp function: slope `-d` on the top `tcap` steps, slope `-r` below. -/
def rampBoost (H : ℤ) (r d tcap k i : ℕ) : ℤ :=
  max 0 (H + ((min (k - i) tcap : ℕ) : ℤ) * ((r : ℤ) - d) - (r : ℤ) * ((k : ℤ) - i))

theorem excess_coefficient_boost (H : ℤ) {r d : ℕ} (dr : d ≤ r) (tcap k i : ℕ) (ik : i < k) :
    (r : ℤ) ≤ 2 * r - (rampBoost H r d tcap k (i + 1) - rampBoost H r d tcap k i) := by
  unfold rampBoost
  have hdiff :
      (H + ((min (k - (i + 1)) tcap : ℕ) : ℤ) * ((r : ℤ) - d) - (r : ℤ) * ((k : ℤ) - (i + 1 : ℕ))) -
      (H + ((min (k - i) tcap : ℕ) : ℤ) * ((r : ℤ) - d) - (r : ℤ) * ((k : ℤ) - i)) ≤ r := by
    have hmin_le : min (k - (i + 1)) tcap ≤ min (k - i) tcap := by omega
    have hmul : (((min (k - (i + 1)) tcap : ℕ) : ℤ) - ((min (k - i) tcap : ℕ) : ℤ)) * ((r : ℤ) - d) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    rw [Nat.cast_succ]
    linarith
  omega

/-- Graph form of the core-surplus boosted pair budget. -/
theorem graph_budget_boost {D : CH.Digraph} {V : Finset ℕ} {q r u k e d h tcap : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (half : 2 * k ≤ q) (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hp : 1 ≤ h) (hn : h ≤ (bfs D V u (k + 1)).card) (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q) (win : 2 * d - 5 ≤ q)
    (htcap_a : tcap + 1 ≤ q - k)
    (htcap_reach : tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d)
    (short : (bfs D V u (k + 2)).card + e < r)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (L : ℤ)
    (hL : L ≤ (d * (q - k) : ℕ) - ((h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) : ℕ) : ℤ) +
      ((bfs D V u (k + 1)).card : ℤ) - r) :
    let w := fun i => ((bfs D V u (i + 1)).card : ℤ)
    let P := fun i => ((puncture D V u i).card : ℤ)
    let X := fun i => P i - (r : ℤ) * i
    let n := ((bfs D V u (k + 1)).card : ℤ) - r
    ∑ i ∈ range k, w i * rampBoost L r d tcap k (i + 1) ≤
      (r : ℤ) * k * (r - 1 : ℤ) + 2 * (r : ℤ) * k * (X k + n) - 2 * (r : ℤ) * (∑ i ∈ range k, X i)
        + (X k) ^ 2 - X k + 2 * n * X k := by
  classical
  let U := puncture D V u k
  let w := fun i => ((bfs D V u (i + 1)).card : ℤ)
  let P := fun i => ((puncture D V u i).card : ℤ)
  let X := fun i => P i - (r : ℤ) * i
  let n := ((bfs D V u (k + 1)).card : ℤ) - r
  let Δ0 : ℤ := (d * (q - k) : ℕ) - ((h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) : ℕ) : ℤ)
  let dep (y : ℕ) := if hy : y ∈ U then Classical.choose (mem_biUnion.mp hy) else 0
  have uniq {y i : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (yi : y ∈ bfs D V u i) : dep y = i := by
    have yu : y ∈ U := mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨i1, ik⟩, yi⟩
    simp only [dep, dite_eq_left yu]
    by_contra ne
    exact disjoint_left.mp (bfs_disj _ i ne) (Classical.choose_spec (mem_biUnion.mp yu)).2 yi
  let R := Rel D V u k
  let ell := fun y => (r : ℤ) * ((k : ℤ) - dep y) - n
  let Δ := fun y => Δ0 + ((min (k - dep y) tcap : ℕ) : ℤ) * ((r : ℤ) - d)
  have lower (y : ℕ) (yu : y ∈ U) : ell y ≤ (LeanCH.BR.ClaudePair.outR U R y).card := by
    obtain ⟨j, hj, yj⟩ := mem_biUnion.mp yu
    obtain ⟨j1, jk⟩ := mem_Icc.mp hj
    obtain ⟨S, su, rr, c⟩ := row_lower free hu (by omega) j1 jk yj
      (low y (bfs_sub hu j yj) (k + 1 - j) (by omega))
    have incl : S ⊆ LeanCH.BR.ClaudePair.outR U R y := fun x hx => mem_filter.mpr ⟨su hx, rr x hx⟩
    have cnt := Nat.add_le_add_right (card_le_card incl) (bfs D V u (k + 1)).card
    have cz : (r : ℤ) * ((k : ℤ) + 1 - j) ≤ ((LeanCH.BR.ClaudePair.outR U R y).card : ℤ) + (bfs D V u (k + 1)).card := by
      have nz : j ≤ k + 1 := by omega
      have original : (r : ℤ) * ((k + 1 - j : ℕ) : ℤ) ≤ ((LeanCH.BR.ClaudePair.outR U R y).card : ℤ) + (bfs D V u (k + 1)).card := by
        exact_mod_cast c.trans cnt
      simpa only [Nat.cast_sub nz, Nat.cast_succ] using original
    dsimp only [ell, n]
    rw [uniq j1 jk yj]; linarith
  have upper (x : ℕ) (xu : x ∈ U) : ((LeanCH.BR.ClaudePair.inR U R x).card : ℤ) + Δ x ≤ (U.card : ℤ) - 1 := by
    obtain ⟨j, hj, xj⟩ := mem_biUnion.mp xu
    obtain ⟨j1, jk⟩ := mem_Icc.mp hj
    let teff := min (k - j) tcap
    have hteff_le : teff ≤ tcap := Nat.min_le_right _ _
    have hreach_x : teff * (r - d) + (q - k - 2) * d + d * d ≤ q * d :=
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right (r - d) hteff_le) _) _).trans htcap_reach
    have cut := pair_column_cap_boost (Pred := LeanCH.BR.ClaudePair.inR U R x)
      free hu deg kq nq hp hn width safe d2 dr rq win short low j1 jk xj
      (Nat.min_le_left _ _) (by omega) hreach_x (fun y hy => column_walk (mem_filter.mp hy).2)
    have hdep : dep x = j := uniq j1 jk xj
    dsimp only [Δ, Δ0]
    rw [hdep]
    have hmulZ : ((teff * (r - d) : ℕ) : ℤ) = ((teff : ℕ) : ℤ) * ((r : ℤ) - d) := by
      push_cast [Nat.cast_sub dr]; rfl
    have hcutZ : ((LeanCH.BR.ClaudePair.inR U R x).card : ℤ) + 1 +
        ((teff * (r - d) : ℕ) : ℤ) + ((d * (q - k) : ℕ) : ℤ) ≤
        (U.card : ℤ) + ((h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) : ℕ) : ℤ) := by
      have hcut' : (LeanCH.BR.ClaudePair.inR U R x).card + 1 + teff * (r - d) + d * (q - k) ≤
          U.card + (h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q)) := by
        simpa only [add_assoc] using cut
      exact_mod_cast hcut'
    rw [hmulZ] at hcutZ
    change ((LeanCH.BR.ClaudePair.inR U R x).card : ℤ) +
      (((d * (q - k) : ℕ) : ℤ) - ((h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) : ℕ) : ℤ) +
        ((teff : ℕ) : ℤ) * ((r : ℤ) - d)) ≤ (U.card : ℤ) - 1
    linarith
  have cap := cap_count_var (U := U) (R := R)
    (fun x _ h => h.1 rfl) (fun _ _ _ _ h => LeanCH.BR.ExtPairPaths.asymm free hu half h)
    ell Δ lower upper
  have small := sum_shell_boost (k := k) (D := D) (V := V) (u := u)
    (F := ell) (g := fun i => (r : ℤ) * ((k : ℤ) - 1 - i) - n) (by
      intro i ik y yi
      dsimp only [ell]
      rw [uniq (i := i + 1) (by omega) (by omega) yi, Nat.cast_succ]; ring)
  have big := sum_shell_boost (k := k) (D := D) (V := V) (u := u)
    (F := fun y => max 0 (Δ y - ell y))
    (g := fun i => rampBoost (Δ0 + n) r d tcap k (i + 1)) (by
      intro i ik y yi
      dsimp only [Δ, ell, rampBoost]
      rw [uniq (i := i + 1) (by omega) (by omega) yi]
      congr 1; ring)
  change ∑ y ∈ puncture D V u k, max 0 (Δ y - ell y) ≤
    (P k) * (P k - 1) - 2 * (∑ y ∈ puncture D V u k, ell y) at cap
  rw [small, big] at cap
  have base : P 0 = 0 := by simp [P, puncture]
  have plus (i : ℕ) : P (i + 1) = P i + w i := by
    dsimp only [P, w]; rw [LeanCH.BR.ExtFloorDepth.next_card, Nat.cast_add]
  have mass (t : ℕ) : ∑ i ∈ range t, w i = P t := by
    induction t with
    | zero => simpa using base.symm
    | succ i ih => rw [sum_range_succ, ih, plus]
  have linear : (∑ i ∈ range k, w i * ((r : ℤ) * ((k : ℤ) - 1 - i) - n)) =
      (r : ℤ) * (∑ i ∈ range k, P i) - n * P k := by
    simp_rw [show ∀ i : ℕ, w i * ((r : ℤ) * ((k : ℤ) - 1 - i) - n) =
      (r : ℤ) * (w i * ((k : ℤ) - 1 - i)) - n * w i by intro i; ring]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, weighted_prefix_boost w P base plus, mass]
  rw [linear] at cap
  have double := twice_prefix_boost P X r (fun i => by dsimp [X]; ring) k
  have mult := congrArg (fun a : ℤ => (r : ℤ) * a) double
  have endval : P k = (r : ℤ) * k + X k := by dsimp [X]; ring
  have hmono_L : ∑ i ∈ range k, w i * rampBoost L r d tcap k (i + 1) ≤
      ∑ i ∈ range k, w i * rampBoost (Δ0 + n) r d tcap k (i + 1) := by
    apply sum_le_sum
    intro i _
    have hclip : L ≤ Δ0 + n := by
      change L ≤ Δ0 + (↑(bfs D V u (k + 1)).card : ℤ) - r at hL
      dsimp only [n]; linarith only [hL]
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    unfold rampBoost
    exact max_le_max le_rfl (by linarith)
  refine hmono_L.trans ?_
  rw [endval] at cap
  linarith only [cap, mult]

/-! ### 5. Two-piece boosted `last_layers` and pure-`ℕ` polynomial certificate -/

/-- Pure-`ℕ` two-piece penalty for `t` top layers when the top `m1` layers drop at slope `d`
and the remaining `t - m1` layers drop at slope `R`. -/
def twoPiecePenalty (d R t m1 : ℕ) : ℕ :=
  d * (m1 - 1) * (2 * t - m1) + R * (t - m1) * (t - m1 + 1)

private theorem sum_range_nat_id (n : ℕ) : 2 * ∑ j ∈ range n, j = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h1 : 2 * ((∑ j ∈ range m, j) + m) = 2 * (∑ j ∈ range m, j) + 2 * m := by ring
    have h2 : (m + 1) * (m + 1 - 1) = m * (m - 1) + 2 * m := by
      cases m with
      | zero => simp
      | succ m' =>
        have e1 : m' + 1 + 1 - 1 = m' + 1 := by omega
        have e2 : m' + 1 - 1 = m' := by omega
        rw [e1, e2]; ring
    omega

/-- **Two-piece boosted minorant (`last_layers_boost`):**
For `1 ≤ m1 ≤ t ≤ k`, `m1 - 1 ≤ tcap`, `d ≤ r ≤ R`:
  `2 * t * H - twoPiecePenalty d R t m1 ≤ 2 * ∑ i ∈ range k, rampBoost H r d tcap k (i + 1)`. -/
theorem last_layers_boost (H : ℤ) {r d R tcap k t m1 : ℕ}
    (dr : d ≤ r) (rR : r ≤ R) (hm1 : 1 ≤ m1) (hm1t : m1 ≤ t) (htk : t ≤ k)
    (hm1_cap : m1 - 1 ≤ tcap) :
    2 * (t : ℤ) * H - (twoPiecePenalty d R t m1 : ℤ) ≤
      2 * ∑ i ∈ range k, rampBoost H r d tcap k (i + 1) := by
  -- Reindex the last t terms by j = k - (i + 1) ∈ range t:
  let g : ℕ → ℤ := fun j => rampBoost H r d tcap k (k - j)
  have hpart : ∑ i ∈ range k, rampBoost H r d tcap k (i + 1) =
      (∑ i ∈ range (k - t), rampBoost H r d tcap k (i + 1)) +
      (∑ s ∈ range t, rampBoost H r d tcap k (k - t + s + 1)) := by
    have h := sum_range_add (fun i => rampBoost H r d tcap k (i + 1)) (k - t) t
    rw [Nat.sub_add_cancel htk] at h
    exact h
  have hnonneg : 0 ≤ ∑ i ∈ range (k - t), rampBoost H r d tcap k (i + 1) :=
    sum_nonneg (fun _ _ => le_max_left _ _)
  have hrev : ∑ s ∈ range t, rampBoost H r d tcap k (k - t + s + 1) = ∑ j ∈ range t, g j := by
    apply Finset.sum_bij (fun s _ => t - 1 - s)
    · intro s hs; exact mem_range.mpr (by have := mem_range.mp hs; omega)
    · intro s1 hs1 s2 hs2 h; have := mem_range.mp hs1; have := mem_range.mp hs2; omega
    · intro j hj
      refine ⟨t - 1 - j, mem_range.mpr (by have := mem_range.mp hj; omega), by have := mem_range.mp hj; omega⟩
    · intro s hs
      have hst : s < t := mem_range.mp hs
      dsimp only [g]
      congr 1; omega
  -- Split range t into range m1 (j < m1 ⇒ j ≤ tcap) and remaining (m1 + l, l < t - m1)
  have hsplit : ∑ j ∈ range t, g j =
      (∑ j ∈ range m1, g j) + (∑ l ∈ range (t - m1), g (m1 + l)) := by
    have h := sum_range_add g m1 (t - m1)
    rw [Nat.add_sub_cancel' hm1t] at h
    exact h
  have h1_lb : ∑ j ∈ range m1, (H - (d : ℤ) * j) ≤ ∑ j ∈ range m1, g j := by
    apply sum_le_sum
    intro j hj
    have hjm : j < m1 := mem_range.mp hj
    dsimp only [g, rampBoost]
    apply le_trans _ (le_max_right _ _)
    have heq1 : k - (k - j) = j := by omega
    have heq2 : min j tcap = j := by omega
    have hsubZ : (k : ℤ) - ((k - j : ℕ) : ℤ) = (j : ℤ) := by
      have : j ≤ k := by omega
      push_cast [Nat.cast_sub this]; ring
    rw [heq1, heq2, hsubZ]; ring_nf; exact le_rfl
  have h2_lb : ∑ l ∈ range (t - m1), (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ) - (R : ℤ) * ((l + 1 : ℕ) : ℤ)) ≤
      ∑ l ∈ range (t - m1), g (m1 + l) := by
    apply sum_le_sum
    intro l hl
    have hlt : m1 + l < t := by have := mem_range.mp hl; omega
    dsimp only [g, rampBoost]
    apply le_trans _ (le_max_right _ _)
    have heq1 : k - (k - (m1 + l)) = m1 + l := by omega
    have hmin_ge : m1 - 1 ≤ min (m1 + l) tcap := Nat.le_min.mpr ⟨by omega, hm1_cap⟩
    have hsubZ : (k : ℤ) - ((k - (m1 + l) : ℕ) : ℤ) = ((m1 + l : ℕ) : ℤ) := by
      have : m1 + l ≤ k := by omega
      push_cast [Nat.cast_sub this]; ring
    rw [heq1, hsubZ]
    have hmul1 : ((m1 - 1 : ℕ) : ℤ) * ((r : ℤ) - d) ≤ ((min (m1 + l) tcap : ℕ) : ℤ) * ((r : ℤ) - d) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmin_ge) (by omega)
    have hmul2 : (r : ℤ) * ((l + 1 : ℕ) : ℤ) ≤ (R : ℤ) * ((l + 1 : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast rR) (by positivity)
    have hm1Z : ((m1 + l : ℕ) : ℤ) = ((m1 - 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hm1]; ring
    rw [hm1Z]
    linarith
  have hsum1 : 2 * ∑ j ∈ range m1, (H - (d : ℤ) * j) =
      2 * (m1 : ℤ) * H - (d : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have hS : 2 * ∑ j ∈ range m1, (j : ℤ) = (m1 : ℤ) * ((m1 : ℤ) - 1) := by
      have hn := sum_range_nat_id m1
      have hnZ : (2 * ∑ j ∈ range m1, j : ℤ) = ((m1 * (m1 - 1) : ℕ) : ℤ) := by exact_mod_cast hn
      push_cast [Nat.cast_sub hm1] at hnZ
      exact hnZ
    linarith [congrArg (fun x : ℤ => (d : ℤ) * x) hS]
  have hsum2 : 2 * ∑ l ∈ range (t - m1), (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ) - (R : ℤ) * ((l + 1 : ℕ) : ℤ)) =
      2 * ((t - m1 : ℕ) : ℤ) * (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) -
      (R : ℤ) * ((t - m1 : ℕ) : ℤ) * (((t - m1 : ℕ) : ℤ) + 1) := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum]
    have hSl : 2 * ∑ l ∈ range (t - m1), ((l + 1 : ℕ) : ℤ) =
        ((t - m1 : ℕ) : ℤ) * (((t - m1 : ℕ) : ℤ) + 1) := by
      have h1 : ∀ l : ℕ, ((l + 1 : ℕ) : ℤ) = (l : ℤ) + 1 := fun l => by push_cast; ring
      simp_rw [h1]
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      have hn := sum_range_nat_id (t - m1)
      have hnZ : (2 * ∑ l ∈ range (t - m1), l : ℤ) = (((t - m1) * ((t - m1) - 1) : ℕ) : ℤ) := by exact_mod_cast hn
      rcases Nat.eq_zero_or_pos (t - m1) with hz | hpos
      · simp [hz]
      · push_cast [Nat.cast_sub hpos] at hnZ
        linarith
    linarith [congrArg (fun x : ℤ => (R : ℤ) * x) hSl]
  have hpen : (twoPiecePenalty d R t m1 : ℤ) =
      (d : ℤ) * (m1 : ℤ) * ((m1 : ℤ) - 1) +
      2 * ((t - m1 : ℕ) : ℤ) * ((d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) +
      (R : ℤ) * ((t - m1 : ℕ) : ℤ) * (((t - m1 : ℕ) : ℤ) + 1) := by
    unfold twoPiecePenalty
    push_cast [Nat.cast_sub hm1, Nat.cast_sub hm1t, Nat.cast_sub (show m1 ≤ 2 * t by omega)]
    ring
  have htm : ((t - m1 : ℕ) : ℤ) + (m1 : ℤ) = (t : ℤ) := by
    push_cast [Nat.cast_sub hm1t]; ring
  have hHsplit : 2 * (m1 : ℤ) * H + 2 * ((t - m1 : ℕ) : ℤ) * (H - (d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) =
      2 * (t : ℤ) * H - 2 * ((t - m1 : ℕ) : ℤ) * ((d : ℤ) * ((m1 - 1 : ℕ) : ℤ)) := by
    rw [← htm]; ring
  linarith

/-- Boosted `level_margin`: certifies `(k, e, N, x)` simultaneously for ALL `r ≤ R` and ALL `(e, N, x)`
from two pure-`ℕ` inequalities. -/
theorem level_margin_boost {q r k e N x R d t z tcap : ℕ}
    (rq : r ≤ q) (rR : r ≤ R) (r1 : 1 ≤ r) (d2 : 2 ≤ d) (dr : d ≤ r)
    (da : d < q - k)
    (tk : t ≤ k) (zk : z ≤ k) (t1 : 1 ≤ t) (z1 : 1 ≤ z)
    (np : 0 < N) (nr : N ≤ r + e) (er : e < r) (endEq : (x : ℤ) + ((N : ℤ) - r) = e)
    (hB2 : 2 * R ≤ d * (q - k - d))
    (hC0 : d + R ≤ d * (q - k))
    (hC2 : 2 * R ≤ d * (q - k) - d - R)
    (hp1 : t * twoPiecePenalty d R t (min t (tcap + 1)) + 2 * t * k * (R - 1) + 2 * k * k <
      2 * t * t * (d * (q - k - d)))
    (hp2 : twoPiecePenalty d R z (min z (tcap + 1)) + 2 * k * (3 * R - 3) <
      2 * z * (d * (q - k) - d - R)) :
    let f := rampBoost (height q r k e N d) r d tcap k
    (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + (x : ℤ) ^ 2 - x + 2 * ((N : ℤ) - r) * x <
      (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + (x : ℤ) * f k := by
  let a := q - k
  let H := height q r k e N d
  let B : ℤ := (d : ℤ) * ((a : ℤ) - d)
  let C : ℤ := (d : ℤ) * a - d - R
  let f := rampBoost H r d tcap k
  let S := ∑ i ∈ range k, f (i + 1)
  have casesH : B + (e : ℤ) ^ 2 ≤ H ∨ C ≤ H := height_cases rq rR le_rfl d2 np nr er
  have hB_eq : ((d * (a - d) : ℕ) : ℤ) = B := by
    dsimp only [B, a]; push_cast [Nat.cast_sub (by omega : d ≤ q - k)]; rfl
  have hC_eq : ((d * a - d - R : ℕ) : ℤ) = C := by
    dsimp only [C, a]
    have h1 : d ≤ d * (q - k) := by omega
    have h2 : R ≤ d * (q - k) - d := by omega
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1]; ring
  have hB_ge : 2 * (R : ℤ) ≤ B := by rw [← hB_eq]; exact_mod_cast hB2
  have hC_ge : 2 * (R : ℤ) ≤ C := by rw [← hC_eq]; exact_mod_cast hC2
  have high : 2 * (r : ℤ) ≤ H := by rcases casesH with h | h <;> nlinarith [sq_nonneg (e : ℤ)]
  have fk : f k = H := by
    dsimp only [f, rampBoost]
    simp [show 0 ≤ H by omega]
  have endCost := mul_nonneg (Int.natCast_nonneg x)
    (show 0 ≤ f k - ((x : ℤ) - 1 + 2 * ((N : ℤ) - r)) by rw [fk]; omega)
  have bounds : (k : ℤ) * ((r : ℤ) - 1 + 2 * e) ≤ (k : ℤ) * ((R : ℤ) - 1 + 2 * e) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have strict : (k : ℤ) * ((r : ℤ) - 1 + 2 * e) < S := by
    by_contra! fail
    have fB := fail.trans bounds
    rcases casesH with low | big
    · let m1 := min t (tcap + 1)
      have hm1 : 1 ≤ m1 := Nat.le_min.mpr ⟨t1, by omega⟩
      have layers : 2 * (t : ℤ) * H - (twoPiecePenalty d R t m1 : ℤ) ≤ 2 * S :=
        last_layers_boost (tcap := tcap) H dr rR hm1 (Nat.min_le_left _ _) tk (by dsimp only [m1]; omega)
      have hp1Z : (t : ℤ) * (twoPiecePenalty d R t m1 : ℤ) + 2 * (t : ℤ) * k * ((R : ℤ) - 1) + 2 * (k : ℤ) ^ 2 <
          2 * (t : ℤ) ^ 2 * B := by
        have hcast : ((t * twoPiecePenalty d R t m1 + 2 * t * k * (R - 1) + 2 * k * k : ℕ) : ℤ) <
            ((2 * t * t * (d * (a - d)) : ℕ) : ℤ) := Nat.cast_lt.mpr hp1
        push_cast [Nat.cast_sub (by omega : 1 ≤ R), hB_eq] at hcast
        linarith
      have debt := mul_le_mul_of_nonneg_left fB (show 0 ≤ 2 * (t : ℤ) by omega)
      have area := mul_le_mul_of_nonneg_left layers (Int.natCast_nonneg t)
      have up := mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * (t : ℤ) ^ 2 by positivity)
      linarith only [debt, area, up, hp1Z, sq_nonneg ((t : ℤ) * e - k)]
    · let m1 := min z (tcap + 1)
      have hm1 : 1 ≤ m1 := Nat.le_min.mpr ⟨z1, by omega⟩
      have layers : 2 * (z : ℤ) * H - (twoPiecePenalty d R z m1 : ℤ) ≤ 2 * S :=
        last_layers_boost (tcap := tcap) H dr rR hm1 (Nat.min_le_left _ _) zk (by dsimp only [m1]; omega)
      have hp2Z : (twoPiecePenalty d R z m1 : ℤ) + 2 * (k : ℤ) * (3 * (R : ℤ) - 3) < 2 * (z : ℤ) * C := by
        have hcast : ((twoPiecePenalty d R z m1 + 2 * k * (3 * R - 3) : ℕ) : ℤ) <
            ((2 * z * (d * a - d - R) : ℕ) : ℤ) := Nat.cast_lt.mpr hp2
        push_cast [Nat.cast_sub (by omega : 3 ≤ 3 * R), hC_eq] at hcast
        linarith
      have up := mul_le_mul_of_nonneg_left big (show 0 ≤ 2 * (z : ℤ) by omega)
      have ecap := mul_le_mul_of_nonneg_left (show (R : ℤ) - 1 + 2 * e ≤ 3 * (R : ℤ) - 3 by omega)
        (Int.natCast_nonneg k)
      linarith only [fB, layers, up, ecap, hp2Z]
  have sr := mul_lt_mul_of_pos_left strict (show 0 < (r : ℤ) by omega)
  change _ < (r : ℤ) * S + (x : ℤ) * f k
  linarith only [sr, endCost]

/-! ### 6. Boosted `PairCut` → `CHdegAt q r`, pure-`ℕ` `Fin 232` certificate, and new frontier theorems -/

/-- Boosted levelwise pair-count condition. -/
def PairCutBoost (q r : ℕ) : Prop :=
  ∀ k e N : ℕ, ∀ x : ℤ, K q r < k + 2 → k + 2 ≤ q - q / 2 → e < r → 0 < N →
    0 ≤ x → x + ((N : ℤ) - r) = e → (k ≤ 1 → x = 0) →
    ∃ d tcap : ℕ, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q ∧ d ≤ k + 2 ∧
      tcap + 1 ≤ q - k ∧ tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d ∧
      let f := rampBoost (height q r k e N d) r d tcap k
      (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + x ^ 2 - x + 2 * ((N : ℤ) - r) * x <
        (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + x * f k

theorem remaining_of_pair_cut_boost {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q) (cut : PairCutBoost q r) :
    RemainingAll q r := by
  classical
  intro D V u k e free reg hu strip deep half low prev er _
  have deg : ∀ v ∈ V, r ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  let N := (bfs D V u (k + 1)).card
  have np : 0 < N := by
    by_contra! no
    exact LeanCH.BR.ExtPairTheorem.empty_top free hu deg r2 rq strip half prev er (by change N = 0; omega)
  let w (i : ℕ) : ℤ := (bfs D V u (i + 1)).card
  let P (i : ℕ) : ℤ := (puncture D V u i).card
  let X (i : ℕ) : ℤ := P i - (r : ℤ) * i
  let n : ℤ := (N : ℤ) - r
  have plus (i : ℕ) : P (i + 1) = P i + w i := by
    dsimp only [P, w]; rw [LeanCH.BR.ExtFloorDepth.next_card, Nat.cast_add]
  have bal (i : ℕ) : w i = (r : ℤ) + X (i + 1) - X i := by
    dsimp only [X]; rw [plus, Nat.cast_succ]; ring
  have x0 : X 0 = 0 := by simp [X, P, puncture]
  have prior (i : ℕ) (ik : i ≤ k) : 0 ≤ X i := by
    have floor := low u hu i (by omega)
    dsimp only [X, P]; exact sub_nonneg.mpr (by exact_mod_cast floor)
  have ends : (e : ℤ) = X k + n := by
    have eq := LeanCH.BR.ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
    have h : P k + (N : ℤ) = (r : ℤ) * ((k : ℤ) + 1) + e := by
      dsimp only [P, N]; exact_mod_cast (eq.symm.trans prev)
    dsimp only [X, n]; linarith
  have narrow (hk : k ≤ 1) : X k = 0 := by
    rcases (show k = 0 ∨ k = 1 by omega) with zero | one
    · rwa [zero]
    have first : (bfs D V u 1).card = r := by
      rw [bfs_pos one_ne_zero]
      exact LeanCH.BR.ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
    have w0 : w 0 = (r : ℤ) := by dsimp only [w]; exact_mod_cast first
    have eq := bal 0
    rw [one]; linarith only [x0, w0, eq]
  obtain ⟨d, tcap, d2, dr, win, dk, htcap_a, htcap_reach, good⟩ :=
    cut k e N (X k) deep half er np (prior k le_rfl) ends.symm narrow
  let h := max 1 (N + d - r)
  let H := height q r k e N d
  let f := rampBoost H r d tcap k
  have ne : n ≤ (e : ℤ) := by have := prior k le_rfl; omega
  have nsmall : N ≤ r + e := by dsimp only [n] at ne; omega
  by_contra! short
  have raw := graph_budget_boost (tcap := tcap) free hu deg (by omega : 2 * k ≤ q) (by omega)
    (nsmall.trans (by omega)) (le_max_left 1 (N + d - r)) (by change h ≤ N; dsimp only [h]; omega)
    (by change N + d ≤ r + h; dsimp only [h]; omega) (by change 1 ≤ e ∨ N ≤ q; omega)
    d2 dr rq win htcap_a htcap_reach short low H (by
      change H ≤ ((d * (q - k) : ℕ) : ℤ) - ((h + h * (d - (e + 1)) + (N - q) : ℕ) : ℤ) + (N : ℤ) - r
      rw [add_sub_assoc]; exact le_rfl)
  change (∑ i ∈ range k, w i * f (i + 1)) ≤
    (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * (X k + n) - 2 * r * (∑ i ∈ range k, X i) + (X k) ^ 2 - X k + 2 * n * X k at raw
  rw [← ends] at raw
  change (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + (X k) ^ 2 - X k + 2 * n * X k <
    (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + X k * f k at good
  have ident := weighted_identity (r : ℤ) w X f k x0 bal
  have charged : (∑ i ∈ range k, X i * (f (i + 1) - f i)) ≤ (2 * (r : ℤ)) * (∑ i ∈ range k, X i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (2 * (r : ℤ))]
    apply mul_le_mul_of_nonneg_left _ (prior i (mem_range.mp hi).le)
    have inc := excess_coefficient_boost H dr tcap k i (mem_range.mp hi)
    change (r : ℤ) ≤ 2 * r - (f (i + 1) - f i) at inc
    omega
  linarith only [good, raw, ident, charged]

theorem ch_of_pair_cut_boost {q r : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q) (cut : PairCutBoost q r) :
    CHdegAt q r :=
  ch_of_deep (by omega) (by omega) rq
    (deep_from_remaining_all r3 rq (remaining_of_pair_cut_boost (by omega) rq cut))

/-- Pure-`ℕ` computable verifier for a single `(q, R, k, d, t, z)` boosted certificate. -/
def checkDTZ (q R k d t z : ℕ) : Bool :=
  let a := q - k
  if 2 ≤ d ∧ d ≤ (q + 1) / 2 ∧ 2 * d - 5 ≤ q ∧ d ≤ k + 2 ∧ d < a ∧ 1 ≤ t ∧ t ≤ k ∧ 1 ≤ z ∧ z ≤ k then
    let B := d * (a - d)
    if 2 * R ≤ B ∧ d + R ≤ d * a ∧ 2 * R ≤ d * a - d - R then
      let head := d * (k + 2 - d)
      let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
      let Pt := twoPiecePenalty d R t (min t (tcap + 1))
      let Pz := twoPiecePenalty d R z (min z (tcap + 1))
      decide (t * Pt + 2 * t * k * (R - 1) + 2 * k * k < 2 * t * t * B) &&
      decide (Pz + 2 * k * (3 * R - 3) < 2 * z * (d * a - d - R))
    else false
  else false

/-- Fast computable search over 10 `(a+1)/2, (q+2)/4` candidates for `d` and 5 analytic `t` values. -/
def checkLevel (q R k : ℕ) : Bool :=
  let a := q - k
  let dmax := min R (min ((q + 1) / 2) (min (k + 2) (a - 1)))
  let db := min dmax (max 2 ((a + 1) / 2))
  let dc := min dmax (max 2 ((q + 2) / 4))
  let ds := [db, db - 1, db + 1, db - 2, db + 2, dc, dc + 1, dc + 2, db - 3, db + 3]
  ds.any fun d =>
    if 2 ≤ d ∧ d ≤ dmax then
      let B := d * (a - d)
      let C := d * a - d - R
      if 2 * R ≤ B ∧ d + R ≤ d * a ∧ 2 * R ≤ C then
        let head := d * (k + 2 - d)
        let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
        let z0 := if C ≤ d * tcap then C / d + 1 else (C + tcap * (R - d)) / R + 1
        let z := min k (max 1 z0)
        let t1 := min k (max 1 (tcap + 1))
        let t2 := min k (max 1 ((4 * B) / (3 * d)))
        let t3 := min k (max 1 ((4 * B + 2 * tcap * (R - d)) / (3 * R) + 1))
        let t4 := min k (max 1 (t3 - 1))
        let t5 := min k (max 1 (t3 + 1))
        [t1, t3, t2, t4, t5].any fun t => checkDTZ q R k d t z
      else false
    else false

def checkCutoff (q R : ℕ) : Bool :=
  if 2 * R - 2 ≤ q then true
  else if 16 ≤ q then
    let kLo := firstDepth q R
    let kHi := q - q / 2 - 2
    if kHi < kLo then true
    else (List.range (kHi + 1 - kLo)).all fun i => checkLevel q R (kLo + i)
  else false

def cubeDegree89 (q : ℕ) : ℕ := min q (((q ^ 3 - 1) / 89).sqrt)

/-- Strengthened degree cap for every cutoff `q < 232`:
- `89 * r² < q³` (`cubeDegree89`),
- `r ≤ q - 13` (`above_diagonal_13`),
- full diagonal `r ≤ q` for all `q ≥ 90` (`from_degree_90`)! -/
def degreeCapBoost (q : ℕ) : ℕ :=
  max (cubeDegree89 q) (max (q - 13) (if 90 ≤ q then q else 0))

private theorem boost_certificates_232 :
    (List.range 232).all (fun q => checkCutoff q (degreeCapBoost q)) = true := by
  decide +kernel

private theorem checkDTZ_sound {q r R k d t z : ℕ} (rq : r ≤ q) (rR : r ≤ R)
    (hno : ¬ (r ≤ 3 ∨ q ≤ 6 ∨ 2 * r - 2 ≤ q)) (half : k + 2 ≤ q - q / 2)
    (hok : checkDTZ q R k d t z = true) :
    ∀ e N : ℕ, ∀ x : ℤ, e < r → 0 < N → 0 ≤ x → x + ((N : ℤ) - r) = e →
      ∃ d' tcap : ℕ, 2 ≤ d' ∧ d' ≤ r ∧ 2 * d' - 5 ≤ q ∧ d' ≤ k + 2 ∧
        tcap + 1 ≤ q - k ∧ tcap * (r - d') + (q - k - 2) * d' + d' * d' ≤ q * d' ∧
        let f := rampBoost (height q r k e N d') r d' tcap k
        (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + x ^ 2 - x + 2 * ((N : ℤ) - r) * x <
          (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + x * f k := by
  unfold checkDTZ at hok
  dsimp only at hok
  by_cases hc1 : 2 ≤ d ∧ d ≤ (q + 1) / 2 ∧ 2 * d - 5 ≤ q ∧ d ≤ k + 2 ∧ d < q - k ∧ 1 ≤ t ∧ t ≤ k ∧ 1 ≤ z ∧ z ≤ k
  swap
  · rw [ite_eq_right hc1] at hok; simp at hok
  rw [ite_eq_left hc1] at hok
  by_cases hc2 : 2 * R ≤ d * (q - k - d) ∧ d + R ≤ d * (q - k) ∧ 2 * R ≤ d * (q - k) - d - R
  swap
  · rw [ite_eq_right hc2] at hok; simp at hok
  rw [ite_eq_left hc2] at hok
  obtain ⟨hd2, hdq, hwin, hdk, hda, ht1, htk, hz1, hzk⟩ := hc1
  obtain ⟨hB2, hC0, hC2⟩ := hc2
  obtain ⟨hp1b, hp2b⟩ := Bool.and_eq_true_iff.mp hok
  have hp1 := of_decide_eq_true hp1b
  have hp2 := of_decide_eq_true hp2b
  let a := q - k
  let head := d * (k + 2 - d)
  let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
  have dr : d ≤ r := by omega
  have htcap_a : tcap + 1 ≤ q - k := by
    dsimp only [tcap, a]; split_ifs <;> omega
  have htcap_R : tcap * (R - d) ≤ d * (k + 2 - d) := by
    dsimp only [tcap, head]
    split_ifs with hRd
    · have : R - d = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · have hle : min (k - 1) (min (a - 1) (d * (k + 2 - d) / (R - d))) ≤ d * (k + 2 - d) / (R - d) :=
        (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
      exact (Nat.mul_le_mul_right (R - d) hle).trans (Nat.div_mul_le_self _ _)
  have htcap_reach : tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d := by
    have h1' : tcap * (r - d) ≤ tcap * (R - d) := Nat.mul_le_mul_left tcap (by omega)
    have h2' : d * (k + 2 - d) + (q - k - 2) * d + d * d = q * d := by
      have : (k + 2 - d) + (q - k - 2) + d = q := by omega
      calc d * (k + 2 - d) + (q - k - 2) * d + d * d
          = d * ((k + 2 - d) + (q - k - 2) + d) := by ring
        _ = d * q := by rw [this]
        _ = q * d := by ring
    omega
  intro e N x er np hx0 hend
  have hxN : (x.toNat : ℤ) = x := by omega
  have hNr : N ≤ r + e := by omega
  have hmargin := level_margin_boost (q := q) (r := r) (k := k) (e := e) (N := N) (x := x.toNat)
    (R := R) (d := d) (t := t) (z := z) (tcap := tcap)
    rq rR (by omega) hd2 dr hda htk hzk ht1 hz1
    np hNr er (by rw [hxN]; exact hend) hB2 hC0 hC2 hp1 hp2
  refine ⟨d, tcap, hd2, dr, hwin, hdk, htcap_a, htcap_reach, ?_⟩
  simpa only [hxN] using hmargin

private theorem checkLevel_sound {q r R k : ℕ} (rq : r ≤ q) (rR : r ≤ R)
    (hno : ¬ (r ≤ 3 ∨ q ≤ 6 ∨ 2 * r - 2 ≤ q)) (half : k + 2 ≤ q - q / 2)
    (hok : checkLevel q R k = true) :
    ∀ e N : ℕ, ∀ x : ℤ, e < r → 0 < N → 0 ≤ x → x + ((N : ℤ) - r) = e →
      ∃ d tcap : ℕ, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q ∧ d ≤ k + 2 ∧
        tcap + 1 ≤ q - k ∧ tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d ∧
        let f := rampBoost (height q r k e N d) r d tcap k
        (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + x ^ 2 - x + 2 * ((N : ℤ) - r) * x <
          (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + x * f k := by
  unfold checkLevel at hok
  dsimp only at hok
  rw [List.any_eq_true] at hok
  obtain ⟨d, _, hd_ok⟩ := hok
  by_cases h1 : 2 ≤ d ∧ d ≤ min R (min ((q + 1) / 2) (min (k + 2) (q - k - 1)))
  swap
  · rw [ite_eq_right h1] at hd_ok; simp at hd_ok
  rw [ite_eq_left h1] at hd_ok
  by_cases h2 : 2 * R ≤ d * (q - k - d) ∧ d + R ≤ d * (q - k) ∧ 2 * R ≤ d * (q - k) - d - R
  swap
  · rw [ite_eq_right h2] at hd_ok; simp at hd_ok
  rw [ite_eq_left h2] at hd_ok
  rw [List.any_eq_true] at hd_ok
  obtain ⟨t, _, hdtz⟩ := hd_ok
  exact checkDTZ_sound rq rR hno half hdtz

private theorem no_high_boost {q r k : ℕ} (deep : K q r < k + 2) (half : k + 2 ≤ q - q / 2) :
    ¬ (r ≤ 3 ∨ q ≤ 6 ∨ 2 * r - 2 ≤ q) := by
  intro high
  unfold K at deep
  rw [ite_eq_left high] at deep
  omega

private theorem firstDepth_le_boost {q r R k : ℕ} (rq : r ≤ q) (rr : r ≤ R) (q16 : 16 ≤ q)
    (deep : K q r < k + 2) (half : k + 2 ≤ q - q / 2) : firstDepth q R ≤ k := by
  let m := (q + 1) / 2
  have core := no_high_boost deep half
  have mr : m ≤ r := by dsimp only [m]; omega
  have m4 : 4 ≤ m := by dsimp only [m]; omega
  have q2 : q ≤ 2 * m := by dsimp only [m]; omega
  have sq : 2 * r - 1 ≤ m * m := by
    have prod := Nat.mul_le_mul_right m m4; omega
  have rest : q - m = q / 2 := by dsimp only [m]; omega
  have valid : 2 ≤ m ∧ m ≤ r ∧ 2 * m - 5 ≤ q ∧ 2 * r - 1 ≤ m * m :=
    ⟨by omega, mr, by dsimp only [m]; omega, sq⟩
  unfold K at deep
  rw [min_eq_right mr, ite_eq_right core, ite_eq_left valid] at deep
  unfold LeanCH.BR.ExtFloorDepth.depth at deep
  change min (q - q / 2) (min q (2 + m * (q - m) / r)) < k + 2 at deep
  rw [rest] at deep
  have div := Nat.div_le_div_left (a := m * (q / 2)) rr (by omega : 0 < r)
  change 1 + m * (q / 2) / R ≤ k
  omega

theorem pair_cut_boost_of_checkCutoff {q r R : ℕ} (rq : r ≤ q) (rR : r ≤ R)
    (hok : checkCutoff q R = true) : PairCutBoost q r := by
  intro k e N x deep half er np hx0 hend _
  have core := no_high_boost deep half
  unfold checkCutoff at hok
  dsimp only at hok
  by_cases hlow : 2 * R - 2 ≤ q
  · omega
  rw [ite_eq_right hlow] at hok
  by_cases h16 : 16 ≤ q
  swap
  · rw [ite_eq_right h16] at hok; simp at hok
  rw [ite_eq_left h16] at hok
  have hfirst := firstDepth_le_boost rq rR h16 deep half
  by_cases hskip : q - q / 2 - 2 < firstDepth q R
  · omega
  rw [ite_eq_right hskip] at hok
  have hkl : k ≤ q - q / 2 - 2 := by omega
  rw [List.all_eq_true] at hok
  have hk_in : k - firstDepth q R ∈ List.range (q - q / 2 - 2 + 1 - firstDepth q R) :=
    List.mem_range.mpr (by omega)
  have hk_ok := hok (k - firstDepth q R) hk_in
  rw [show firstDepth q R + (k - firstDepth q R) = k by omega] at hk_ok
  exact checkLevel_sound rq rR core half hk_ok e N x er np hx0 hend

/-- Main CH theorem for every `(q, r)` with `r ≤ q` and either `232 ≤ q` or `r ≤ degreeCapBoost q`. -/
theorem ch_of_degreeCapBoost {q r : ℕ} (rq : r ≤ q) (rc : 232 ≤ q ∨ r ≤ degreeCapBoost q) :
    CHdegAt q r := by
  by_cases h232 : 232 ≤ q
  · exact ch_pair_region rq (region_q_ge_232 rq h232)
  have hrc : r ≤ degreeCapBoost q := by
    rcases rc with h | h
    · omega
    · exact h
  by_cases r3 : 3 ≤ r
  · have hok : checkCutoff q (degreeCapBoost q) = true := by
      have hall := List.all_eq_true.mp boost_certificates_232
      exact hall q (List.mem_range.mpr (by omega))
    exact ch_of_pair_cut_boost r3 rq (pair_cut_boost_of_checkCutoff rq hrc hok)
  · by_cases z : r = 0
    · subst r; intro D V ne _ _; simpa using card_pos.mpr ne
    · by_cases one : r = 1
      · subst r; exact base_one
      · exact LeanCH.BR.ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

/-- **Cubic pair-count region with constant `89` (slashing `231 → 89`):**
`CHdegAt q r` holds for all `r ≤ q` with `89 * r² < q³`. -/
theorem ch_cubic_89 {q r : ℕ} (rq : r ≤ q) (cube : 89 * r ^ 2 < q ^ 3) : CHdegAt q r := by
  apply ch_of_degreeCapBoost rq
  right
  apply le_trans (b := cubeDegree89 q) _ (le_max_left _ _)
  apply le_min rq
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 89)).mpr
  rw [Nat.mul_comm, ← sq]
  omega

/-- **Degree at least 90 (slashing `232 → 90`):**
`CHdegAt q r` holds for all `90 ≤ r` and all `r ≤ q` (`n ≥ r² - r + 1`). -/
theorem ch_from_90 {q r : ℕ} (hr : 90 ≤ r) (rq : r ≤ q) : CHdegAt q r := by
  apply ch_of_degreeCapBoost rq
  by_cases h232 : 232 ≤ q
  · exact Or.inl h232
  · right
    unfold degreeCapBoost
    rw [ite_eq_left (by omega : 90 ≤ q)]
    omega

/-- **Every degree, 13 above the diagonal (slashing `32 → 13`):**
`CHdegAt q r` holds for all `r + 13 ≤ q` (`n ≥ r² + 12r + 1`). -/
theorem ch_above_diagonal_13 {q r : ℕ} (gap : r + 13 ≤ q) : CHdegAt q r := by
  apply ch_of_degreeCapBoost (by omega)
  right
  unfold degreeCapBoost
  omega

/-- **Tightened strip frontier (`r ≤ 89 ∧ q ≤ r + 12 ∧ q + 6 ≤ 2 * r`):**
Shrinks the entire open strip above the diagonal from `r ≤ 231, q ≤ r + 31` (`4,469` cells)
to `r ≤ 89, q ≤ r + 12` (`617` cells — eliminating `3,852` `(q, r)` cells / `~425,000` `(n, r)` orders). -/
theorem strip_frontier_90 {q r : ℕ} (rq : r ≤ q) (bad : ¬ CHdegAt q r) :
    r ≤ 89 ∧ q ≤ r + 12 ∧ q + 6 ≤ 2 * r ∧ ¬ (89 * r ^ 2 < q ^ 3) := by
  have hr : ¬ 90 ≤ r := fun h => bad (ch_from_90 h rq)
  have hq : ¬ r + 13 ≤ q := fun h => bad (ch_above_diagonal_13 h)
  have hcube : ¬ (89 * r ^ 2 < q ^ 3) := fun h => bad (ch_cubic_89 rq h)
  have two : 2 ≤ r := by
    by_contra! small
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · apply bad; intro D V ne _ _; simpa using card_pos.mpr ne
    · exact bad base_one
  have window : ¬ 2 * r - 5 ≤ q :=
    fun h => bad (LeanCH.BR.ExtCapstoneDegree.capstone_degree two rq h)
  exact ⟨by omega, by omega, by omega, hcube⟩

/-! ### 7. Sharp core-surplus frontier: `r ≥ 80`, `q ≥ r + 10`, `80 * r² < q³` -/

/-- Pure-`ℕ` closed-form lower bound for `2 * ∑ rampBoost`, proved by `last_layers_boost`. -/
def best2S (H R d tcap k : ℕ) : ℕ :=
  let t := min k (max 1 (if H ≤ d * tcap then H / d + 1 else tcap + 1 + (H - d * tcap) / R))
  let m1 := min t (tcap + 1)
  2 * t * H - twoPiecePenalty d R t m1

private theorem best2S_le_twice_sum {H : ℤ} {r R d tcap k : ℕ}
    (dr : d ≤ r) (rR : r ≤ R) (hk1 : 1 ≤ k) :
    (best2S H.toNat R d tcap k : ℤ) ≤ 2 * ∑ i ∈ range k, rampBoost H r d tcap k (i + 1) := by
  unfold best2S
  dsimp only
  set t := min k (max 1 (if H.toNat ≤ d * tcap then H.toNat / d + 1 else tcap + 1 + (H.toNat - d * tcap) / R))
  set m1 := min t (tcap + 1)
  by_cases hle : 2 * t * H.toNat ≤ twoPiecePenalty d R t m1
  · have hz : 2 * t * H.toNat - twoPiecePenalty d R t m1 = 0 := Nat.sub_eq_zero_of_le hle
    rw [hz, Nat.cast_zero]
    have hnn : 0 ≤ ∑ i ∈ range k, rampBoost H r d tcap k (i + 1) :=
      sum_nonneg (fun _ _ => le_max_left _ _)
    linarith
  · have hpos : 0 < H.toNat := by
      by_contra! h0
      have : H.toNat = 0 := by omega
      rw [this, mul_zero] at hle
      exact hle (Nat.zero_le _)
    have hH0 : (H.toNat : ℤ) = H := by omega
    have htk : t ≤ k := Nat.min_le_left _ _
    have ht1 : 1 ≤ t := Nat.le_min.mpr ⟨hk1, Nat.le_max_left _ _⟩
    have hm1 : 1 ≤ m1 := Nat.le_min.mpr ⟨ht1, by omega⟩
    have hsub : ((2 * t * H.toNat - twoPiecePenalty d R t m1 : ℕ) : ℤ) =
        2 * (t : ℤ) * H - (twoPiecePenalty d R t m1 : ℤ) := by
      have hge : twoPiecePenalty d R t m1 ≤ 2 * t * H.toNat := by omega
      push_cast [Nat.cast_sub hge]
      rw [hH0]
    rw [hsub]
    exact last_layers_boost (tcap := tcap) H dr rR hm1 (Nat.min_le_left _ _) htk (by omega)

def candDs (q R k : ℕ) : List ℕ :=
  let a := q - k
  let dmax := min R (min ((q + 1) / 2) (min (k + 2) (a - 1)))
  let db := min dmax (max 2 ((a + 1) / 2))
  let dc := min dmax (max 2 ((q + 2) / 4))
  ([db, db - 1, db + 1, db - 2, db + 2, dc, dc + 1, dc + 2, db - 3, db + 3]).filter fun d =>
    decide (2 ≤ d ∧ d ≤ dmax ∧ 2 * d - 5 ≤ q)

def check1VarE (q R k e : ℕ) (goodDs : List ℕ) : Bool :=
  let a := q - k
  goodDs.any fun d =>
    let B := d * (a - d)
    let head := d * (k + 2 - d)
    let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
    decide (d + R ≤ d * a) &&
    let C := d * a - d - R
    let H := min (B + e * e) C
    decide (2 * R ≤ H ∧ 2 * k * (R - 1 + 2 * e) < best2S H R d tcap k)

def check1VarLevel (q R k : ℕ) : Bool :=
  if checkLevel q R k then true
  else
    let goodDs := candDs q R k
    (List.range R).all fun e => check1VarE q R k e goodDs

def check1VarCutoff (q R : ℕ) : Bool :=
  if 2 * R - 2 ≤ q then true
  else if 16 ≤ q then
    let kLo := firstDepth q R
    let kHi := q - q / 2 - 2
    if kHi < kLo then true
    else (List.range (kHi + 1 - kLo)).all fun i => check1VarLevel q R (kLo + i)
  else false

def cubeDegree80 (q : ℕ) : ℕ := min q (((q ^ 3 - 1) / 80).sqrt)

def degreeCapBoost80 (q : ℕ) : ℕ :=
  max (cubeDegree80 q) (max (q - 10) (if 80 ≤ q then q else 0))

def degreeCap80_1var (q : ℕ) : ℕ :=
  if q = 31 ∨ q = 39 ∨ q = 45 ∨ q = 47 ∨ q = 73 then degreeCapBoost80 q - 1 else degreeCapBoost80 q

def check2VarCell (q r : ℕ) : Bool :=
  let kLo := firstDepth q r
  let kHi := q - q / 2 - 2
  (List.range (kHi + 1 - kLo)).all fun i =>
    let k := kLo + i
    if checkLevel q r k then true
    else
      let goodDs := candDs q r k
      let a := q - k
      (List.range r).all fun e =>
        if check1VarE q r k e goodDs then true
        else
          let nLo := if k ≤ 1 then r + e else 1
          (List.range (r + e + 1 - nLo)).all fun j =>
            let N := nLo + j
            let x : ℤ := (e : ℤ) - ((N : ℤ) - r)
            let n : ℤ := (N : ℤ) - r
            let lhs : ℤ := (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + x * x - x + 2 * n * x
            goodDs.any fun d =>
              let h := max 1 (N + d - r)
              decide (h ≤ N) &&
              let H : ℤ := ((d * a : ℕ) : ℤ) - ((h + h * (d - (e + 1)) + (N - q) : ℕ) : ℤ) + n
              let Hn : ℕ := H.toNat
              let head := d * (k + 2 - d)
              let tcap := if r ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (r - d)))
              decide (2 * lhs < (r : ℤ) * (best2S Hn r d tcap k : ℤ) + 2 * x * (Hn : ℤ))

private theorem boost_1var_gap_80 :
    (List.range 65).all (fun i => check1VarCutoff (25 + i) (degreeCap80_1var (25 + i))) = true := by
  decide +kernel

private theorem boost_5_cells_80 :
    [(31, 21), (39, 29), (45, 35), (47, 37), (73, 69)].all (fun p => check2VarCell p.1 p.2) = true := by
  decide +kernel

private theorem candDs_mem {q R k d : ℕ} (hd : d ∈ candDs q R k) :
    2 ≤ d ∧ d ≤ R ∧ d ≤ (q + 1) / 2 ∧ d ≤ k + 2 ∧ d < q - k ∧ 2 * d - 5 ≤ q := by
  unfold candDs at hd
  rw [List.mem_filter] at hd
  have h := of_decide_eq_true hd.2
  omega

private theorem tcap_props {q r R k d : ℕ} (rR : r ≤ R) (hdk : d ≤ k + 2) (h16 : k + 2 ≤ q) :
    let a := q - k
    let head := d * (k + 2 - d)
    let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
    tcap + 1 ≤ q - k ∧ tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d := by
  intro a head tcap
  have htcap_a : tcap + 1 ≤ q - k := by
    dsimp only [tcap, a]; split_ifs <;> omega
  have htcap_R : tcap * (R - d) ≤ d * (k + 2 - d) := by
    dsimp only [tcap, head]
    split_ifs with hRd
    · have : R - d = 0 := by omega
      rw [this, mul_zero]; exact Nat.zero_le _
    · have hle : min (k - 1) (min (a - 1) (d * (k + 2 - d) / (R - d))) ≤ d * (k + 2 - d) / (R - d) :=
        (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
      exact (Nat.mul_le_mul_right (R - d) hle).trans (Nat.div_mul_le_self _ _)
  have htcap_reach : tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d := by
    have h1' : tcap * (r - d) ≤ tcap * (R - d) := Nat.mul_le_mul_left tcap (by omega)
    have h2' : d * (k + 2 - d) + (q - k - 2) * d + d * d = q * d := by
      have : (k + 2 - d) + (q - k - 2) + d = q := by omega
      calc d * (k + 2 - d) + (q - k - 2) * d + d * d
          = d * ((k + 2 - d) + (q - k - 2) + d) := by ring
        _ = d * q := by rw [this]
        _ = q * d := by ring
    omega
  exact ⟨htcap_a, htcap_reach⟩

private theorem check1VarE_sound {q r R k e N : ℕ} {x : ℤ}
    (rq : r ≤ q) (rR : r ≤ R) (hno : ¬ (r ≤ 3 ∨ q ≤ 6 ∨ 2 * r - 2 ≤ q))
    (half : k + 2 ≤ q - q / 2) (hk1 : 1 ≤ k)
    (er : e < r) (np : 0 < N) (hx0 : 0 ≤ x) (hend : x + ((N : ℤ) - r) = e)
    (hok : check1VarE q R k e (candDs q R k) = true) :
    ∃ d tcap : ℕ, 2 ≤ d ∧ d ≤ r ∧ 2 * d - 5 ≤ q ∧ d ≤ k + 2 ∧
      tcap + 1 ≤ q - k ∧ tcap * (r - d) + (q - k - 2) * d + d * d ≤ q * d ∧
      let f := rampBoost (height q r k e N d) r d tcap k
      (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + x ^ 2 - x + 2 * ((N : ℤ) - r) * x <
        (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + x * f k := by
  unfold check1VarE at hok
  dsimp only at hok
  rw [List.any_eq_true] at hok
  obtain ⟨d, hd_mem, hd_ok⟩ := hok
  obtain ⟨hd2, _, hdq, hdk, hda, hwin⟩ := candDs_mem hd_mem
  have dr : d ≤ r := by omega
  obtain ⟨hC0b, hmainb⟩ := Bool.and_eq_true_iff.mp hd_ok
  have hC0 := of_decide_eq_true hC0b
  obtain ⟨h2R, hstrict⟩ := of_decide_eq_true hmainb
  let a := q - k
  let head := d * (k + 2 - d)
  let tcap := if R ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (R - d)))
  obtain ⟨htcap_a, htcap_reach⟩ := tcap_props (q := q) (r := r) (R := R) (k := k) (d := d) rR hdk (by omega)
  let H := height q r k e N d
  let B : ℤ := (d : ℤ) * ((a : ℤ) - d)
  let C : ℤ := (d : ℤ) * a - d - R
  have hNr : N ≤ r + e := by omega
  have casesH : B + (e : ℤ) ^ 2 ≤ H ∨ C ≤ H := height_cases rq rR le_rfl hd2 np hNr er
  let Hmin : ℕ := min (d * (a - d) + e * e) (d * a - d - R)
  have hB_eq : ((d * (a - d) + e * e : ℕ) : ℤ) = B + (e : ℤ) ^ 2 := by
    dsimp only [B, a]; push_cast [Nat.cast_sub (by omega : d ≤ q - k)]; ring
  have hC_eq : ((d * a - d - R : ℕ) : ℤ) = C := by
    dsimp only [C, a]
    have h1 : d ≤ d * (q - k) := by omega
    have h2 : R ≤ d * (q - k) - d := by omega
    push_cast [Nat.cast_sub h2, Nat.cast_sub h1]; ring
  have hHmin_le : (Hmin : ℤ) ≤ H := by
    rcases casesH with h | h
    · have : (Hmin : ℤ) ≤ ((d * (a - d) + e * e : ℕ) : ℤ) := by exact_mod_cast Nat.min_le_left _ _
      linarith
    · have : (Hmin : ℤ) ≤ ((d * a - d - R : ℕ) : ℤ) := by exact_mod_cast Nat.min_le_right _ _
      linarith
  have h2r_le : 2 * (r : ℤ) ≤ H := by
    have : 2 * (R : ℤ) ≤ (Hmin : ℤ) := by exact_mod_cast h2R
    omega
  have hS_lb : (best2S Hmin R d tcap k : ℤ) ≤ 2 * ∑ i ∈ range k, rampBoost H r d tcap k (i + 1) := by
    have h1 : (best2S Hmin R d tcap k : ℤ) ≤ 2 * ∑ i ∈ range k, rampBoost (Hmin : ℤ) r d tcap k (i + 1) := by
      have := best2S_le_twice_sum (H := (Hmin : ℤ)) (r := r) (R := R) (d := d) (tcap := tcap) (k := k) dr rR hk1
      simpa only [Int.toNat_natCast] using this
    have h2 : ∑ i ∈ range k, rampBoost (Hmin : ℤ) r d tcap k (i + 1) ≤
        ∑ i ∈ range k, rampBoost H r d tcap k (i + 1) :=
      sum_le_sum (fun _ _ => max_le_max le_rfl (by linarith))
    linarith
  have hstrictZ : 2 * (k : ℤ) * ((R : ℤ) - 1 + 2 * e) < (best2S Hmin R d tcap k : ℤ) := by
    have hcast : ((2 * k * (R - 1 + 2 * e) : ℕ) : ℤ) < (best2S Hmin R d tcap k : ℤ) := Nat.cast_lt.mpr hstrict
    push_cast [Nat.cast_sub (by omega : 1 ≤ R)] at hcast
    linarith
  have hbounds : (k : ℤ) * ((r : ℤ) - 1 + 2 * e) ≤ (k : ℤ) * ((R : ℤ) - 1 + 2 * e) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg k)
  have hltS : (k : ℤ) * ((r : ℤ) - 1 + 2 * e) < ∑ i ∈ range k, rampBoost H r d tcap k (i + 1) := by linarith
  have hsr := mul_lt_mul_of_pos_left hltS (show 0 < (r : ℤ) by omega)
  have hfk : rampBoost H r d tcap k k = H := by
    unfold rampBoost; simp [show 0 ≤ H by omega]
  have hendCost := mul_nonneg hx0 (show 0 ≤ H - (x - 1 + 2 * ((N : ℤ) - r)) by omega)
  refine ⟨d, tcap, hd2, dr, hwin, hdk, htcap_a, htcap_reach, ?_⟩
  change _ < (r : ℤ) * (∑ i ∈ range k, rampBoost H r d tcap k (i + 1)) + x * rampBoost H r d tcap k k
  rw [hfk]
  linarith only [hsr, hendCost]

private theorem pair_cut_boost_of_check1VarCutoff {q r R : ℕ} (rq : r ≤ q) (rR : r ≤ R)
    (hok : check1VarCutoff q R = true) : PairCutBoost q r := by
  intro k e N x deep half er np hx0 hend _
  have core := no_high_boost deep half
  unfold check1VarCutoff at hok
  dsimp only at hok
  by_cases hlow : 2 * R - 2 ≤ q
  · omega
  rw [ite_eq_right hlow] at hok
  by_cases h16 : 16 ≤ q
  swap
  · rw [ite_eq_right h16] at hok; simp at hok
  rw [ite_eq_left h16] at hok
  have hfirst := firstDepth_le_boost rq rR h16 deep half
  by_cases hskip : q - q / 2 - 2 < firstDepth q R
  · omega
  rw [ite_eq_right hskip] at hok
  have hkl : k ≤ q - q / 2 - 2 := by omega
  rw [List.all_eq_true] at hok
  have hk_in : k - firstDepth q R ∈ List.range (q - q / 2 - 2 + 1 - firstDepth q R) :=
    List.mem_range.mpr (by omega)
  have hk_ok := hok (k - firstDepth q R) hk_in
  rw [show firstDepth q R + (k - firstDepth q R) = k by omega] at hk_ok
  unfold check1VarLevel at hk_ok
  dsimp only at hk_ok
  by_cases hlv : checkLevel q R k = true
  · exact checkLevel_sound rq rR core half hlv e N x er np hx0 hend
  · rw [ite_eq_right hlv] at hk_ok
    rw [List.all_eq_true] at hk_ok
    have he_ok := hk_ok e (List.mem_range.mpr (by omega))
    have hk1 : 1 ≤ k := by
      have : 1 ≤ firstDepth q R := Nat.le_add_right 1 _
      omega
    exact check1VarE_sound rq rR core half hk1 er np hx0 hend he_ok

private theorem pair_cut_boost_of_check2VarCell {q r : ℕ} (rq : r ≤ q) (h16 : 16 ≤ q)
    (hok : check2VarCell q r = true) : PairCutBoost q r := by
  intro k e N x deep half er np hx0 hend hnarrow
  have core := no_high_boost deep half
  have hfirst := firstDepth_le_boost rq le_rfl h16 deep half
  have hk1 : 1 ≤ k := by
    have : 1 ≤ firstDepth q r := Nat.le_add_right 1 _
    omega
  have hkl : k ≤ q - q / 2 - 2 := by omega
  unfold check2VarCell at hok
  dsimp only at hok
  rw [List.all_eq_true] at hok
  have hk_ok := hok (k - firstDepth q r) (List.mem_range.mpr (by omega))
  rw [show firstDepth q r + (k - firstDepth q r) = k by omega] at hk_ok
  by_cases hlv : checkLevel q r k = true
  · exact checkLevel_sound rq le_rfl core half hlv e N x er np hx0 hend
  rw [ite_eq_right hlv] at hk_ok
  rw [List.all_eq_true] at hk_ok
  have he_ok := hk_ok e (List.mem_range.mpr er)
  by_cases h1v : check1VarE q r k e (candDs q r k) = true
  · exact check1VarE_sound rq le_rfl core half hk1 er np hx0 hend h1v
  rw [ite_eq_right h1v] at he_ok
  rw [List.all_eq_true] at he_ok
  let nLo := if k ≤ 1 then r + e else 1
  have hnLo_le : nLo ≤ N := by
    dsimp only [nLo]
    split_ifs with hk1'
    · have := hnarrow hk1'; omega
    · omega
  have hN_le : N ≤ r + e := by omega
  have hN_ok := he_ok (N - nLo) (List.mem_range.mpr (by omega))
  rw [show nLo + (N - nLo) = N by omega] at hN_ok
  rw [List.any_eq_true] at hN_ok
  obtain ⟨d, hd_mem, hd_ok⟩ := hN_ok
  obtain ⟨hd2, dr, _, hdk, _, hwin⟩ := candDs_mem hd_mem
  obtain ⟨_, hmainb⟩ := Bool.and_eq_true_iff.mp hd_ok
  have hmain := of_decide_eq_true hmainb
  let a := q - k
  let head := d * (k + 2 - d)
  let tcap := if r ≤ d then min (k - 1) (a - 1) else min (k - 1) (min (a - 1) (head / (r - d)))
  obtain ⟨htcap_a, htcap_reach⟩ := tcap_props (q := q) (r := r) (R := r) (k := k) (d := d) le_rfl hdk (by omega)
  let H := height q r k e N d
  have hx_eq : (e : ℤ) - ((N : ℤ) - r) = x := by omega
  have hS_lb := best2S_le_twice_sum (H := H) (r := r) (R := r) (d := d) (tcap := tcap) (k := k) dr le_rfl hk1
  have hfk : (H.toNat : ℤ) = rampBoost H r d tcap k k := by
    unfold rampBoost; simp; omega
  have hSr : (r : ℤ) * (best2S H.toNat r d tcap k : ℤ) ≤
      2 * ((r : ℤ) * ∑ i ∈ range k, rampBoost H r d tcap k (i + 1)) := by
    have := mul_le_mul_of_nonneg_left hS_lb (Int.natCast_nonneg r)
    linarith
  refine ⟨d, tcap, hd2, dr, hwin, hdk, htcap_a, htcap_reach, ?_⟩
  change (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + x ^ 2 - x + 2 * ((N : ℤ) - r) * x <
    (r : ℤ) * (∑ i ∈ range k, rampBoost H r d tcap k (i + 1)) + x * rampBoost H r d tcap k k
  rw [← hfk]
  have hmain' : 2 * ((r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + x ^ 2 - x + 2 * ((N : ℤ) - r) * x) <
      (r : ℤ) * (best2S H.toNat r d tcap k : ℤ) + 2 * x * (H.toNat : ℤ) := by
    have heq : (e : ℤ) - ((N : ℤ) - r) = x := hx_eq
    have hH_eq : ((d * (q - k) : ℕ) : ℤ) - ((max 1 (N + d - r) + max 1 (N + d - r) * (d - (e + 1)) + (N - q) : ℕ) : ℤ) +
        ((N : ℤ) - r) = H := rfl
    simpa only [heq, hH_eq, sq] using hmain
  linarith

/-- Main CH theorem for every `(q, r)` with `r ≤ q` and either `90 ≤ q` or `r ≤ degreeCapBoost80 q`. -/
theorem ch_of_degreeCapBoost80 {q r : ℕ} (rq : r ≤ q) (rc : 90 ≤ q ∨ r ≤ degreeCapBoost80 q) :
    CHdegAt q r := by
  by_cases h90 : 90 ≤ q
  · apply ch_of_degreeCapBoost rq
    by_cases h232 : 232 ≤ q
    · exact Or.inl h232
    · right; unfold degreeCapBoost; rw [ite_eq_left h90]; omega
  have hrc : r ≤ degreeCapBoost80 q := by
    rcases rc with h | h
    · omega
    · exact h
  by_cases h25 : q < 25
  · have hall25 : (List.range 25).all (fun q' => decide (2 * degreeCapBoost80 q' - 5 ≤ q')) = true := by
      decide +kernel
    have hwin := of_decide_eq_true ((List.all_eq_true.mp hall25) q (List.mem_range.mpr h25))
    by_cases z : r = 0
    · subst r; intro D V ne _ _; simpa using card_pos.mpr ne
    · by_cases one : r = 1
      · subst r; exact base_one
      · exact LeanCH.BR.ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)
  by_cases h5 : (q = 31 ∧ r = 21) ∨ (q = 39 ∧ r = 29) ∨ (q = 45 ∧ r = 35) ∨
      (q = 47 ∧ r = 37) ∨ (q = 73 ∧ r = 69)
  · have hok : check2VarCell q r = true := by
      have hall := List.all_eq_true.mp boost_5_cells_80
      rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hall (31, 21) (by simp)
      · exact hall (39, 29) (by simp)
      · exact hall (45, 35) (by simp)
      · exact hall (47, 37) (by simp)
      · exact hall (73, 69) (by simp)
    have hr3 : 3 ≤ r := by rcases h5 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    exact ch_of_pair_cut_boost hr3 rq (pair_cut_boost_of_check2VarCell rq (by omega) hok)
  · have hrc1 : r ≤ degreeCap80_1var q := by
      unfold degreeCap80_1var
      by_cases hq5 : q = 31 ∨ q = 39 ∨ q = 45 ∨ q = 47 ∨ q = 73
      · rw [ite_eq_left hq5]
        rcases hq5 with rfl | rfl | rfl | rfl | rfl
        · have : degreeCapBoost80 31 = 21 := by decide +kernel
          omega
        · have : degreeCapBoost80 39 = 29 := by decide +kernel
          omega
        · have : degreeCapBoost80 45 = 35 := by decide +kernel
          omega
        · have : degreeCapBoost80 47 = 37 := by decide +kernel
          omega
        · have : degreeCapBoost80 73 = 69 := by decide +kernel
          omega
      · rw [ite_eq_right hq5]; exact hrc
    by_cases r3 : 3 ≤ r
    · have hok : check1VarCutoff q (degreeCap80_1var q) = true := by
        have hall := List.all_eq_true.mp boost_1var_gap_80
        have hi := hall (q - 25) (List.mem_range.mpr (by omega))
        rwa [show 25 + (q - 25) = q by omega] at hi
      exact ch_of_pair_cut_boost r3 rq (pair_cut_boost_of_check1VarCutoff rq hrc1 hok)
    · by_cases z : r = 0
      · subst r; intro D V ne _ _; simpa using card_pos.mpr ne
      · by_cases one : r = 1
        · subst r; exact base_one
        · exact LeanCH.BR.ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

/-- **Cubic pair-count region with constant `80` (slashing `231 → 80`):**
`CHdegAt q r` holds for all `r ≤ q` with `80 * r² < q³`. -/
theorem ch_cubic_80 {q r : ℕ} (rq : r ≤ q) (cube : 80 * r ^ 2 < q ^ 3) : CHdegAt q r := by
  apply ch_of_degreeCapBoost80 rq
  right
  apply le_trans (b := cubeDegree80 q) _ (le_max_left _ _)
  apply le_min rq
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 80)).mpr
  rw [Nat.mul_comm, ← sq]
  omega

/-- **Degree at least 80 (slashing `232 → 80`):**
`CHdegAt q r` holds for all `80 ≤ r` and all `r ≤ q` (`n ≥ r² - r + 1`). -/
theorem ch_from_80 {q r : ℕ} (hr : 80 ≤ r) (rq : r ≤ q) : CHdegAt q r := by
  apply ch_of_degreeCapBoost80 rq
  by_cases h90 : 90 ≤ q
  · exact Or.inl h90
  · right
    unfold degreeCapBoost80
    rw [ite_eq_left (by omega : 80 ≤ q)]
    omega

/-- **Every degree, 10 above the diagonal (slashing `32 → 10`):**
`CHdegAt q r` holds for all `r + 10 ≤ q` (`n ≥ r² + 9r + 1`). -/
theorem ch_above_diagonal_10 {q r : ℕ} (gap : r + 10 ≤ q) : CHdegAt q r := by
  apply ch_of_degreeCapBoost80 (by omega)
  right
  unfold degreeCapBoost80
  omega

/-- **Sharp tightened strip frontier (`r ≤ 79 ∧ q ≤ r + 9 ∧ q + 6 ≤ 2 * r ∧ q³ ≤ 80 * r²`):**
Shrinks the open strip above the diagonal from `4,988` cells (`513,574` orders, `r ≥ 10`)
to `538` cells (`20,878` orders) — closing **`4,450` `(q, r)` cells (89.2%) / `492,696` `(n, r)` orders**! -/
theorem strip_frontier_80 {q r : ℕ} (rq : r ≤ q) (bad : ¬ CHdegAt q r) :
    r ≤ 79 ∧ q ≤ r + 9 ∧ q + 6 ≤ 2 * r ∧ ¬ (80 * r ^ 2 < q ^ 3) := by
  have hr : ¬ 80 ≤ r := fun h => bad (ch_from_80 h rq)
  have hq : ¬ r + 10 ≤ q := fun h => bad (ch_above_diagonal_10 h)
  have hcube : ¬ (80 * r ^ 2 < q ^ 3) := fun h => bad (ch_cubic_80 rq h)
  have two : 2 ≤ r := by
    by_contra! small
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · apply bad; intro D V ne _ _; simpa using card_pos.mpr ne
    · exact bad base_one
  have window : ¬ 2 * r - 5 ≤ q :=
    fun h => bad (LeanCH.BR.ExtCapstoneDegree.capstone_degree two rq h)
  exact ⟨by omega, by omega, by omega, hcube⟩

end LeanCH.Kernel.PairBoost
