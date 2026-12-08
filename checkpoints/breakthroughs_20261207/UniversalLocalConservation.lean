import Mathlib.Tactic
import Mathlib.Combinatorics.Hall.Basic

/-! Universal Local Conservation Theorems H1.1 and H1.2+ (all `r ≥ 1`, all `e2 ≥ 0`):

* **Theorem H1.1 (`universal_acyclic_local_conservation`)**:
  For every `r`-out-regular digraph and vertex `v` whose first and second
  out-neighborhoods `S = L_1(v)` (`|S| = r`) and `T = L_2(v)` (`|T| = r + e2`) are
  acyclic with no back-arcs `E(T, S) = ∅` and no 2-cycles at `v` (not even needing
  `E(T, {v}) = ∅`!):
    `0 ≤ r^2 * e2 + r * ∑ u ∈ S, (|L_2(u)| - r) + ∑ u ∈ S, t(u) - r * t(v)`.

* **Theorem H1.2+ (`source_backarc_local_conservation`)**:
  In the exact back-arc regime of Theorem A / Theorem 3.1'(c) — where all back-arcs
  `E(T, S)` leave a single source vertex `y* ∈ T` (`d^-_T(y*) = 0`) with no 2-cycles
  between `y*` and `S` (needing neither `C_3`-freeness nor `E(T, {v}) = ∅`!) — for ALL
  `r ≥ 1` and ALL `e2 ≥ 0`:
    `0 ≤ r^2 * e2 + r * ∑ u ∈ S, (|L_2(u)| - r) + ∑ u ∈ S, t(u) - r * t(v)`.

Both theorems share our sort-free Sink-to-Hall Median-Shift engine (`hall_core_bound`).
-/

namespace LeanCH.Breakthroughs20261207.UniversalLocalConservation

open scoped BigOperators
open Finset Classical

noncomputable section

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    disjoint_left.mpr (fun _ h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2)
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [mem_union, mem_filter]; tauto
  rw [← card_union_of_disjoint hdisj, hunion]

private lemma card_filter_le_fin {n : ℕ} (u : Fin n) :
    (univ.filter (fun x : Fin n => x ≤ u)).card = u.1 + 1 := by
  let f : Fin (u.1 + 1) → Fin n := fun i => ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun i j hij =>
    Fin.ext (show i.1 = j.1 from congrArg (Fin.val : Fin n → ℕ) hij)
  have heq : univ.filter (fun x : Fin n => x ≤ u) = (univ : Finset (Fin (u.1 + 1))).image f := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, f]
    constructor
    · intro hx; exact ⟨⟨x.1, Nat.lt_succ_of_le hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact Nat.lt_succ_iff.mp i.2
  rw [heq, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]

private lemma card_filter_gt_fin {n : ℕ} (u : Fin n) :
    (univ.filter (fun x : Fin n => u < x)).card = n - 1 - u.1 := by
  have hdisj : Disjoint (univ.filter (fun x : Fin n => u < x))
      (univ.filter (fun x : Fin n => x ≤ u)) :=
    disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge (mem_filter.mp h2).2 (mem_filter.mp h1).2)
  have hunion : univ.filter (fun x : Fin n => u < x) ∪
      univ.filter (fun x : Fin n => x ≤ u) = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; exact iff_true_intro (lt_or_ge u x)
  have htot := card_union_of_disjoint hdisj
  rw [hunion, card_univ, Fintype.card_fin, card_filter_le_fin u] at htot
  omega

/-! ### Part 1: Sort-Free Median-Shift Lemma (Steps 4 & 7 Unified in Pure `ℕ`) -/

/-- For any finite sets `S1, S2`, values `f : α → ℕ` bounded by `r`, and `g : α → ℕ`
satisfying `∀ z1 ∈ S1, ∀ z2 ∈ S2, f z2 ≤ f z1 + g z1`, there exists `M ≤ r` such that
  `∑ z ∈ S1, (M - f z) + ∑ z ∈ S2, (f z - M) ≤ ∑ z ∈ S1, g z`.
(Here `ℕ` subtraction `a - b` is exact `(a - b)_+`.) -/
theorem median_shift_bound {α : Type*} [DecidableEq α]
    (S1 S2 : Finset α) (f g : α → ℕ) (r : ℕ)
    (hf : ∀ z ∈ S2, f z ≤ r)
    (hdom : ∀ z1 ∈ S1, ∀ z2 ∈ S2, f z2 ≤ f z1 + g z1) :
    ∃ M ≤ r, (∑ z ∈ S1, (M - f z)) + (∑ z ∈ S2, (f z - M)) ≤ ∑ z ∈ S1, g z := by
  let Φ : ℕ → ℕ := fun M => (∑ z ∈ S1, (M - f z)) + ∑ z ∈ S2, (f z - M)
  have hne : (range (r + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos r)⟩
  obtain ⟨M, hM_mem, hM_min⟩ := exists_min_image (range (r + 1)) Φ hne
  have hM_le : M ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hM_mem)
  refine ⟨M, hM_le, ?_⟩
  -- Discrete step identity: Φ(k+1) + |S2_{>k}| = Φ(k) + |S1_{≤k}|
  have hstep : ∀ k : ℕ,
      Φ (k + 1) + (S2.filter (fun z => k < f z)).card =
        Φ k + (S1.filter (fun z => f z ≤ k)).card := by
    intro k
    have h1 : ∑ z ∈ S1, (k + 1 - f z) =
        (∑ z ∈ S1, (k - f z)) + (S1.filter (fun z => f z ≤ k)).card := by
      rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases h : f z ≤ k
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_right h]; omega
    have h2 : (∑ z ∈ S2, (f z - (k + 1))) + (S2.filter (fun z => k < f z)).card =
        ∑ z ∈ S2, (f z - k) := by
      rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases h : k < f z
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_right h]; omega
    dsimp [Φ]
    omega
  let Alt := S1.filter (fun z => f z < M)
  let Ale := S1.filter (fun z => f z ≤ M)
  let Bgt := S2.filter (fun z => M < f z)
  let Bge := S2.filter (fun z => M ≤ f z)
  have hAlt_le_Bge : Alt.card ≤ Bge.card := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · have : Alt = ∅ := by ext z; simp [Alt]
      rw [this, card_empty]
      exact Nat.zero_le _
    · have hprev_mem : M - 1 ∈ range (r + 1) := mem_range.mpr (by omega)
      have hmin := hM_min (M - 1) hprev_mem
      have hs := hstep (M - 1)
      rw [show M - 1 + 1 = M by omega] at hs
      have h1 : S1.filter (fun z => f z ≤ M - 1) = Alt := by
        ext z; simp only [mem_filter, Alt]
        exact ⟨fun ⟨hz, h⟩ => ⟨hz, by omega⟩, fun ⟨hz, h⟩ => ⟨hz, by omega⟩⟩
      have h2 : S2.filter (fun z => M - 1 < f z) = Bge := by
        ext z; simp only [mem_filter, Bge]
        exact ⟨fun ⟨hz, h⟩ => ⟨hz, by omega⟩, fun ⟨hz, h⟩ => ⟨hz, by omega⟩⟩
      rw [h1, h2] at hs
      omega
  have hBgt_le_Ale : Bgt.card ≤ Ale.card := by
    rcases eq_or_lt_of_le hM_le with rfl | hMlt
    · have : Bgt = ∅ := by
        ext z
        simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt, Bgt]
        exact fun hz => hf z hz
      rw [this, card_empty]
      exact Nat.zero_le _
    · have hnext_mem : M + 1 ∈ range (r + 1) := mem_range.mpr (by omega)
      have hmin := hM_min (M + 1) hnext_mem
      have hs := hstep M
      change Φ (M + 1) + Bgt.card = Φ M + Ale.card at hs
      omega
  let k := max Alt.card Bgt.card
  have hAlt_sub : Alt ⊆ Ale := fun z hz => by
    simp only [mem_filter, Alt, Ale] at hz ⊢; exact ⟨hz.1, hz.2.le⟩
  have hBgt_sub : Bgt ⊆ Bge := fun z hz => by
    simp only [mem_filter, Bgt, Bge] at hz ⊢; exact ⟨hz.1, hz.2.le⟩
  have hS1_ex : ∃ S1' : Finset α, Alt ⊆ S1' ∧ S1' ⊆ Ale ∧ S1'.card = k := by
    have hk_le : k - Alt.card ≤ (Ale \ Alt).card := by
      rw [card_sdiff, inter_eq_left.mpr hAlt_sub]
      have : k ≤ Ale.card := max_le (card_le_card hAlt_sub) hBgt_le_Ale
      omega
    obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hk_le
    refine ⟨Alt ∪ E, subset_union_left, union_subset hAlt_sub (hEsub.trans sdiff_subset), ?_⟩
    have hdisj : Disjoint Alt E := disjoint_left.mpr (fun z hz hze => (mem_sdiff.mp (hEsub hze)).2 hz)
    rw [card_union_of_disjoint hdisj, hEcard]
    have : Alt.card ≤ k := le_max_left _ _
    omega
  have hS2_ex : ∃ S2' : Finset α, Bgt ⊆ S2' ∧ S2' ⊆ Bge ∧ S2'.card = k := by
    have hk_le : k - Bgt.card ≤ (Bge \ Bgt).card := by
      rw [card_sdiff, inter_eq_left.mpr hBgt_sub]
      have : k ≤ Bge.card := max_le hAlt_le_Bge (card_le_card hBgt_sub)
      omega
    obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hk_le
    refine ⟨Bgt ∪ E, subset_union_left, union_subset hBgt_sub (hEsub.trans sdiff_subset), ?_⟩
    have hdisj : Disjoint Bgt E := disjoint_left.mpr (fun z hz hze => (mem_sdiff.mp (hEsub hze)).2 hz)
    rw [card_union_of_disjoint hdisj, hEcard]
    have : Bgt.card ≤ k := le_max_right _ _
    omega
  obtain ⟨S1', hAlt_S1', hS1'_Ale, hS1'_card⟩ := hS1_ex
  obtain ⟨S2', hBgt_S2', hS2'_Bge, hS2'_card⟩ := hS2_ex
  have hS1'_sub : S1' ⊆ S1 := hS1'_Ale.trans (filter_subset _ S1)
  have hS2'_sub : S2' ⊆ S2 := hS2'_Bge.trans (filter_subset _ S2)
  have hsum1 : ∑ z ∈ S1, (M - f z) = ∑ z ∈ S1', (M - f z) := by
    symm
    apply sum_subset hS1'_sub
    intro z hz hzn
    have hge : M ≤ f z := by
      by_contra hlt
      exact hzn (hAlt_S1' (mem_filter.mpr ⟨hz, Nat.lt_of_not_ge hlt⟩))
    omega
  have hsum2 : ∑ z ∈ S2, (f z - M) = ∑ z ∈ S2', (f z - M) := by
    symm
    apply sum_subset hS2'_sub
    intro z hz hzn
    have hle : f z ≤ M := by
      by_contra hgt
      exact hzn (hBgt_S2' (mem_filter.mpr ⟨hz, Nat.lt_of_not_ge hgt⟩))
    omega
  have heq_card : Fintype.card S1' = Fintype.card S2' := by
    rw [Fintype.card_coe, Fintype.card_coe, hS1'_card, hS2'_card]
  obtain ⟨π⟩ := Fintype.card_eq.mp heq_card
  have hsum2_bij : ∑ z ∈ S2', (f z - M) = ∑ z : S1', (f (π z).1 - M) := by
    rw [← sum_coe_sort S2']
    exact (Equiv.sum_comp π (fun z : S2' => f z.1 - M)).symm
  have hsum1_coe : ∑ z ∈ S1', (M - f z) = ∑ z : S1', (M - f z.1) := (sum_coe_sort S1' _).symm
  have hbound_S1' : (∑ z ∈ S1', (M - f z)) + ∑ z ∈ S2', (f z - M) ≤ ∑ z ∈ S1', g z := by
    rw [hsum1_coe, hsum2_bij, ← sum_add_distrib, ← sum_coe_sort S1' g]
    refine sum_le_sum (fun z _ => ?_)
    have hz1_Ale : f z.1 ≤ M := (mem_filter.mp (hS1'_Ale z.2)).2
    have hz2_Bge : M ≤ f (π z).1 := (mem_filter.mp (hS2'_Bge (π z).2)).2
    have hdom' := hdom z.1 (hS1'_sub z.2) (π z).1 (hS2'_sub (π z).2)
    omega
  have hmono_g : ∑ z ∈ S1', g z ≤ ∑ z ∈ S1, g z :=
    sum_le_sum_of_subset hS1'_sub
  rw [hsum1, hsum2]
  exact hbound_S1'.trans hmono_g

/-! ### Part 2: Shared Combinatorial Core Engine on `(Fin r, Fin (r + e2))` (Steps 4–7) -/

section CoreEngine

variable {r e2 : ℕ}

/-- Core topological layer incidence data on `S = Fin r` and `T = Fin (r + e2)`. -/
structure LayerIncidence (r e2 : ℕ) where
  A : Fin r → Finset (Fin r)
  B : Fin r → Finset (Fin (r + e2))
  A_top : ∀ u x, x ∈ A u → u < x
  deg_eq : ∀ u, (A u).card + (B u).card = r

namespace LayerIncidence

lemma B_card_ge (L : LayerIncidence r e2) (u : Fin r) : u.1 + 1 ≤ (L.B u).card := by
  have hsub : L.A u ⊆ univ.filter (fun x : Fin r => u < x) :=
    fun x hx => mem_filter.mpr ⟨mem_univ x, L.A_top u x hx⟩
  have hAle : (L.A u).card ≤ r - 1 - u.1 := (card_le_card hsub).trans_eq (card_filter_gt_fin u)
  have hdeg := L.deg_eq u
  omega

lemma B_nonempty (L : LayerIncidence r e2) (u : Fin r) : (L.B u).Nonempty :=
  card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos u.1) (L.B_card_ge u))

def wMax (L : LayerIncidence r e2) (u : Fin r) : Fin (r + e2) :=
  (L.B u).max' (L.B_nonempty u)

lemma wMax_mem (L : LayerIncidence r e2) (u : Fin r) : L.wMax u ∈ L.B u :=
  max'_mem _ _

lemma le_wMax (L : LayerIncidence r e2) {u : Fin r} {w : Fin (r + e2)} (hw : w ∈ L.B u) :
    w ≤ L.wMax u :=
  le_max' _ _ hw

def Cminus (L : LayerIncidence r e2) (u : Fin r) : Finset (Fin (r + e2)) :=
  ((L.A u).biUnion L.B) \ L.B u

def C1 (L : LayerIncidence r e2) (w z : Fin (r + e2)) : ℕ :=
  (univ.filter (fun x : Fin r => w ∈ L.B x ∧ z ∈ L.B x)).card

def colDeg (L : LayerIncidence r e2) (z : Fin (r + e2)) : ℕ :=
  (univ.filter (fun x : Fin r => z ∈ L.B x)).card

def R_AB (L : LayerIncidence r e2) : ℕ :=
  (∑ u : Fin r, (L.B u).card * ((r + e2) - (L.B u).card)) +
    ∑ u : Fin r, ∑ z ∈ L.Cminus u, ((L.A u).filter (fun x => z ∉ L.B x)).card

def invN (L : LayerIncidence r e2) (x : Fin r) : ℕ :=
  ∑ w ∈ L.B x, (univ.filter (fun z : Fin (r + e2) => w < z ∧ z ∉ L.B x)).card

def intInv (L : LayerIncidence r e2) (x : Fin r) : ℕ :=
  ∑ w ∈ L.B x, (univ.filter (fun z : Fin (r + e2) => w < z ∧ z < L.wMax x ∧ z ∉ L.B x)).card

/-- Exact inversion identity: `invN(B_x) = |B_x| * (N - 1 - w_x) + intInv(B_x)`. -/
lemma invN_eq (L : LayerIncidence r e2) (x : Fin r) :
    L.invN x = (L.B x).card * ((r + e2) - 1 - (L.wMax x).1) + L.intInv x := by
  unfold invN intInv
  have hgt_card : (univ.filter (fun z : Fin (r + e2) => L.wMax x < z)).card =
      (r + e2) - 1 - (L.wMax x).1 := card_filter_gt_fin (L.wMax x)
  have hpt : ∀ w ∈ L.B x,
      (univ.filter (fun z : Fin (r + e2) => w < z ∧ z ∉ L.B x)).card =
        ((r + e2) - 1 - (L.wMax x).1) +
          (univ.filter (fun z : Fin (r + e2) => w < z ∧ z < L.wMax x ∧ z ∉ L.B x)).card := by
    intro w hw
    have hw_le : w ≤ L.wMax x := L.le_wMax hw
    let S_all := univ.filter (fun z : Fin (r + e2) => w < z ∧ z ∉ L.B x)
    let S_gt := univ.filter (fun z : Fin (r + e2) => L.wMax x < z)
    let S_int := univ.filter (fun z : Fin (r + e2) => w < z ∧ z < L.wMax x ∧ z ∉ L.B x)
    have hunion : S_all = S_gt ∪ S_int := by
      ext z
      simp only [S_all, S_gt, S_int, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hwz, hzn⟩
        rcases lt_or_ge (L.wMax x) z with hgt | hle
        · exact Or.inl hgt
        · right
          refine ⟨hwz, lt_of_le_of_ne hle ?_, hzn⟩
          rintro rfl
          exact hzn (L.wMax_mem x)
      · rintro (hgt | ⟨hwz, _, hzn⟩)
        · refine ⟨lt_of_le_of_lt hw_le hgt, ?_⟩
          intro hzm
          exact not_lt_of_ge (L.le_wMax hzm) hgt
        · exact ⟨hwz, hzn⟩
    have hdisj : Disjoint S_gt S_int := disjoint_left.mpr (fun z h1 h2 => by
      simp only [S_gt, S_int, mem_filter] at h1 h2
      exact not_lt_of_ge h2.2.2.1.le h1.2)
    change S_all.card = _
    rw [hunion, card_union_of_disjoint hdisj, hgt_card]
  rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul]

/-- Exact complementary inversion count:
`∑_{w < z} #{x : w ∉ B_x ∧ z ∈ B_x} = ∑ x, (|B_x|*(N - |B_x|) - invN(B_x))`. -/
lemma non_inv_sum_eq (L : LayerIncidence r e2) :
    (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        (univ.filter (fun x : Fin r => w ∉ L.B x ∧ z ∈ L.B x)).card) +
      ∑ x : Fin r, L.invN x =
    ∑ x : Fin r, (L.B x).card * ((r + e2) - (L.B x).card) := by
  have hswap1 :
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          (univ.filter (fun x : Fin r => w ∉ L.B x ∧ z ∈ L.B x)).card) =
      ∑ x : Fin r, ∑ z ∈ L.B x, (univ.filter (fun w : Fin (r + e2) => w < z ∧ w ∉ L.B x)).card := by
    have h1 : ∀ w : Fin (r + e2),
        ∑ z ∈ univ.filter (fun z => w < z),
          (univ.filter (fun x : Fin r => w ∉ L.B x ∧ z ∈ L.B x)).card =
        ∑ x : Fin r, ∑ z : Fin (r + e2), if w < z ∧ w ∉ L.B x ∧ z ∈ L.B x then 1 else 0 := by
      intro w
      have hinner : ∀ z : Fin (r + e2),
          (if w < z then (univ.filter (fun x : Fin r => w ∉ L.B x ∧ z ∈ L.B x)).card else 0) =
          ∑ x : Fin r, if w < z ∧ w ∉ L.B x ∧ z ∈ L.B x then 1 else 0 := by
        intro z
        by_cases hwz : w < z
        · rw [ite_eq_left hwz, card_eq_sum_ones, sum_filter]
          refine sum_congr rfl (fun x _ => ?_)
          simp [hwz]
        · rw [ite_eq_right hwz]
          symm
          exact sum_eq_zero (fun x _ => by simp [hwz])
      rw [sum_filter]
      simp_rw [hinner]
      exact sum_comm
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => ?_)
    rw [sum_comm]
    have h2 : ∀ z : Fin (r + e2),
        (∑ w : Fin (r + e2), if w < z ∧ w ∉ L.B x ∧ z ∈ L.B x then 1 else 0) =
        if z ∈ L.B x then (univ.filter (fun w : Fin (r + e2) => w < z ∧ w ∉ L.B x)).card else 0 := by
      intro z
      by_cases hzx : z ∈ L.B x
      · rw [ite_eq_left hzx, card_eq_sum_ones, sum_filter]
        refine sum_congr rfl (fun w _ => ?_)
        simp [hzx]
      · rw [ite_eq_right hzx]
        exact sum_eq_zero (fun w _ => by simp [hzx])
    simp_rw [h2]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hswap1, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  unfold invN
  rw [← sum_add_distrib]
  have hpt : ∀ z ∈ L.B x,
      (univ.filter (fun w : Fin (r + e2) => w < z ∧ w ∉ L.B x)).card +
        (univ.filter (fun w : Fin (r + e2) => z < w ∧ w ∉ L.B x)).card =
      (r + e2) - (L.B x).card := by
    intro z hz
    let S1 := univ.filter (fun w : Fin (r + e2) => w < z ∧ w ∉ L.B x)
    let S2 := univ.filter (fun w : Fin (r + e2) => z < w ∧ w ∉ L.B x)
    have hdisj : Disjoint S1 S2 := disjoint_left.mpr (fun w h1 h2 => by
      simp only [S1, S2, mem_filter] at h1 h2
      exact lt_asymm h1.2.1 h2.2.1)
    have hunion : S1 ∪ S2 = univ \ L.B x := by
      ext w
      simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro (⟨_, hwn⟩ | ⟨_, hwn⟩) <;> exact hwn
      · intro hwn
        have hne : w ≠ z := by rintro rfl; exact hwn hz
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hwn⟩
        · exact Or.inr ⟨hgt, hwn⟩
    change S1.card + S2.card = _
    rw [← card_union_of_disjoint hdisj, hunion, card_sdiff, inter_eq_left.mpr (subset_univ _),
      card_univ, Fintype.card_fin]
  rw [sum_congr rfl hpt, sum_const, smul_eq_mul]

/-- Greedy Hall injection `σ : Fin r ↪ Fin (r + e2)` with `σ u ∈ B u` (since `|B u| ≥ u + 1`). -/
lemma exists_hall_injection (L : LayerIncidence r e2) :
    ∃ σ : Fin r → Fin (r + e2), Function.Injective σ ∧ ∀ u, σ u ∈ L.B u := by
  have hall : ∀ s : Finset (Fin r), s.card ≤ (s.biUnion L.B).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · let uMax := s.max' hne
      have huMax : uMax ∈ s := max'_mem s hne
      have hsub : s ⊆ univ.filter (fun x : Fin r => x ≤ uMax) :=
        fun x hx => mem_filter.mpr ⟨mem_univ x, le_max' s x hx⟩
      have hcard_le : s.card ≤ uMax.1 + 1 :=
        (card_le_card hsub).trans_eq (card_filter_le_fin uMax)
      have hBsub : L.B uMax ⊆ s.biUnion L.B := subset_biUnion_of_mem L.B huMax
      exact (hcard_le.trans (L.B_card_ge uMax)).trans (card_le_card hBsub)
  obtain ⟨σ, hσ_inj, hσ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective L.B).mp hall
  exact ⟨σ, hσ_inj, hσ_mem⟩

/-- **Shared Sink-to-Hall Median-Shift Engine (Steps 4–7):**
Given ANY Hall injection `σ : Fin r ↪ Fin (r + e2)` with `σ u ∈ B u`, there exist
weights `M : Fin r → ℕ` with `M u ≤ r` and `σ u = wMax u → M u = r`, such that
defining the combined dual arc-load
  `Λ w z := (∑ u with σ u = w ∧ z ∈ B u ∪ Cminus u, M u) + (∑ u with wMax u = w ∧ z ∈ Cminus u, (r - M u))`,
we have:
  `∑ w, ∑ z > w, (Λ w z - C1 w z) ≤ R_AB`.
(Works simultaneously for Theorem H1.1 and Theorem H1.2+!) -/
theorem hall_core_bound (L : LayerIncidence r e2)
    (σ : Fin r → Fin (r + e2)) (hσ_inj : Function.Injective σ) (hσ_mem : ∀ u, σ u ∈ L.B u) :
    ∃ M : Fin r → ℕ,
      (∀ u, M u ≤ r) ∧
      (∀ u, σ u = L.wMax u → M u = r) ∧
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        (((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
          (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) -
          L.C1 w z)) ≤ L.R_AB := by
  -- For each u, choose M u via median_shift_bound when σ u < wMax u, else M u = r
  have hM_each : ∀ u : Fin r, ∃ M ≤ r,
      (σ u = L.wMax u → M = r) ∧
      (∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u), (M - L.C1 (σ u) z)) +
        (∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (L.C1 (σ u) z - M)) ≤
      ∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u),
        (univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card := by
    intro u
    by_cases heq : σ u = L.wMax u
    · refine ⟨r, le_rfl, fun _ => rfl, ?_⟩
      have h1 : (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u) = ∅ := by
        ext z; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _ hlt; rw [heq] at hlt; exact not_le_of_gt hlt
      have h2 : ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (L.C1 (σ u) z - r) = 0 := by
        refine sum_eq_zero (fun z _ => ?_)
        have hle : L.C1 (σ u) z ≤ r := by
          unfold C1
          exact (card_le_univ _).trans_eq (Fintype.card_fin r)
        omega
      rw [h1, sum_empty, h2]
      simp
    · let S1 := (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u)
      let S2 := (L.Cminus u).filter (fun z => L.wMax u < z)
      let f : Fin (r + e2) → ℕ := fun z => L.C1 (σ u) z
      let g : Fin (r + e2) → ℕ := fun z =>
        (univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card
      have hf : ∀ z ∈ S2, f z ≤ r := fun z _ =>
        (card_le_univ _).trans_eq (Fintype.card_fin r)
      have hdom : ∀ z1 ∈ S1, ∀ z2 ∈ S2, f z2 ≤ f z1 + g z1 := by
        intro z1 hz1 z2 hz2
        have hz1_le : z1 ≤ L.wMax u := (mem_filter.mp hz1).2.2
        have hz2_gt : L.wMax u < z2 := (mem_filter.mp hz2).2
        have hz12 : z1 < z2 := lt_of_le_of_lt hz1_le hz2_gt
        let E2 := univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z2 ∈ L.B x)
        let E1 := univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z1 ∈ L.B x)
        let Eg := univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z1 ∉ L.B x ∧ z1 < L.wMax x)
        have hsub : E2 ⊆ E1 ∪ Eg := by
          intro x hx
          simp only [E2, E1, Eg, mem_union, mem_filter, mem_univ, true_and] at hx ⊢
          by_cases h1 : z1 ∈ L.B x
          · exact Or.inl ⟨hx.1, h1⟩
          · exact Or.inr ⟨hx.1, h1, lt_of_lt_of_le hz12 (L.le_wMax hx.2)⟩
        exact (card_le_card hsub).trans (card_union_le E1 Eg)
      obtain ⟨M, hMr, hbound⟩ := median_shift_bound S1 S2 f g r hf hdom
      exact ⟨M, hMr, fun h => (heq h).elim, hbound⟩
  choose M hM_le hM_eq hM_delta using hM_each
  refine ⟨M, hM_le, hM_eq, ?_⟩
  -- Step 5: Subadditivity of ℕ subtraction (a + b) - c ≤ (a - c) + b, then reindex
  have hsub_pt : ∀ (w z : Fin (r + e2)),
      ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
        (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) - L.C1 w z ≤
      ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) - L.C1 w z) +
        (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u)) := by
    intro w z; omega
  have hstep5_1 :
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        (((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
          (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) - L.C1 w z)) ≤
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) - L.C1 w z)) +
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) := by
    rw [← sum_add_distrib]
    refine sum_le_sum (fun w _ => ?_)
    rw [← sum_add_distrib]
    exact sum_le_sum (fun z _ => hsub_pt w z)
  -- Reindex first sum by u (since σ is injective!)
  have hterm1 :
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) - L.C1 w z)) =
      ∑ u : Fin r, ∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z), (M u - L.C1 (σ u) z) := by
    have hpt1 : ∀ w z : Fin (r + e2),
        ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) - L.C1 w z) =
        ∑ u : Fin r, if σ u = w ∧ z ∈ L.B u ∪ L.Cminus u then (M u - L.C1 w z) else 0 := by
      intro w z
      by_cases hex : ∃ u : Fin r, σ u = w ∧ z ∈ L.B u ∪ L.Cminus u
      · obtain ⟨u0, hu0w, hu0z⟩ := hex
        have hsing : univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u) = {u0} := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun ⟨h1, _⟩ => hσ_inj (h1.trans hu0w.symm), fun h => by subst h; exact ⟨hu0w, hu0z⟩⟩
        rw [hsing, sum_singleton, ← sum_filter, hsing, sum_singleton]
      · have hemp : univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u) = ∅ := by
          ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          exact fun h => hex ⟨u, h⟩
        rw [hemp, sum_empty, Nat.zero_sub, ← sum_filter, hemp, sum_empty]
    simp_rw [hpt1]
    have hswap : ∀ w : Fin (r + e2),
        (∑ z ∈ univ.filter (fun z => w < z),
          ∑ u : Fin r, if σ u = w ∧ z ∈ L.B u ∪ L.Cminus u then M u - L.C1 w z else 0) =
        ∑ u : Fin r, ∑ z ∈ univ.filter (fun z => w < z),
          if σ u = w ∧ z ∈ L.B u ∪ L.Cminus u then M u - L.C1 w z else 0 :=
      fun _ => sum_comm
    simp_rw [hswap]
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    have honly : ∀ w : Fin (r + e2),
        (∑ z ∈ univ.filter (fun z => w < z),
          if σ u = w ∧ z ∈ L.B u ∪ L.Cminus u then M u - L.C1 w z else 0) =
        if w = σ u then ∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z),
          (M u - L.C1 (σ u) z) else 0 := by
      intro w
      by_cases hw : w = σ u
      · subst hw
        have hR : (∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z), (M u - L.C1 (σ u) z)) =
            ∑ z : Fin (r + e2), if z ∈ L.B u ∪ L.Cminus u ∧ σ u < z then M u - L.C1 (σ u) z else 0 := by
          rw [← sum_filter]; congr 1; ext z; simp [mem_filter]
        rw [ite_eq_left rfl, sum_filter, hR]
        refine sum_congr rfl (fun z _ => ?_)
        by_cases h1 : σ u < z <;> by_cases h2 : z ∈ L.B u ∪ L.Cminus u <;> simp [h1, h2]
      · rw [ite_eq_right hw]
        exact sum_eq_zero (fun z _ => by simp [Ne.symm hw])
    simp_rw [honly]
    simp
  -- Reindex second sum by u (w = wMax u)
  have hterm2 :
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        ∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u)) =
      ∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - M u) := by
    have h1 : ∀ w : Fin (r + e2),
        (∑ z ∈ univ.filter (fun z => w < z),
          ∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u)) =
        ∑ u : Fin r, ∑ z ∈ univ.filter (fun z => w < z),
          if L.wMax u = w ∧ z ∈ L.Cminus u then (r - M u) else 0 := by
      intro w
      trans (∑ z ∈ univ.filter (fun z => w < z), ∑ u : Fin r,
          if L.wMax u = w ∧ z ∈ L.Cminus u then (r - M u) else 0)
      · exact sum_congr rfl (fun z _ => sum_filter _ _)
      · exact sum_comm
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl (fun u _ => ?_)
    have honly : ∀ w : Fin (r + e2),
        (∑ z ∈ univ.filter (fun z => w < z),
          if L.wMax u = w ∧ z ∈ L.Cminus u then (r - M u) else 0) =
        if w = L.wMax u then ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - M u) else 0 := by
      intro w
      by_cases hw : w = L.wMax u
      · subst hw
        have hR : (∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - M u)) =
            ∑ z : Fin (r + e2), if z ∈ L.Cminus u ∧ L.wMax u < z then r - M u else 0 := by
          rw [← sum_filter]; congr 1; ext z; simp [mem_filter]
        rw [ite_eq_left rfl, sum_filter, hR]
        refine sum_congr rfl (fun z _ => ?_)
        by_cases h1 : L.wMax u < z <;> by_cases h2 : z ∈ L.Cminus u <;> simp [h1, h2]
      · rw [ite_eq_right hw]
        exact sum_eq_zero (fun z _ => by simp [Ne.symm hw])
    simp_rw [honly]
    simp
  -- Combine per-u terms: split z > σ u into z ≤ wMax u and z > wMax u
  have hcombine :
      (∑ u : Fin r, ∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z), (M u - L.C1 (σ u) z)) +
      (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - M u)) =
      (∑ u : Fin r,
        ((∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u), (M u - L.C1 (σ u) z)) +
          (∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (L.C1 (σ u) z - M u)))) +
      (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - L.C1 (σ u) z)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun u _ => ?_)
    have hsplit :
        (L.B u ∪ L.Cminus u).filter (fun z => σ u < z) =
          ((L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u)) ∪
            ((L.Cminus u).filter (fun z => L.wMax u < z)) := by
      ext z
      simp only [mem_union, mem_filter]
      constructor
      · rintro ⟨hmem, hlt⟩
        rcases le_or_gt z (L.wMax u) with hle | hgt
        · exact Or.inl ⟨hmem, hlt, hle⟩
        · refine Or.inr ⟨?_, hgt⟩
          rcases hmem with hB | hC
          · exact (not_lt_of_ge (L.le_wMax hB) hgt).elim
          · exact hC
      · rintro (⟨hmem, hlt, _⟩ | ⟨hC, hgt⟩)
        · exact ⟨hmem, hlt⟩
        · exact ⟨Or.inr hC, lt_of_le_of_lt (L.le_wMax (hσ_mem u)) hgt⟩
    have hdisj :
        Disjoint ((L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u))
          ((L.Cminus u).filter (fun z => L.wMax u < z)) :=
      disjoint_left.mpr (fun z h1 h2 => not_lt_of_ge (mem_filter.mp h1).2.2 (mem_filter.mp h2).2)
    rw [hsplit, sum_union hdisj, add_assoc, add_assoc]
    congr 1
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun z _ => ?_)
    have hM := hM_le u
    have hC1_le : L.C1 (σ u) z ≤ r := (card_le_univ _).trans_eq (Fintype.card_fin r)
    omega
  -- Step 7: Sum of Δ̃_u ≤ ∑ x, intInv x
  have hstep7 :
      (∑ u : Fin r,
        ((∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u), (M u - L.C1 (σ u) z)) +
          (∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (L.C1 (σ u) z - M u)))) ≤
      ∑ x : Fin r, L.intInv x := by
    have h1 := sum_le_sum (fun u (_ : u ∈ univ) => hM_delta u)
    have h2 :
        (∑ u : Fin r, ∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u),
          (univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card) ≤
        ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          (univ.filter (fun x : Fin r => w ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card := by
      let g (w : Fin (r + e2)) : ℕ := ∑ z ∈ univ.filter (fun z => w < z),
        (univ.filter (fun x : Fin r => w ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card
      have hle_u : ∀ u : Fin r,
          (∑ z ∈ (L.B u ∪ L.Cminus u).filter (fun z => σ u < z ∧ z ≤ L.wMax u),
            (univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card) ≤ g (σ u) := by
        intro u
        apply sum_le_sum_of_subset
        intro z hz
        exact mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩
      calc
        _ ≤ ∑ u : Fin r, g (σ u) := sum_le_sum (fun u _ => hle_u u)
        _ = ∑ w ∈ univ.image σ, g w := (sum_image (fun a _ b _ h => hσ_inj h)).symm
        _ ≤ ∑ w : Fin (r + e2), g w := sum_le_sum_of_subset (subset_univ _)
    have h3 :
        (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          (univ.filter (fun x : Fin r => w ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card) =
        ∑ x : Fin r, L.intInv x := by
      have hpt : ∀ w : Fin (r + e2),
          (∑ z ∈ univ.filter (fun z => w < z),
            (univ.filter (fun x : Fin r => w ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card) =
          ∑ x : Fin r, ∑ z : Fin (r + e2),
            if w < z ∧ w ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x then 1 else 0 := by
        intro w
        rw [sum_filter]
        have hi : ∀ z : Fin (r + e2),
            (if w < z then (univ.filter (fun x : Fin r => w ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x)).card else 0) =
            ∑ x : Fin r, if w < z ∧ w ∈ L.B x ∧ z ∉ L.B x ∧ z < L.wMax x then 1 else 0 := by
          intro z
          by_cases hwz : w < z
          · rw [ite_eq_left hwz, card_eq_sum_ones, sum_filter]
            refine sum_congr rfl (fun x _ => by simp [hwz])
          · rw [ite_eq_right hwz]
            symm
            exact sum_eq_zero (fun x _ => by simp [hwz])
        simp_rw [hi]
        exact sum_comm
      simp_rw [hpt]
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => ?_)
      unfold intInv
      have hR : (∑ w ∈ L.B x, (univ.filter (fun z : Fin (r + e2) => w < z ∧ z < L.wMax x ∧ z ∉ L.B x)).card) =
          ∑ w : Fin (r + e2), if w ∈ L.B x then
            (univ.filter (fun z : Fin (r + e2) => w < z ∧ z < L.wMax x ∧ z ∉ L.B x)).card else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [hR]
      refine sum_congr rfl (fun w _ => ?_)
      by_cases hwx : w ∈ L.B x
      · rw [ite_eq_left hwx, card_eq_sum_ones, sum_filter]
        refine sum_congr rfl (fun z _ => ?_)
        by_cases h1 : w < z <;> by_cases h2 : z < L.wMax x <;> by_cases h3 : z ∉ L.B x <;> simp [hwx, h1, h2, h3]
      · rw [ite_eq_right hwx]
        exact sum_eq_zero (fun z _ => by simp [hwx])
    exact (h1.trans h2).trans_eq h3
  -- Step 6: ∑ u, ∑_{z > wMax u, z ∈ Cminus u} (r - C1(σ u, z)) + ∑ x, intInv x ≤ R_AB
  have hstep6 :
      (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - L.C1 (σ u) z)) +
        ∑ x : Fin r, L.intInv x ≤ L.R_AB := by
    have hsplit_r : ∀ u : Fin r, ∀ z : Fin (r + e2),
        r - L.C1 (σ u) z = (r - L.colDeg z) +
          (univ.filter (fun x : Fin r => σ u ∉ L.B x ∧ z ∈ L.B x)).card := by
      intro u z
      have hdisj : Disjoint
          (univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z ∈ L.B x))
          (univ.filter (fun x : Fin r => σ u ∉ L.B x ∧ z ∈ L.B x)) :=
        disjoint_left.mpr (fun x h1 h2 => (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1)
      have hunion :
          (univ.filter (fun x : Fin r => σ u ∈ L.B x ∧ z ∈ L.B x)) ∪
          (univ.filter (fun x : Fin r => σ u ∉ L.B x ∧ z ∈ L.B x)) =
          univ.filter (fun x : Fin r => z ∈ L.B x) := by
        ext x; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      have hadd : L.C1 (σ u) z + (univ.filter (fun x : Fin r => σ u ∉ L.B x ∧ z ∈ L.B x)).card =
          L.colDeg z := by
        unfold C1 colDeg
        rw [← card_union_of_disjoint hdisj, hunion]
      have hle : L.colDeg z ≤ r := (card_le_univ _).trans_eq (Fintype.card_fin r)
      omega
    have hpart1 :
        (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - L.colDeg z)) ≤
        (∑ u : Fin r, (L.B u).card * ((r + e2) - 1 - (L.wMax u).1)) +
          ∑ u : Fin r, ∑ z ∈ L.Cminus u, ((L.A u).filter (fun x => z ∉ L.B x)).card := by
      rw [← sum_add_distrib]
      refine sum_le_sum (fun u _ => ?_)
      have hpt : ∀ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z),
          r - L.colDeg z ≤ (L.B u).card + ((L.A u).filter (fun x => z ∉ L.B x)).card := by
        intro z _
        have hsub : (L.A u).filter (fun x => z ∈ L.B x) ⊆ univ.filter (fun x => z ∈ L.B x) :=
          fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
        have hle_col : ((L.A u).filter (fun x => z ∈ L.B x)).card ≤ L.colDeg z := card_le_card hsub
        have hpartA : ((L.A u).filter (fun x => z ∈ L.B x)).card +
            ((L.A u).filter (fun x => z ∉ L.B x)).card = (L.A u).card := by
          convert card_filter_add_not (L.A u) (fun x => z ∈ L.B x)
        have hdeg := L.deg_eq u
        omega
      have hcard_gt : ((L.Cminus u).filter (fun z => L.wMax u < z)).card ≤ (r + e2) - 1 - (L.wMax u).1 := by
        have hsub : (L.Cminus u).filter (fun z => L.wMax u < z) ⊆
            univ.filter (fun z : Fin (r + e2) => L.wMax u < z) :=
          fun z hz => mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2⟩
        exact (card_le_card hsub).trans_eq (card_filter_gt_fin (L.wMax u))
      calc
        ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - L.colDeg z)
            ≤ ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z),
                ((L.B u).card + ((L.A u).filter (fun x => z ∉ L.B x)).card) := sum_le_sum hpt
        _ = ((L.Cminus u).filter (fun z => L.wMax u < z)).card * (L.B u).card +
              ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z),
                ((L.A u).filter (fun x => z ∉ L.B x)).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul]
        _ ≤ (L.B u).card * ((r + e2) - 1 - (L.wMax u).1) +
              ∑ z ∈ L.Cminus u, ((L.A u).filter (fun x => z ∉ L.B x)).card := by
              have hm : ((L.Cminus u).filter (fun z => L.wMax u < z)).card * (L.B u).card ≤
                  (L.B u).card * ((r + e2) - 1 - (L.wMax u).1) := by
                rw [mul_comm]
                exact Nat.mul_le_mul_left _ hcard_gt
              have hs : (∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z),
                  ((L.A u).filter (fun x => z ∉ L.B x)).card) ≤
                  ∑ z ∈ L.Cminus u, ((L.A u).filter (fun x => z ∉ L.B x)).card :=
                sum_le_sum_of_subset (filter_subset _ _)
              omega
    have hpart2 :
        (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z),
          (univ.filter (fun x : Fin r => σ u ∉ L.B x ∧ z ∈ L.B x)).card) ≤
        ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          (univ.filter (fun x : Fin r => w ∉ L.B x ∧ z ∈ L.B x)).card := by
      let g (w : Fin (r + e2)) : ℕ := ∑ z ∈ univ.filter (fun z => w < z),
        (univ.filter (fun x : Fin r => w ∉ L.B x ∧ z ∈ L.B x)).card
      have hle_u : ∀ u : Fin r,
          (∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z),
            (univ.filter (fun x : Fin r => σ u ∉ L.B x ∧ z ∈ L.B x)).card) ≤ g (σ u) := by
        intro u
        apply sum_le_sum_of_subset
        intro z hz
        exact mem_filter.mpr ⟨mem_univ z, lt_of_le_of_lt (L.le_wMax (hσ_mem u)) (mem_filter.mp hz).2⟩
      calc
        _ ≤ ∑ u : Fin r, g (σ u) := sum_le_sum (fun u _ => hle_u u)
        _ = ∑ w ∈ univ.image σ, g w := (sum_image (fun a _ b _ h => hσ_inj h)).symm
        _ ≤ ∑ w : Fin (r + e2), g w := sum_le_sum_of_subset (subset_univ _)
    have hinv_sum :
        ∑ x : Fin r, L.invN x =
          (∑ x : Fin r, (L.B x).card * ((r + e2) - 1 - (L.wMax x).1)) + ∑ x : Fin r, L.intInv x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun x _ => L.invN_eq x)
    have hnoninv := L.non_inv_sum_eq
    have hexp_lhs :
        (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - L.C1 (σ u) z)) =
        (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z), (r - L.colDeg z)) +
        (∑ u : Fin r, ∑ z ∈ (L.Cminus u).filter (fun z => L.wMax u < z),
          (univ.filter (fun x : Fin r => σ u ∉ L.B x ∧ z ∈ L.B x)).card) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun u _ => ?_)
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun z _ => hsplit_r u z)
    unfold R_AB
    omega
  rw [hterm1, hterm2, hcombine] at hstep5_1
  omega

end LayerIncidence

end CoreEngine

/-! ### Part 3: Full Digraph Formulations of Theorem H1.1 and Theorem H1.2+ -/

section DigraphTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Out-neighborhood `N^+(u)` in digraph `(V, E)`. -/
def outN (E : V → V → Prop) (u : V) : Finset V :=
  univ.filter (fun w => E u w)

/-- Strict second out-neighborhood `L_2(u)` in digraph `(V, E)`. -/
def layer2 (E : V → V → Prop) (u : V) : Finset V :=
  univ.filter (fun w => w ≠ u ∧ ¬ E u w ∧ ∃ x ∈ outN E u, E x w)

/-- Internal arc count `t(u) = |E(N^+(u), N^+(u))|`. -/
def internalArcs (E : V → V → Prop) (u : V) : ℕ :=
  ∑ x ∈ outN E u, (outN E x ∩ outN E u).card

/-- **Theorem H1.1 (Universal Acyclic Local Conservation — All `r ≥ 0`, All `e2 ≥ 0`):**
Let `(V, E)` be an `r`-out-regular digraph, and let `v ∈ V` have `S = N^+(v)`
(`|S| = r`) and `T = L_2(v)` (`|T| = r + e2`) admitting topological orderings
`eS : Fin r ≃ S` and `eT : Fin (r + e2) ≃ T` (`E(x, y) ⇒ order x < order y`),
with no 2-cycles at `v` (`∀ u ∈ S, ¬ E u v`) and no back-arcs `E(T, S) = ∅`
(even allowing arbitrary directed 3-cycles `E(T, {v})`).
Then:
  `r * internalArcs E v + r * r * r ≤ r * r * e2 + r * (∑ u ∈ outN E v, (layer2 E u).card) + ∑ u ∈ outN E v, internalArcs E u`,
i.e., `r^2 * I_loc(v) ≥ 0`. -/
theorem universal_acyclic_local_conservation
    (E : V → V → Prop) (r e2 : ℕ) (v : V)
    (hreg : ∀ x : V, (outN E x).card = r)
    (hno_v : ∀ u ∈ outN E v, ¬ E u v)
    (hno_back : ∀ w ∈ layer2 E v, ∀ x ∈ outN E v, ¬ E w x)
    (eS : Fin r ≃ outN E v)
    (eT : Fin (r + e2) ≃ layer2 E v)
    (hS_top : ∀ i j : Fin r, E (eS i).1 (eS j).1 → i < j)
    (hT_top : ∀ i j : Fin (r + e2), E (eT i).1 (eT j).1 → i < j) :
    r * internalArcs E v + r * r * r ≤
      r * r * e2 + r * (∑ u ∈ outN E v, (layer2 E u).card) +
        ∑ u ∈ outN E v, internalArcs E u := by
  let S := outN E v
  let T := layer2 E v
  have hST_disj : Disjoint S T := disjoint_left.mpr (fun x hS hT =>
    (mem_filter.mp hT).2.2.1 (mem_filter.mp hS).2)
  have hS_out_sub : ∀ u ∈ S, outN E u ⊆ S ∪ T := by
    intro u hu w hw
    have huw : E u w := (mem_filter.mp hw).2
    by_cases hvw : E v w
    · exact mem_union_left T (mem_filter.mpr ⟨mem_univ w, hvw⟩)
    · apply mem_union_right S
      refine mem_filter.mpr ⟨mem_univ w, ?_, hvw, u, hu, huw⟩
      rintro rfl
      exact hno_v u hu huw
  -- Build LayerIncidence L on (Fin r, Fin (r + e2))
  let Af : Fin r → Finset (Fin r) := fun i => univ.filter (fun j => E (eS i).1 (eS j).1)
  let Bf : Fin r → Finset (Fin (r + e2)) := fun i => univ.filter (fun j => E (eS i).1 (eT j).1)
  have hAf_card : ∀ i : Fin r, (Af i).card = (outN E (eS i).1 ∩ S).card := by
    intro i
    let f : Fin r → V := fun j => (eS j).1
    have hf_inj : Function.Injective f := fun a b h => eS.injective (Subtype.ext h)
    have himg : (Af i).image f = outN E (eS i).1 ∩ S := by
      ext w
      simp only [mem_image, Af, mem_filter, mem_univ, true_and, mem_inter, outN, f, S]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, (mem_filter.mp (eS j).2).2⟩
      · rintro ⟨hew, hwS⟩
        have hwmem : w ∈ outN E v := mem_filter.mpr ⟨mem_univ w, hwS⟩
        have hval : (eS (eS.symm ⟨w, hwmem⟩)).1 = w := congrArg Subtype.val (eS.apply_symm_apply ⟨w, hwmem⟩)
        exact ⟨eS.symm ⟨w, hwmem⟩, hval.symm ▸ hew, hval⟩
    rw [← himg, card_image_of_injective _ hf_inj]
  have hBf_card : ∀ i : Fin r, (Bf i).card = (outN E (eS i).1 ∩ T).card := by
    intro i
    let f : Fin (r + e2) → V := fun j => (eT j).1
    have hf_inj : Function.Injective f := fun a b h => eT.injective (Subtype.ext h)
    have himg : (Bf i).image f = outN E (eS i).1 ∩ T := by
      ext w
      simp only [mem_image, Bf, mem_filter, mem_univ, true_and, mem_inter, outN, f, T]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, (eT j).2⟩
      · rintro ⟨hew, hwT⟩
        refine ⟨eT.symm ⟨w, hwT⟩, ?_, ?_⟩
        · simpa using hew
        · simp
    rw [← himg, card_image_of_injective _ hf_inj]
  let L : LayerIncidence r e2 := {
    A := Af
    B := Bf
    A_top := fun i j hj => hS_top i j (mem_filter.mp hj).2
    deg_eq := fun i => by
      rw [hAf_card i, hBf_card i]
      have hunion : (outN E (eS i).1 ∩ S) ∪ (outN E (eS i).1 ∩ T) = outN E (eS i).1 := by
        rw [← inter_union_distrib_left]
        exact inter_eq_left.mpr (hS_out_sub (eS i).1 (eS i).2)
      have hdisj : Disjoint (outN E (eS i).1 ∩ S) (outN E (eS i).1 ∩ T) :=
        disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
      rw [← card_union_of_disjoint hdisj, hunion, hreg]
  }
  -- Define L2_S(i), L2_T(i), L2_U(i) and edges on T
  let L2S : Fin r → Finset (Fin r) := fun i => ((L.A i).biUnion L.A) \ L.A i
  let eTrel : Fin (r + e2) → Fin (r + e2) → Prop := fun w z => E (eT w).1 (eT z).1
  let dT : Fin (r + e2) → ℕ := fun w => (univ.filter (fun z => eTrel w z)).card
  let Wmiss : Fin r → Finset (Fin (r + e2)) := fun i => (univ \ L.B i) \ L.Cminus i
  let L2T : Fin r → Finset (Fin (r + e2)) := fun i =>
    L.Cminus i ∪ ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z))
  -- Step 1 & 3 combined per vertex i ∈ Fin r:
  -- Lower bound |layer2 E (eS i)| and internalArcs E (eS i) in terms of L
  have hL2_lower : ∀ i : Fin r,
      (L2S i).card + (L2T i).card + (layer2 E (eS i).1 \ (S ∪ T)).card ≤ (layer2 E (eS i).1).card := by
    intro i
    let fS : Fin r → V := fun j => (eS j).1
    let fT : Fin (r + e2) → V := fun j => (eT j).1
    have h1_sub : (L2S i).image fS ⊆ layer2 E (eS i).1 ∩ S := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      obtain ⟨hbi, hna⟩ := mem_sdiff.mp hj
      obtain ⟨k, hk, hkj⟩ := mem_biUnion.mp hbi
      have hik : E (eS i).1 (eS k).1 := (mem_filter.mp hk).2
      have hkjE : E (eS k).1 (eS j).1 := (mem_filter.mp hkj).2
      have hij_lt : i < j := lt_trans (hS_top i k hik) (hS_top k j hkjE)
      have hne : (eS j).1 ≠ (eS i).1 := fun h => ne_of_gt hij_lt (eS.injective (Subtype.ext h))
      have hnotE : ¬ E (eS i).1 (eS j).1 := fun h => hna (mem_filter.mpr ⟨mem_univ j, h⟩)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, hnotE, (eS k).1,
        mem_filter.mpr ⟨mem_univ _, hik⟩, hkjE⟩, (eS j).2⟩
    have h2_sub : (L2T i).image fT ⊆ layer2 E (eS i).1 ∩ T := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hnotB : j ∉ L.B i := by
        rcases mem_union.mp hj with hC | hW
        · exact (mem_sdiff.mp hC).2
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hW).1).1).2
      have hnotE : ¬ E (eS i).1 (eT j).1 := fun h => hnotB (mem_filter.mpr ⟨mem_univ j, h⟩)
      have hne : (eT j).1 ≠ (eS i).1 := fun h =>
        disjoint_left.mp hST_disj (eS i).2 (h ▸ (eT j).2)
      have hex : ∃ y ∈ outN E (eS i).1, E y (eT j).1 := by
        rcases mem_union.mp hj with hC | hW
        · obtain ⟨k, hk, hkj⟩ := mem_biUnion.mp (mem_sdiff.mp hC).1
          exact ⟨(eS k).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩, (mem_filter.mp hkj).2⟩
        · obtain ⟨w, hw, hwj⟩ := (mem_filter.mp hW).2
          exact ⟨(eT w).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, hwj⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, hnotE, hex⟩, (eT j).2⟩
    have hc1 : (L2S i).card ≤ (layer2 E (eS i).1 ∩ S).card := by
      rw [← card_image_of_injective (L2S i) (fun a b h => eS.injective (Subtype.ext h))]
      exact card_le_card h1_sub
    have hc2 : (L2T i).card ≤ (layer2 E (eS i).1 ∩ T).card := by
      rw [← card_image_of_injective (L2T i) (fun a b h => eT.injective (Subtype.ext h))]
      exact card_le_card h2_sub
    have hdisj12 : Disjoint (layer2 E (eS i).1 ∩ S) (layer2 E (eS i).1 ∩ T) :=
      disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hdisj123 : Disjoint ((layer2 E (eS i).1 ∩ S) ∪ (layer2 E (eS i).1 ∩ T))
        (layer2 E (eS i).1 \ (S ∪ T)) :=
      disjoint_left.mpr (fun x h1 h2 => by
        have hnot := (mem_sdiff.mp h2).2
        rcases mem_union.mp h1 with hS' | hT'
        · exact hnot (mem_union_left T (mem_inter.mp hS').2)
        · exact hnot (mem_union_right S (mem_inter.mp hT').2))
    have hall_sub : ((layer2 E (eS i).1 ∩ S) ∪ (layer2 E (eS i).1 ∩ T)) ∪
        (layer2 E (eS i).1 \ (S ∪ T)) ⊆ layer2 E (eS i).1 :=
      union_subset (union_subset inter_subset_left inter_subset_left) sdiff_subset
    have htot := card_le_card hall_sub
    rw [card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12] at htot
    omega
  -- Lower bound on |L2_U(i)| for any w ∈ B i: r ≤ dT w + |L2_U(i)|
  have hL2U_lower : ∀ i : Fin r, ∀ w ∈ L.B i,
      r ≤ dT w + (layer2 E (eS i).1 \ (S ∪ T)).card := by
    intro i w hw
    have hsub : outN E (eT w).1 \ T ⊆ layer2 E (eS i).1 \ (S ∪ T) := by
      intro z hz
      obtain ⟨hzw, hznT⟩ := mem_sdiff.mp hz
      have hwz : E (eT w).1 z := (mem_filter.mp hzw).2
      have hznS : z ∉ S := fun hzS => hno_back (eT w).1 (eT w).2 z hzS hwz
      have hne : z ≠ (eS i).1 := fun h => hznS (h ▸ (eS i).2)
      have hnotE : ¬ E (eS i).1 z := fun h => by
        have hm := hS_out_sub (eS i).1 (eS i).2 (mem_filter.mpr ⟨mem_univ z, h⟩)
        rcases mem_union.mp hm with hS' | hT'
        · exact hznS hS'
        · exact hznT hT'
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ z, hne, hnotE, (eT w).1,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, hwz⟩, ?_⟩
      intro hST
      rcases mem_union.mp hST with hS' | hT'
      · exact hznS hS'
      · exact hznT hT'
    have hdT_eq : dT w = (outN E (eT w).1 ∩ T).card := by
      let f : Fin (r + e2) → V := fun z => (eT z).1
      have himg : (univ.filter (fun z => eTrel w z)).image f = outN E (eT w).1 ∩ T := by
        ext z
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, outN, f, T, eTrel]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨hj, (eT j).2⟩
        · rintro ⟨hE, hT'⟩; exact ⟨eT.symm ⟨z, hT'⟩, by simpa using hE, by simp⟩
      unfold dT
      rw [← himg, card_image_of_injective _ (fun a b h => eT.injective (Subtype.ext h))]
    have hsplit : (outN E (eT w).1 ∩ T).card + (outN E (eT w).1 \ T).card = r := by
      rw [card_inter_add_card_sdiff, hreg]
    have hle := card_le_card hsub
    omega
  -- Exact Step 1 identity per vertex i ∈ Fin r:
  have hStep1_i : ∀ i : Fin r,
      r * (L.A i).card + ∑ w ∈ L.B i, (L.B i |>.filter (fun z => eTrel w z)).card =
      internalArcs E (eS i).1 +
        (∑ x ∈ L.A i, (L.A x \ L.A i).card) +
        (∑ x ∈ L.A i, (L.B x \ L.B i).card) := by
    intro i
    -- Decompose internalArcs E (eS i) over x ∈ outN E (eS i) = (A i mapped) ⊔ (B i mapped)
    let fS : Fin r → V := fun j => (eS j).1
    let fT : Fin (r + e2) → V := fun j => (eT j).1
    have hfS_inj : Function.Injective fS := fun a b h => eS.injective (Subtype.ext h)
    have hfT_inj : Function.Injective fT := fun a b h => eT.injective (Subtype.ext h)
    have hAimg : (L.A i).image fS = outN E (eS i).1 ∩ S := by
      ext w
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, outN, fS, S, L, Af]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (mem_filter.mp (eS j).2).2⟩,
        fun ⟨hE, hS'⟩ =>
          let hwmem : w ∈ outN E v := mem_filter.mpr ⟨mem_univ w, hS'⟩
          let hval : (eS (eS.symm ⟨w, hwmem⟩)).1 = w := congrArg Subtype.val (eS.apply_symm_apply ⟨w, hwmem⟩)
          ⟨eS.symm ⟨w, hwmem⟩, hval.symm ▸ hE, hval⟩⟩
    have hBimg : (L.B i).image fT = outN E (eS i).1 ∩ T := by
      ext w
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, outN, fT, T, L, Bf]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (eT j).2⟩,
        fun ⟨hE, hT'⟩ => ⟨eT.symm ⟨w, hT'⟩, by simpa using hE, by simp⟩⟩
    have hdisjAB : Disjoint ((L.A i).image fS) ((L.B i).image fT) := by
      rw [hAimg, hBimg]
      exact disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hunionAB : (L.A i).image fS ∪ (L.B i).image fT = outN E (eS i).1 := by
      rw [hAimg, hBimg, ← inter_union_distrib_left]
      exact inter_eq_left.mpr (hS_out_sub (eS i).1 (eS i).2)
    have hint_split : internalArcs E (eS i).1 =
        (∑ x ∈ L.A i, (outN E (eS x).1 ∩ outN E (eS i).1).card) +
        (∑ w ∈ L.B i, (outN E (eT w).1 ∩ outN E (eS i).1).card) := by
      unfold internalArcs
      rw [← hunionAB, sum_union hdisjAB, sum_image (fun a _ b _ h => hfS_inj h),
        sum_image (fun a _ b _ h => hfT_inj h)]
    have hB_part : ∀ w ∈ L.B i,
        (outN E (eT w).1 ∩ outN E (eS i).1).card = ((L.B i).filter (fun z => eTrel w z)).card := by
      intro w _
      have himg : ((L.B i).filter (fun z => eTrel w z)).image fT = outN E (eT w).1 ∩ outN E (eS i).1 := by
        ext z
        simp only [mem_image, mem_filter, mem_inter, outN, mem_univ, true_and, fT, eTrel, L, Bf]
        constructor
        · rintro ⟨j, ⟨hjB, hwj⟩, rfl⟩; exact ⟨hwj, hjB⟩
        · rintro ⟨hwz, hiz⟩
          have hzT : z ∈ T := by
            rcases mem_union.mp (hS_out_sub (eS i).1 (eS i).2 (mem_filter.mpr ⟨mem_univ z, hiz⟩)) with hS' | hT'
            · exact (hno_back (eT w).1 (eT w).2 z hS' hwz).elim
            · exact hT'
          exact ⟨eT.symm ⟨z, hzT⟩, ⟨by simpa using hiz, by simpa using hwz⟩, by simp⟩
      rw [← himg, card_image_of_injective _ hfT_inj]
    have hA_part : ∀ x ∈ L.A i,
        (outN E (eS x).1 ∩ outN E (eS i).1).card + (L.A x \ L.A i).card + (L.B x \ L.B i).card = r := by
      intro x _
      have h1 : (outN E (eS x).1 ∩ outN E (eS i).1).card =
          (L.A x ∩ L.A i).card + (L.B x ∩ L.B i).card := by
        have hdisj : Disjoint ((L.A x ∩ L.A i).image fS) ((L.B x ∩ L.B i).image fT) :=
          disjoint_left.mpr (fun z h1 h2 => by
            obtain ⟨a, _, rfl⟩ := mem_image.mp h1
            obtain ⟨b, _, hb⟩ := mem_image.mp h2
            dsimp [fS, fT] at hb
            exact disjoint_left.mp hST_disj (eS a).2 (hb ▸ (eT b).2))
        have himg : (L.A x ∩ L.A i).image fS ∪ (L.B x ∩ L.B i).image fT =
            outN E (eS x).1 ∩ outN E (eS i).1 := by
          ext z
          simp only [mem_union, mem_image, mem_inter, outN, mem_filter, mem_univ, true_and, fS, fT, L, Af, Bf]
          constructor
          · rintro (⟨a, ⟨h1, h2⟩, rfl⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨hxz, hiz⟩
            rcases mem_union.mp (hS_out_sub (eS i).1 (eS i).2 (mem_filter.mpr ⟨mem_univ z, hiz⟩)) with hS' | hT'
            · have hval : (eS (eS.symm ⟨z, hS'⟩)).1 = z := congrArg Subtype.val (eS.apply_symm_apply ⟨z, hS'⟩)
              exact Or.inl ⟨eS.symm ⟨z, hS'⟩, ⟨hval.symm ▸ hxz, hval.symm ▸ hiz⟩, hval⟩
            · have hval : (eT (eT.symm ⟨z, hT'⟩)).1 = z := congrArg Subtype.val (eT.apply_symm_apply ⟨z, hT'⟩)
              exact Or.inr ⟨eT.symm ⟨z, hT'⟩, ⟨hval.symm ▸ hxz, hval.symm ▸ hiz⟩, hval⟩
        rw [← himg, card_union_of_disjoint hdisj,
          card_image_of_injective _ hfS_inj, card_image_of_injective _ hfT_inj]
      have hA_split : (L.A x ∩ L.A i).card + (L.A x \ L.A i).card = (L.A x).card :=
        card_inter_add_card_sdiff _ _
      have hB_split : (L.B x ∩ L.B i).card + (L.B x \ L.B i).card = (L.B x).card :=
        card_inter_add_card_sdiff _ _
      have hdeg := L.deg_eq x
      omega
    rw [hint_split, sum_congr rfl hB_part]
    have hsumA :
        (∑ x ∈ L.A i, (outN E (eS x).1 ∩ outN E (eS i).1).card) +
        (∑ x ∈ L.A i, (L.A x \ L.A i).card) +
        (∑ x ∈ L.A i, (L.B x \ L.B i).card) = r * (L.A i).card := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc
        ∑ x ∈ L.A i, ((outN E (eS x).1 ∩ outN E (eS i).1).card + (L.A x \ L.A i).card + (L.B x \ L.B i).card)
            = ∑ _x ∈ L.A i, r := sum_congr rfl hA_part
        _ = (L.A i).card * r := by rw [sum_const, smul_eq_mul]
        _ = r * (L.A i).card := mul_comm _ _
    omega
  -- Step 2: 2-line Magic Lemma: |L2S i| + |Cminus i| ≥ |A i|
  have hMagic : ∀ i : Fin r, (L.A i).card ≤ (L2S i).card + (L.Cminus i).card := by
    intro i
    rcases (L.A i).eq_empty_or_nonempty with hEmp | hNe
    · rw [hEmp, card_empty]; exact Nat.zero_le _
    · let xStar := (L.A i).max' hNe
      have hxStar : xStar ∈ L.A i := max'_mem _ hNe
      have hA_sub : L.A xStar ⊆ L2S i := by
        intro y hy
        refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨xStar, hxStar, hy⟩, ?_⟩
        intro hyA
        exact not_lt_of_ge (le_max' (L.A i) y hyA) (L.A_top xStar y hy)
      have hB_sub : L.B xStar ⊆ L.B i ∪ L.Cminus i := by
        intro z hz
        by_cases hzi : z ∈ L.B i
        · exact mem_union_left _ hzi
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨xStar, hxStar, hz⟩, hzi⟩)
      have hdisj : Disjoint (L.B i) (L.Cminus i) :=
        disjoint_left.mpr (fun z h1 h2 => (mem_sdiff.mp h2).2 h1)
      have h1 := card_le_card hA_sub
      have h2 := card_le_card hB_sub
      rw [card_union_of_disjoint hdisj] at h2
      have hd1 := L.deg_eq i
      have hd2 := L.deg_eq xStar
      omega
  -- Step 2b: r*|L2S i| - ∑_{x ∈ A i} |A x \ A i| ≥ |B i| * |L2S i|
  have hL2S_surplus : ∀ i : Fin r,
      (L.B i).card * (L2S i).card + ∑ x ∈ L.A i, (L.A x \ L.A i).card ≤ r * (L2S i).card := by
    intro i
    have hle : ∀ x ∈ L.A i, (L.A x \ L.A i).card ≤ (L2S i).card := by
      intro x hx
      apply card_le_card
      intro y hy
      obtain ⟨hyx, hyni⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, hyx⟩, hyni⟩
    have hsum : ∑ x ∈ L.A i, (L.A x \ L.A i).card ≤ (L.A i).card * (L2S i).card := by
      calc
        _ ≤ ∑ _x ∈ L.A i, (L2S i).card := sum_le_sum hle
        _ = (L.A i).card * (L2S i).card := by rw [sum_const, smul_eq_mul]
    have hdeg := L.deg_eq i
    have hmul : (L.A i).card * (L2S i).card + (L.B i).card * (L2S i).card = r * (L2S i).card := by
      rw [← add_mul, hdeg]
    omega
  -- Step 3a: Expand r*|L2T i| - ∑_{x ∈ A i} |B x \ B i|
  have hL2T_expand : ∀ i : Fin r,
      (L.B i).card * (L.Cminus i).card +
        (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
        r * ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)).card +
        (∑ x ∈ L.A i, (L.B x \ L.B i).card) =
      r * (L2T i).card := by
    intro i
    have hdisj : Disjoint (L.Cminus i) ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)) :=
      disjoint_left.mpr (fun z h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 h1)
    have hcard_L2T : (L2T i).card = (L.Cminus i).card +
        ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)).card :=
      card_union_of_disjoint hdisj
    have hswap : ∑ x ∈ L.A i, (L.B x \ L.B i).card =
        ∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∈ L.B x)).card := by
      have h1 : ∀ x ∈ L.A i, (L.B x \ L.B i).card =
          ∑ z ∈ L.Cminus i, if z ∈ L.B x then 1 else 0 := by
        intro x hx
        have hsub : L.B x \ L.B i ⊆ L.Cminus i := fun z hz =>
          mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_sdiff.mp hz).1⟩, (mem_sdiff.mp hz).2⟩
        rw [← sum_filter]
        have heq : (L.Cminus i).filter (fun z => z ∈ L.B x) = L.B x \ L.B i := by
          ext z
          simp only [mem_filter, mem_sdiff]
          exact ⟨fun ⟨hC, hzx⟩ => ⟨hzx, (mem_sdiff.mp hC).2⟩, fun hz => ⟨hsub (mem_sdiff.mpr hz), hz.1⟩⟩
        rw [heq, card_eq_sum_ones]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      symm
      rw [card_eq_sum_ones, sum_filter]
    have hC_sum :
        (L.B i).card * (L.Cminus i).card +
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∈ L.B x)).card) =
        r * (L.Cminus i).card := by
      have hcombine :
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∈ L.B x)).card) =
          (L.A i).card * (L.Cminus i).card := by
        rw [← sum_add_distrib]
        calc
          _ = ∑ _z ∈ L.Cminus i, (L.A i).card := sum_congr rfl (fun z _ => by
                have hpart : ((L.A i).filter (fun x => z ∈ L.B x)).card +
                    ((L.A i).filter (fun x => z ∉ L.B x)).card = (L.A i).card := by
                  convert card_filter_add_not (L.A i) (fun x => z ∈ L.B x)
                omega)
          _ = (L.Cminus i).card * (L.A i).card := by rw [sum_const, smul_eq_mul]
          _ = (L.A i).card * (L.Cminus i).card := mul_comm _ _
      have hdeg := L.deg_eq i
      have hmul : (L.A i).card * (L.Cminus i).card + (L.B i).card * (L.Cminus i).card =
          r * (L.Cminus i).card := by rw [← add_mul, hdeg]
      omega
    rw [hswap, hcard_L2T, mul_add]
    omega
  -- Step 3b: Eliminate Wmiss using dT w split for EVERY w ∈ B i!
  have hdT_split : ∀ i : Fin r, ∀ w ∈ L.B i,
      dT w ≤ ((L.B i ∪ L.Cminus i).filter (fun z => w < z ∧ eTrel w z)).card +
        ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card := by
    intro i w hw
    have hsub : univ.filter (fun z => eTrel w z) ⊆
        ((L.B i ∪ L.Cminus i).filter (fun z => w < z ∧ eTrel w z)) ∪
          ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)) := by
      intro z hz
      have hwz : eTrel w z := (mem_filter.mp hz).2
      have hlt : w < z := hT_top w z hwz
      by_cases hmem : z ∈ L.B i ∪ L.Cminus i
      · exact mem_union_left _ (mem_filter.mpr ⟨hmem, hlt, hwz⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨?_, w, hw, hwz⟩)
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, ?_⟩, ?_⟩
        · intro hB; exact hmem (mem_union_left _ hB)
        · intro hC; exact hmem (mem_union_right _ hC)
    exact (card_le_card hsub).trans (card_union_le _ _)
  -- Step 4–7: Obtain Hall injection σ and weights M from hall_core_bound!
  obtain ⟨σ, hσ_inj, hσ_mem⟩ := L.exists_hall_injection
  obtain ⟨M, hM_le, hM_eq, hCore⟩ := L.hall_core_bound σ hσ_inj hσ_mem
  -- Apply primal weight bound at {σ i, wMax i} for each i ∈ Fin r:
  have hprimal_i : ∀ i : Fin r,
      r * r ≤ r * (layer2 E (eS i).1 \ (S ∪ T)).card +
        r * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card +
        (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
          (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card) := by
    intro i
    have h1 := (hL2U_lower i (σ i) (hσ_mem i)).trans (Nat.add_le_add_right (hdT_split i (σ i) (hσ_mem i)) _)
    have h2 := (hL2U_lower i (L.wMax i) (L.wMax_mem i)).trans
      (Nat.add_le_add_right (hdT_split i (L.wMax i) (L.wMax_mem i)) _)
    have h2_clean : ((L.B i ∪ L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card =
        ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card := by
      congr 1
      ext z
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hB | hC, hlt, he⟩
        · exact (not_lt_of_ge (L.le_wMax hB) hlt).elim
        · exact ⟨hC, hlt, he⟩
      · rintro ⟨hC, hlt, he⟩
        exact ⟨Or.inr hC, hlt, he⟩
    rw [h2_clean] at h2
    have hm1 := Nat.mul_le_mul_left (M i) h1
    have hm2 := Nat.mul_le_mul_left (r - M i) h2
    have hsumM : M i + (r - M i) = r := Nat.add_sub_of_le (hM_le i)
    calc
      r * r = M i * r + (r - M i) * r := by rw [← add_mul, hsumM]
      _ ≤ M i * (((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
            ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card +
            (layer2 E (eS i).1 \ (S ∪ T)).card) +
          (r - M i) * (((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card +
            ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card +
            (layer2 E (eS i).1 \ (S ∪ T)).card) := Nat.add_le_add hm1 hm2
      _ = r * (layer2 E (eS i).1 \ (S ∪ T)).card +
            r * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card +
            (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
              (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card) := by
            have hd1 : M i * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card +
                (r - M i) * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card =
                r * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card := by
              rw [← add_mul, hsumM]
            have hd2 : M i * (layer2 E (eS i).1 \ (S ∪ T)).card +
                (r - M i) * (layer2 E (eS i).1 \ (S ∪ T)).card =
                r * (layer2 E (eS i).1 \ (S ∪ T)).card := by
              rw [← add_mul, hsumM]
            simp only [mul_add]
            omega
  -- Sum the weighted edge terms and compare against ∑_{w < z} C1(w, z) * eTrel(w, z) + hCore
  have hedge_sum :
      (∑ i : Fin r,
        (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
          (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card)) ≤
      (∑ i : Fin r, ∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) + L.R_AB := by
    have hEBB :
        (∑ i : Fin r, ∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) =
        ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          if eTrel w z then L.C1 w z else 0 := by
      have h1 : ∀ i : Fin r,
          (∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) =
          ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
            if eTrel w z ∧ w ∈ L.B i ∧ z ∈ L.B i then 1 else 0 := by
        intro i
        have hL : (∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) =
            ∑ w : Fin (r + e2), if w ∈ L.B i then ((L.B i).filter (fun z => eTrel w z)).card else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [hL]
        refine sum_congr rfl (fun w _ => ?_)
        by_cases hwi : w ∈ L.B i
        · have hcardL : ((L.B i).filter (fun z => eTrel w z)).card =
              ∑ z : Fin (r + e2), if z ∈ L.B i ∧ eTrel w z then 1 else 0 := by
            rw [card_eq_sum_ones, ← sum_filter]
            congr 1; ext z; simp [mem_filter]
          rw [ite_eq_left hwi, hcardL, sum_filter]
          refine sum_congr rfl (fun z _ => ?_)
          by_cases hzi : z ∈ L.B i <;> by_cases he : eTrel w z
          · have hlt := hT_top w z he
            simp [hwi, hzi, he, hlt]
          · simp [hwi, hzi, he]
          · simp [hwi, hzi, he]
          · simp [hwi, hzi, he]
        · rw [ite_eq_right hwi]
          symm
          exact sum_eq_zero (fun z _ => by simp [hwi])
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl (fun w _ => ?_)
      rw [sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases he : eTrel w z
      · rw [ite_eq_left he]
        unfold LayerIncidence.C1
        rw [card_eq_sum_ones, sum_filter]
        refine sum_congr rfl (fun i _ => by simp [he])
      · rw [ite_eq_right he]
        exact sum_eq_zero (fun i _ => by simp [he])
    have hLam_eq :
        (∑ i : Fin r,
          (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
            (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card)) =
        ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          if eTrel w z then
            ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
              (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u)))
          else 0 := by
      have h1 : ∀ i : Fin r,
          M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card =
          ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
            if eTrel w z ∧ σ i = w ∧ z ∈ L.B i ∪ L.Cminus i then M i else 0 := by
        intro i
        have honly : ∀ w : Fin (r + e2),
            (∑ z ∈ univ.filter (fun z => w < z),
              if eTrel w z ∧ σ i = w ∧ z ∈ L.B i ∪ L.Cminus i then M i else 0) =
            if w = σ i then M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card
            else 0 := by
          intro w
          by_cases hw : w = σ i
          · subst hw
            have hR : M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card =
                ∑ z : Fin (r + e2), if z ∈ L.B i ∪ L.Cminus i ∧ σ i < z ∧ eTrel (σ i) z then M i else 0 := by
              rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_filter]
              congr 1; ext z; simp [mem_filter]
            rw [ite_eq_left rfl, sum_filter, hR]
            refine sum_congr rfl (fun z _ => ?_)
            by_cases h1 : σ i < z <;> by_cases h2 : z ∈ L.B i ∪ L.Cminus i <;>
              by_cases h3 : eTrel (σ i) z <;> simp [h1, h2, h3]
          · rw [ite_eq_right hw]
            exact sum_eq_zero (fun z _ => by simp [Ne.symm hw])
        simp_rw [honly]
        simp
      have h2 : ∀ i : Fin r,
          (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card =
          ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
            if eTrel w z ∧ L.wMax i = w ∧ z ∈ L.Cminus i then (r - M i) else 0 := by
        intro i
        have honly : ∀ w : Fin (r + e2),
            (∑ z ∈ univ.filter (fun z => w < z),
              if eTrel w z ∧ L.wMax i = w ∧ z ∈ L.Cminus i then (r - M i) else 0) =
            if w = L.wMax i then (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card
            else 0 := by
          intro w
          by_cases hw : w = L.wMax i
          · subst hw
            have hR : (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card =
                ∑ z : Fin (r + e2), if z ∈ L.Cminus i ∧ L.wMax i < z ∧ eTrel (L.wMax i) z then r - M i else 0 := by
              rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_filter]
              congr 1; ext z; simp [mem_filter]
            rw [ite_eq_left rfl, sum_filter, hR]
            refine sum_congr rfl (fun z _ => ?_)
            by_cases h1 : L.wMax i < z <;> by_cases h2 : z ∈ L.Cminus i <;>
              by_cases h3 : eTrel (L.wMax i) z <;> simp [h1, h2, h3]
          · rw [ite_eq_right hw]
            exact sum_eq_zero (fun z _ => by simp [Ne.symm hw])
        simp_rw [honly]
        simp
      rw [sum_add_distrib]
      simp_rw [h1, h2]
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin r)))]
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun w _ => ?_)
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin r))), ← sum_add_distrib]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases he : eTrel w z
      · rw [ite_eq_left he, sum_filter, sum_filter]
        congr 1
        · refine sum_congr rfl (fun u _ => by simp [he])
        · refine sum_congr rfl (fun u _ => by simp [he])
      · rw [ite_eq_right he]
        have hz1 : (∑ u : Fin r, if eTrel w z ∧ σ u = w ∧ z ∈ L.B u ∪ L.Cminus u then M u else 0) = 0 :=
          sum_eq_zero (fun u _ => by simp [he])
        have hz2 : (∑ u : Fin r, if eTrel w z ∧ L.wMax u = w ∧ z ∈ L.Cminus u then r - M u else 0) = 0 :=
          sum_eq_zero (fun u _ => by simp [he])
        omega
    rw [hEBB, hLam_eq]
    have hpt_le : ∀ w z : Fin (r + e2),
        (if eTrel w z then
          ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
            (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u)))
        else 0) ≤
        (if eTrel w z then L.C1 w z else 0) +
        (((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
          (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) - L.C1 w z) := by
      intro w z
      by_cases he : eTrel w z
      · rw [ite_eq_left he, ite_eq_left he]; omega
      · rw [ite_eq_right he, ite_eq_right he]; omega
    have hsum_le :
        (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          if eTrel w z then
            ((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
              (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u)))
          else 0) ≤
        (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          if eTrel w z then L.C1 w z else 0) +
        (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          (((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
            (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) - L.C1 w z)) := by
      rw [← sum_add_distrib]
      refine sum_le_sum (fun w _ => ?_)
      rw [← sum_add_distrib]
      exact sum_le_sum (fun z _ => hpt_le w z)
    exact hsum_le.trans (Nat.add_le_add_left hCore _)
  -- Final assembly: combine all steps over i ∈ Fin r!
  have htv_eq : internalArcs E v = ∑ i : Fin r, (L.A i).card := by
    unfold internalArcs
    rw [← sum_coe_sort S, ← Equiv.sum_comp eS]
    refine sum_congr rfl (fun i _ => (hAf_card i).symm)
  have hsum_L2 : ∑ u ∈ S, (layer2 E u).card = ∑ i : Fin r, (layer2 E (eS i).1).card := by
    rw [← sum_coe_sort S, ← Equiv.sum_comp eS]
  have hsum_tu : ∑ u ∈ S, internalArcs E u = ∑ i : Fin r, internalArcs E (eS i).1 := by
    rw [← sum_coe_sort S, ← Equiv.sum_comp eS]
  have hr2e2_ge : ∑ i : Fin r, (L.B i).card * e2 ≤ r * r * e2 := by
    calc
      ∑ i : Fin r, (L.B i).card * e2
          ≤ ∑ _i : Fin r, r * e2 := sum_le_sum (fun i _ => Nat.mul_le_mul_right e2 (by have := L.deg_eq i; omega))
      _ = r * (r * e2) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ = r * r * e2 := by ring
  have hR_le :
      L.R_AB ≤
        (∑ i : Fin r, (L.B i).card * e2) +
        (∑ i : Fin r, (L.B i).card * (L2S i).card) +
        (∑ i : Fin r, (L.B i).card * (L.Cminus i).card) +
        (∑ i : Fin r, ∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) := by
    unfold LayerIncidence.R_AB
    have h1 : ∀ i : Fin r,
        (L.B i).card * ((r + e2) - (L.B i).card) ≤
          (L.B i).card * e2 + (L.B i).card * (L2S i).card + (L.B i).card * (L.Cminus i).card := by
      intro i
      have hM := hMagic i
      have hd := L.deg_eq i
      have hsub : (r + e2) - (L.B i).card = e2 + (L.A i).card := by omega
      rw [hsub, mul_add]
      have hm : (L.B i).card * (L.A i).card ≤ (L.B i).card * ((L2S i).card + (L.Cminus i).card) :=
        Nat.mul_le_mul_left _ hM
      rw [mul_add] at hm
      omega
    have hsum1 := sum_le_sum (fun i (_ : i ∈ univ) => h1 i)
    simp only [sum_add_distrib] at hsum1
    omega
  have hsum_primal := sum_le_sum (fun i (_ : i ∈ univ) => hprimal_i i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_primal
  have hsum_L2_low := sum_le_sum (fun i (_ : i ∈ univ) => Nat.mul_le_mul_left r (hL2_lower i))
  simp only [mul_add, sum_add_distrib] at hsum_L2_low
  have hsum_Step1 :
      r * (∑ i : Fin r, (L.A i).card) +
        (∑ i : Fin r, ∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) =
      (∑ i : Fin r, internalArcs E (eS i).1) +
        (∑ i : Fin r, ∑ x ∈ L.A i, (L.A x \ L.A i).card) +
        (∑ i : Fin r, ∑ x ∈ L.A i, (L.B x \ L.B i).card) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hStep1_i i)
  have hsum_L2S := sum_le_sum (fun i (_ : i ∈ univ) => hL2S_surplus i)
  simp only [sum_add_distrib] at hsum_L2S
  have hsum_L2T :
      (∑ i : Fin r, (L.B i).card * (L.Cminus i).card) +
        (∑ i : Fin r, ∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
        (∑ i : Fin r, r * ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)).card) +
        (∑ i : Fin r, ∑ x ∈ L.A i, (L.B x \ L.B i).card) =
      ∑ i : Fin r, r * (L2T i).card := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hL2T_expand i)
  rw [show r * (r * r) = r * r * r by ring] at hsum_primal
  rw [sum_add_distrib] at hedge_sum
  have hL2_mul : r * (∑ i : Fin r, (layer2 E (eS i).1).card) =
      ∑ i : Fin r, r * (layer2 E (eS i).1).card := mul_sum _ _ _
  change r * internalArcs E v + r * r * r ≤
    r * r * e2 + r * (∑ u ∈ S, (layer2 E u).card) + ∑ u ∈ S, internalArcs E u
  rw [htv_eq, hsum_L2, hsum_tu]
  omega

/-- **Theorem H1.2+ (Source-in-`T` Back-Arc Local Conservation — All `r ≥ 1`, All `e2 ≥ 0`, 2-Cycle-Free Only):**
Let `(V, E)` be an `r`-out-regular digraph (`r ≥ 1`), and let `v ∈ V` have `S = N^+(v)` (`|S| = r`)
and `T = L_2(v)` (`|T| = r + e2`) with topological orderings `eS : Fin r ≃ S` and
`eT : Fin (r + e2) ≃ T`, no 2-cycles at `v`, and all back-arcs `E(T, S)`
leaving ONLY the source vertex `y* = eT 0 ∈ T` (`d^-_T(y*) = 0`), with no 2-cycles between `y*`
and `S` (`∀ u ∈ S, E y* u → ¬ E u y*`) — even allowing arbitrary directed 3-cycles `E(T, {v})`. Then:
  `r * internalArcs E v + r * r * r ≤ r * r * e2 + r * (∑ u ∈ outN E v, (layer2 E u).card) + ∑ u ∈ outN E v, internalArcs E u`. -/
theorem source_backarc_local_conservation
    (E : V → V → Prop) (r e2 : ℕ) (hr : 1 ≤ r) (v : V)
    (hreg : ∀ x : V, (outN E x).card = r)
    (hno_v : ∀ u ∈ outN E v, ¬ E u v)
    (eS : Fin r ≃ outN E v)
    (eT : Fin (r + e2) ≃ layer2 E v)
    (hS_top : ∀ i j : Fin r, E (eS i).1 (eS j).1 → i < j)
    (hT_top : ∀ i j : Fin (r + e2), E (eT i).1 (eT j).1 → i < j)
    (hback_only_zero : ∀ w : Fin (r + e2), w.1 ≠ 0 → ∀ u ∈ outN E v, ¬ E (eT w).1 u)
    (hno_2cyc_zero : ∀ u ∈ outN E v, E (eT ⟨0, by omega⟩).1 u → ¬ E u (eT ⟨0, by omega⟩).1) :
    r * internalArcs E v + r * r * r ≤
      r * r * e2 + r * (∑ u ∈ outN E v, (layer2 E u).card) +
        ∑ u ∈ outN E v, internalArcs E u := by
  let S := outN E v
  let T := layer2 E v
  let z0 : Fin (r + e2) := ⟨0, by omega⟩
  have hST_disj : Disjoint S T := disjoint_left.mpr (fun x hS hT =>
    (mem_filter.mp hT).2.2.1 (mem_filter.mp hS).2)
  have hS_out_sub : ∀ u ∈ S, outN E u ⊆ S ∪ T := by
    intro u hu w hw
    have huw : E u w := (mem_filter.mp hw).2
    by_cases hvw : E v w
    · exact mem_union_left T (mem_filter.mpr ⟨mem_univ w, hvw⟩)
    · apply mem_union_right S
      refine mem_filter.mpr ⟨mem_univ w, ?_, hvw, u, hu, huw⟩
      rintro rfl
      exact hno_v u hu huw
  let Af : Fin r → Finset (Fin r) := fun i => univ.filter (fun j => E (eS i).1 (eS j).1)
  let Bf : Fin r → Finset (Fin (r + e2)) := fun i => univ.filter (fun j => E (eS i).1 (eT j).1)
  have hAf_card : ∀ i : Fin r, (Af i).card = (outN E (eS i).1 ∩ S).card := by
    intro i
    let f : Fin r → V := fun j => (eS j).1
    have himg : (Af i).image f = outN E (eS i).1 ∩ S := by
      ext w
      simp only [mem_image, Af, mem_filter, mem_univ, true_and, mem_inter, outN, f, S]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (mem_filter.mp (eS j).2).2⟩,
        fun ⟨hew, hwS⟩ =>
          let hwmem : w ∈ outN E v := mem_filter.mpr ⟨mem_univ w, hwS⟩
          let hval : (eS (eS.symm ⟨w, hwmem⟩)).1 = w := congrArg Subtype.val (eS.apply_symm_apply ⟨w, hwmem⟩)
          ⟨eS.symm ⟨w, hwmem⟩, hval.symm ▸ hew, hval⟩⟩
    rw [← himg, card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h))]
  have hBf_card : ∀ i : Fin r, (Bf i).card = (outN E (eS i).1 ∩ T).card := by
    intro i
    let f : Fin (r + e2) → V := fun j => (eT j).1
    have himg : (Bf i).image f = outN E (eS i).1 ∩ T := by
      ext w
      simp only [mem_image, Bf, mem_filter, mem_univ, true_and, mem_inter, outN, f, T]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (eT j).2⟩,
        fun ⟨hew, hwT⟩ => ⟨eT.symm ⟨w, hwT⟩, by simpa using hew, by simp⟩⟩
    rw [← himg, card_image_of_injective _ (fun a b h => eT.injective (Subtype.ext h))]
  let L : LayerIncidence r e2 := {
    A := Af
    B := Bf
    A_top := fun i j hj => hS_top i j (mem_filter.mp hj).2
    deg_eq := fun i => by
      rw [hAf_card i, hBf_card i]
      have hunion : (outN E (eS i).1 ∩ S) ∪ (outN E (eS i).1 ∩ T) = outN E (eS i).1 := by
        rw [← inter_union_distrib_left]
        exact inter_eq_left.mpr (hS_out_sub (eS i).1 (eS i).2)
      have hdisj : Disjoint (outN E (eS i).1 ∩ S) (outN E (eS i).1 ∩ T) :=
        disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
      rw [← card_union_of_disjoint hdisj, hunion, hreg]
  }
  let F0 : Finset (Fin r) := univ.filter (fun j => E (eT z0).1 (eS j).1)
  let k := F0.card
  let L2Sfwd : Fin r → Finset (Fin r) := fun i => ((L.A i).biUnion L.A) \ L.A i
  let L2Sback : Fin r → Finset (Fin r) := fun i =>
    if z0 ∈ L.B i then F0 \ ({i} ∪ L.A i ∪ L2Sfwd i) else ∅
  let eTrel : Fin (r + e2) → Fin (r + e2) → Prop := fun w z => E (eT w).1 (eT z).1
  let dT : Fin (r + e2) → ℕ := fun w => (univ.filter (fun z => eTrel w z)).card
  let Wmiss : Fin r → Finset (Fin (r + e2)) := fun i => (univ \ L.B i) \ L.Cminus i
  let L2T : Fin r → Finset (Fin (r + e2)) := fun i =>
    L.Cminus i ∪ ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z))
  -- 2-cycle-free on z0: if z0 ∈ B i, then i ∉ F0
  have hi_not_F0 : ∀ i : Fin r, z0 ∈ L.B i → i ∉ F0 := by
    intro i hi hF
    exact hno_2cyc_zero (eS i).1 (eS i).2 (mem_filter.mp hF).2 (mem_filter.mp hi).2
  -- Disjoint union inside layer2 E (eS i): L2Sfwd ⊔ L2Sback ⊔ L2T ⊔ L2U
  have hL2_lower : ∀ i : Fin r,
      (L2Sfwd i).card + (L2Sback i).card + (L2T i).card + (layer2 E (eS i).1 \ (S ∪ T)).card ≤
        (layer2 E (eS i).1).card := by
    intro i
    let fS : Fin r → V := fun j => (eS j).1
    let fT : Fin (r + e2) → V := fun j => (eT j).1
    have hdisj_fb : Disjoint (L2Sfwd i) (L2Sback i) := disjoint_left.mpr (fun j h1 h2 => by
      dsimp [L2Sback] at h2
      split at h2
      · exact (mem_sdiff.mp h2).2 (mem_union_right _ h1)
      · exact (notMem_empty j h2).elim)
    have h1_sub : (L2Sfwd i ∪ L2Sback i).image fS ⊆ layer2 E (eS i).1 ∩ S := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rcases mem_union.mp hj with hf | hb
      · obtain ⟨hbi, hna⟩ := mem_sdiff.mp hf
        obtain ⟨t, ht, htj⟩ := mem_biUnion.mp hbi
        have hit : E (eS i).1 (eS t).1 := (mem_filter.mp ht).2
        have htjE : E (eS t).1 (eS j).1 := (mem_filter.mp htj).2
        have hij_lt : i < j := lt_trans (hS_top i t hit) (hS_top t j htjE)
        have hne : (eS j).1 ≠ (eS i).1 := fun h => ne_of_gt hij_lt (eS.injective (Subtype.ext h))
        have hnotE : ¬ E (eS i).1 (eS j).1 := fun h => hna (mem_filter.mpr ⟨mem_univ j, h⟩)
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, hnotE, (eS t).1,
          mem_filter.mpr ⟨mem_univ _, hit⟩, htjE⟩, (eS j).2⟩
      · dsimp [L2Sback] at hb
        split at hb
        · rename_i hz0B
          obtain ⟨hjF, hnot⟩ := mem_sdiff.mp hb
          have hne : (eS j).1 ≠ (eS i).1 := fun h =>
            hnot (by simp [eS.injective (Subtype.ext h)])
          have hnotE : ¬ E (eS i).1 (eS j).1 := fun h =>
            hnot (by simp [L, Af, h])
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, hnotE, (eT z0).1,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz0B).2⟩, (mem_filter.mp hjF).2⟩, (eS j).2⟩
        · exact (notMem_empty j hb).elim
    have h2_sub : (L2T i).image fT ⊆ layer2 E (eS i).1 ∩ T := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hnotB : j ∉ L.B i := by
        rcases mem_union.mp hj with hC | hW
        · exact (mem_sdiff.mp hC).2
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hW).1).1).2
      have hnotE : ¬ E (eS i).1 (eT j).1 := fun h => hnotB (mem_filter.mpr ⟨mem_univ j, h⟩)
      have hne : (eT j).1 ≠ (eS i).1 := fun h =>
        disjoint_left.mp hST_disj (eS i).2 (h ▸ (eT j).2)
      have hex : ∃ y ∈ outN E (eS i).1, E y (eT j).1 := by
        rcases mem_union.mp hj with hC | hW
        · obtain ⟨t, ht, htj⟩ := mem_biUnion.mp (mem_sdiff.mp hC).1
          exact ⟨(eS t).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩, (mem_filter.mp htj).2⟩
        · obtain ⟨w, hw, hwj⟩ := (mem_filter.mp hW).2
          exact ⟨(eT w).1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, hwj⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, hnotE, hex⟩, (eT j).2⟩
    have hc1 : (L2Sfwd i).card + (L2Sback i).card ≤ (layer2 E (eS i).1 ∩ S).card := by
      rw [← card_union_of_disjoint hdisj_fb,
        ← card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h))]
      exact card_le_card h1_sub
    have hc2 : (L2T i).card ≤ (layer2 E (eS i).1 ∩ T).card := by
      rw [← card_image_of_injective _ (fun a b h => eT.injective (Subtype.ext h))]
      exact card_le_card h2_sub
    have hdisj12 : Disjoint (layer2 E (eS i).1 ∩ S) (layer2 E (eS i).1 ∩ T) :=
      disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hdisj123 : Disjoint ((layer2 E (eS i).1 ∩ S) ∪ (layer2 E (eS i).1 ∩ T))
        (layer2 E (eS i).1 \ (S ∪ T)) :=
      disjoint_left.mpr (fun x h1 h2 => by
        have hnot := (mem_sdiff.mp h2).2
        rcases mem_union.mp h1 with hS' | hT'
        · exact hnot (mem_union_left T (mem_inter.mp hS').2)
        · exact hnot (mem_union_right S (mem_inter.mp hT').2))
    have hall_sub : ((layer2 E (eS i).1 ∩ S) ∪ (layer2 E (eS i).1 ∩ T)) ∪
        (layer2 E (eS i).1 \ (S ∪ T)) ⊆ layer2 E (eS i).1 :=
      union_subset (union_subset inter_subset_left inter_subset_left) sdiff_subset
    have htot := card_le_card hall_sub
    rw [card_union_of_disjoint hdisj123, card_union_of_disjoint hdisj12] at htot
    omega
  -- Out-degree to U for w ∈ B i: r ≤ dT w + (if w = z0 then k else 0) + |L2_U(i)|
  have hL2U_lower : ∀ i : Fin r, ∀ w ∈ L.B i,
      r ≤ dT w + (if w = z0 then k else 0) + (layer2 E (eS i).1 \ (S ∪ T)).card := by
    intro i w hw
    have hsub : outN E (eT w).1 \ (S ∪ T) ⊆ layer2 E (eS i).1 \ (S ∪ T) := by
      intro z hz
      obtain ⟨hzw, hznST⟩ := mem_sdiff.mp hz
      have hwz : E (eT w).1 z := (mem_filter.mp hzw).2
      have hznS : z ∉ S := fun h => hznST (mem_union_left T h)
      have hne : z ≠ (eS i).1 := fun h => hznS (h ▸ (eS i).2)
      have hnotE : ¬ E (eS i).1 z := fun h =>
        hznST (hS_out_sub (eS i).1 (eS i).2 (mem_filter.mpr ⟨mem_univ z, h⟩))
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ z, hne, hnotE, (eT w).1,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, hwz⟩, hznST⟩
    have hdT_eq : dT w = (outN E (eT w).1 ∩ T).card := by
      let f : Fin (r + e2) → V := fun z => (eT z).1
      have himg : (univ.filter (fun z => eTrel w z)).image f = outN E (eT w).1 ∩ T := by
        ext z
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, outN, f, T, eTrel]
        exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (eT j).2⟩,
          fun ⟨hE, hT'⟩ => ⟨eT.symm ⟨z, hT'⟩, by simpa using hE, by simp⟩⟩
      unfold dT
      rw [← himg, card_image_of_injective _ (fun a b h => eT.injective (Subtype.ext h))]
    have hdS_eq : (if w = z0 then k else 0) = (outN E (eT w).1 ∩ S).card := by
      by_cases hw0 : w = z0
      · subst hw0
        rw [ite_eq_left rfl]
        let f : Fin r → V := fun j => (eS j).1
        have himg : F0.image f = outN E (eT z0).1 ∩ S := by
          ext z
          simp only [mem_image, F0, mem_filter, mem_univ, true_and, mem_inter, outN, f, S]
          exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (mem_filter.mp (eS j).2).2⟩,
            fun ⟨hE, hS'⟩ =>
              let hzmem : z ∈ outN E v := mem_filter.mpr ⟨mem_univ z, hS'⟩
              let hval : (eS (eS.symm ⟨z, hzmem⟩)).1 = z := congrArg Subtype.val (eS.apply_symm_apply ⟨z, hzmem⟩)
              ⟨eS.symm ⟨z, hzmem⟩, hval.symm ▸ hE, hval⟩⟩
        dsimp [k]
        rw [← himg, card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h))]
      · rw [ite_eq_right hw0]
        symm
        rw [card_eq_zero]
        ext z
        simp only [mem_inter, outN, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
        intro hE hzS
        exact hback_only_zero w (fun h => hw0 (Fin.ext h)) z hzS hE
    have hdisj : Disjoint (outN E (eT w).1 ∩ S) (outN E (eT w).1 ∩ T) :=
      disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hsplit : (outN E (eT w).1 ∩ (S ∪ T)).card + (outN E (eT w).1 \ (S ∪ T)).card = r := by
      rw [card_inter_add_card_sdiff, hreg]
    have hinter : (outN E (eT w).1 ∩ (S ∪ T)).card = (outN E (eT w).1 ∩ S).card + (outN E (eT w).1 ∩ T).card := by
      rw [inter_union_distrib_left, card_union_of_disjoint hdisj]
    have hle := card_le_card hsub
    omega
  -- Also record dT z0 + k ≤ r directly!
  have hdT0_cap : dT z0 + k ≤ r := by
    let fT : Fin (r + e2) → V := fun z => (eT z).1
    let fS : Fin r → V := fun j => (eS j).1
    have h1 : (univ.filter (fun z => eTrel z0 z)).image fT = outN E (eT z0).1 ∩ T := by
      ext z
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, outN, fT, T, eTrel]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (eT j).2⟩,
        fun ⟨hE, hT'⟩ => ⟨eT.symm ⟨z, hT'⟩, by simpa using hE, by simp⟩⟩
    have h2 : F0.image fS = outN E (eT z0).1 ∩ S := by
      ext z
      simp only [mem_image, F0, mem_filter, mem_univ, true_and, mem_inter, outN, fS, S]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (mem_filter.mp (eS j).2).2⟩,
        fun ⟨hE, hS'⟩ =>
          let hzmem : z ∈ outN E v := mem_filter.mpr ⟨mem_univ z, hS'⟩
          let hval : (eS (eS.symm ⟨z, hzmem⟩)).1 = z := congrArg Subtype.val (eS.apply_symm_apply ⟨z, hzmem⟩)
          ⟨eS.symm ⟨z, hzmem⟩, hval.symm ▸ hE, hval⟩⟩
    have hdisj : Disjoint (outN E (eT z0).1 ∩ T) (outN E (eT z0).1 ∩ S) :=
      disjoint_left.mpr (fun x h1' h2' => disjoint_left.mp hST_disj (mem_inter.mp h2').2 (mem_inter.mp h1').2)
    have hsub : (outN E (eT z0).1 ∩ T) ∪ (outN E (eT z0).1 ∩ S) ⊆ outN E (eT z0).1 :=
      union_subset inter_subset_left inter_subset_left
    have hc1 : dT z0 = (outN E (eT z0).1 ∩ T).card := by
      unfold dT; rw [← h1, card_image_of_injective _ (fun a b h => eT.injective (Subtype.ext h))]
    have hc2 : k = (outN E (eT z0).1 ∩ S).card := by
      dsimp [k]; rw [← h2, card_image_of_injective _ (fun a b h => eS.injective (Subtype.ext h))]
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hreg] at hle
    omega
  -- Exact Step 1 identity with the extra |F0 ∩ A i| * 1_{z0 ∈ B i} credit retained!
  have hStep1_i : ∀ i : Fin r,
      r * (L.A i).card +
        (∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) +
        (if z0 ∈ L.B i then (F0 ∩ L.A i).card else 0) =
      internalArcs E (eS i).1 +
        (∑ x ∈ L.A i, (L.A x \ L.A i).card) +
        (∑ x ∈ L.A i, (L.B x \ L.B i).card) := by
    intro i
    let fS : Fin r → V := fun j => (eS j).1
    let fT : Fin (r + e2) → V := fun j => (eT j).1
    have hfS_inj : Function.Injective fS := fun a b h => eS.injective (Subtype.ext h)
    have hfT_inj : Function.Injective fT := fun a b h => eT.injective (Subtype.ext h)
    have hAimg : (L.A i).image fS = outN E (eS i).1 ∩ S := by
      ext w
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, outN, fS, S, L, Af]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (mem_filter.mp (eS j).2).2⟩,
        fun ⟨hE, hS'⟩ =>
          let hwmem : w ∈ outN E v := mem_filter.mpr ⟨mem_univ w, hS'⟩
          let hval : (eS (eS.symm ⟨w, hwmem⟩)).1 = w := congrArg Subtype.val (eS.apply_symm_apply ⟨w, hwmem⟩)
          ⟨eS.symm ⟨w, hwmem⟩, hval.symm ▸ hE, hval⟩⟩
    have hBimg : (L.B i).image fT = outN E (eS i).1 ∩ T := by
      ext w
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter, outN, fT, T, L, Bf]
      exact ⟨fun ⟨j, hj, heq⟩ => heq ▸ ⟨hj, (eT j).2⟩,
        fun ⟨hE, hT'⟩ => ⟨eT.symm ⟨w, hT'⟩, by simpa using hE, by simp⟩⟩
    have hdisjAB : Disjoint ((L.A i).image fS) ((L.B i).image fT) := by
      rw [hAimg, hBimg]
      exact disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hunionAB : (L.A i).image fS ∪ (L.B i).image fT = outN E (eS i).1 := by
      rw [hAimg, hBimg, ← inter_union_distrib_left]
      exact inter_eq_left.mpr (hS_out_sub (eS i).1 (eS i).2)
    have hint_split : internalArcs E (eS i).1 =
        (∑ x ∈ L.A i, (outN E (eS x).1 ∩ outN E (eS i).1).card) +
        (∑ w ∈ L.B i, (outN E (eT w).1 ∩ outN E (eS i).1).card) := by
      unfold internalArcs
      rw [← hunionAB, sum_union hdisjAB, sum_image (fun a _ b _ h => hfS_inj h),
        sum_image (fun a _ b _ h => hfT_inj h)]
    have hB_part : ∀ w ∈ L.B i,
        (outN E (eT w).1 ∩ outN E (eS i).1).card =
          ((L.B i).filter (fun z => eTrel w z)).card +
            (if w = z0 then (F0 ∩ L.A i).card else 0) := by
      intro w _
      have hdisj : Disjoint (outN E (eT w).1 ∩ outN E (eS i).1 ∩ T)
          (outN E (eT w).1 ∩ outN E (eS i).1 ∩ S) :=
        disjoint_left.mpr (fun x h1 h2 => disjoint_left.mp hST_disj (mem_inter.mp h2).2 (mem_inter.mp h1).2)
      have hunion : (outN E (eT w).1 ∩ outN E (eS i).1 ∩ T) ∪
          (outN E (eT w).1 ∩ outN E (eS i).1 ∩ S) = outN E (eT w).1 ∩ outN E (eS i).1 := by
        rw [← inter_union_distrib_left]
        refine inter_eq_left.mpr (fun z hz => ?_)
        rw [union_comm]
        exact hS_out_sub (eS i).1 (eS i).2 (mem_inter.mp hz).2
      have hT_eq : ((L.B i).filter (fun z => eTrel w z)).card =
          (outN E (eT w).1 ∩ outN E (eS i).1 ∩ T).card := by
        have himg : ((L.B i).filter (fun z => eTrel w z)).image fT =
            outN E (eT w).1 ∩ outN E (eS i).1 ∩ T := by
          ext z
          simp only [mem_image, mem_filter, mem_inter, outN, mem_univ, true_and, fT, eTrel, L, Bf]
          exact ⟨fun ⟨j, ⟨hjB, hwj⟩, heq⟩ => heq ▸ ⟨⟨hwj, hjB⟩, (eT j).2⟩,
            fun ⟨⟨hwz, hiz⟩, hzT⟩ => ⟨eT.symm ⟨z, hzT⟩, ⟨by simpa using hiz, by simpa using hwz⟩, by simp⟩⟩
        rw [← himg, card_image_of_injective _ hfT_inj]
      have hS_eq : (if w = z0 then (F0 ∩ L.A i).card else 0) =
          (outN E (eT w).1 ∩ outN E (eS i).1 ∩ S).card := by
        by_cases hw0 : w = z0
        · subst hw0
          rw [ite_eq_left rfl]
          have himg : (F0 ∩ L.A i).image fS = outN E (eT z0).1 ∩ outN E (eS i).1 ∩ S := by
            ext z
            simp only [mem_image, mem_inter, F0, mem_filter, mem_univ, true_and, outN, fS, S, L, Af]
            exact ⟨fun ⟨j, ⟨hF, hA⟩, heq⟩ => heq ▸ ⟨⟨hF, hA⟩, (mem_filter.mp (eS j).2).2⟩,
              fun ⟨⟨h0z, hiz⟩, hzS⟩ =>
                let hzmem : z ∈ outN E v := mem_filter.mpr ⟨mem_univ z, hzS⟩
                let hval : (eS (eS.symm ⟨z, hzmem⟩)).1 = z := congrArg Subtype.val (eS.apply_symm_apply ⟨z, hzmem⟩)
                ⟨eS.symm ⟨z, hzmem⟩, ⟨hval.symm ▸ h0z, hval.symm ▸ hiz⟩, hval⟩⟩
          rw [← himg, card_image_of_injective _ hfS_inj]
        · rw [ite_eq_right hw0]
          symm
          rw [card_eq_zero]
          ext z
          simp only [mem_inter, outN, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
          intro hE hzS
          exact hback_only_zero w (fun h => hw0 (Fin.ext h)) z hzS hE.1
      rw [← hunion, card_union_of_disjoint hdisj, hT_eq, hS_eq]
    have hA_part : ∀ x ∈ L.A i,
        (outN E (eS x).1 ∩ outN E (eS i).1).card + (L.A x \ L.A i).card + (L.B x \ L.B i).card = r := by
      intro x _
      have h1 : (outN E (eS x).1 ∩ outN E (eS i).1).card =
          (L.A x ∩ L.A i).card + (L.B x ∩ L.B i).card := by
        have hdisj : Disjoint ((L.A x ∩ L.A i).image fS) ((L.B x ∩ L.B i).image fT) :=
          disjoint_left.mpr (fun z h1 h2 => by
            obtain ⟨a, _, rfl⟩ := mem_image.mp h1
            obtain ⟨b, _, hb⟩ := mem_image.mp h2
            dsimp [fS, fT] at hb
            exact disjoint_left.mp hST_disj (eS a).2 (hb ▸ (eT b).2))
        have himg : (L.A x ∩ L.A i).image fS ∪ (L.B x ∩ L.B i).image fT =
            outN E (eS x).1 ∩ outN E (eS i).1 := by
          ext z
          simp only [mem_union, mem_image, mem_inter, outN, mem_filter, mem_univ, true_and, fS, fT, L, Af, Bf]
          constructor
          · rintro (⟨a, ⟨h1, h2⟩, rfl⟩ | ⟨b, ⟨h1, h2⟩, rfl⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨hxz, hiz⟩
            rcases mem_union.mp (hS_out_sub (eS i).1 (eS i).2 (mem_filter.mpr ⟨mem_univ z, hiz⟩)) with hS' | hT'
            · have hval : (eS (eS.symm ⟨z, hS'⟩)).1 = z := congrArg Subtype.val (eS.apply_symm_apply ⟨z, hS'⟩)
              exact Or.inl ⟨eS.symm ⟨z, hS'⟩, ⟨hval.symm ▸ hxz, hval.symm ▸ hiz⟩, hval⟩
            · have hval : (eT (eT.symm ⟨z, hT'⟩)).1 = z := congrArg Subtype.val (eT.apply_symm_apply ⟨z, hT'⟩)
              exact Or.inr ⟨eT.symm ⟨z, hT'⟩, ⟨hval.symm ▸ hxz, hval.symm ▸ hiz⟩, hval⟩
        rw [← himg, card_union_of_disjoint hdisj,
          card_image_of_injective _ hfS_inj, card_image_of_injective _ hfT_inj]
      have hA_split := card_inter_add_card_sdiff (L.A x) (L.A i)
      have hB_split := card_inter_add_card_sdiff (L.B x) (L.B i)
      have hdeg := L.deg_eq x
      omega
    have hsumB_extra :
        (∑ w ∈ L.B i, if w = z0 then (F0 ∩ L.A i).card else 0) =
          if z0 ∈ L.B i then (F0 ∩ L.A i).card else 0 := by
      simp
    rw [hint_split, sum_congr rfl hB_part, sum_add_distrib, hsumB_extra]
    have hsumA :
        (∑ x ∈ L.A i, (outN E (eS x).1 ∩ outN E (eS i).1).card) +
        (∑ x ∈ L.A i, (L.A x \ L.A i).card) +
        (∑ x ∈ L.A i, (L.B x \ L.B i).card) = r * (L.A i).card := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc
        _ = ∑ _x ∈ L.A i, r := sum_congr rfl hA_part
        _ = (L.A i).card * r := by rw [sum_const, smul_eq_mul]
        _ = r * (L.A i).card := mul_comm _ _
    omega
  -- Step 2 Magic Lemma & Step 2b & Step 3a & Step 3b (identical to H1.1, keeping unused credits!)
  have hMagic : ∀ i : Fin r, (L.A i).card ≤ (L2Sfwd i).card + (L.Cminus i).card := by
    intro i
    rcases (L.A i).eq_empty_or_nonempty with hEmp | hNe
    · rw [hEmp, card_empty]; exact Nat.zero_le _
    · let xStar := (L.A i).max' hNe
      have hxStar : xStar ∈ L.A i := max'_mem _ hNe
      have hA_sub : L.A xStar ⊆ L2Sfwd i := fun y hy =>
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨xStar, hxStar, hy⟩,
          fun hyA => not_lt_of_ge (le_max' (L.A i) y hyA) (L.A_top xStar y hy)⟩
      have hB_sub : L.B xStar ⊆ L.B i ∪ L.Cminus i := fun z hz => by
        by_cases hzi : z ∈ L.B i
        · exact mem_union_left _ hzi
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨xStar, hxStar, hz⟩, hzi⟩)
      have hdisj : Disjoint (L.B i) (L.Cminus i) :=
        disjoint_left.mpr (fun z h1 h2 => (mem_sdiff.mp h2).2 h1)
      have h1 := card_le_card hA_sub
      have h2 := card_le_card hB_sub
      rw [card_union_of_disjoint hdisj] at h2
      have hd1 := L.deg_eq i; have hd2 := L.deg_eq xStar
      omega
  have hL2S_surplus : ∀ i : Fin r,
      (L.B i).card * (L2Sfwd i).card + ∑ x ∈ L.A i, (L.A x \ L.A i).card ≤ r * (L2Sfwd i).card := by
    intro i
    have hsum : ∑ x ∈ L.A i, (L.A x \ L.A i).card ≤ (L.A i).card * (L2Sfwd i).card := by
      calc
        _ ≤ ∑ _x ∈ L.A i, (L2Sfwd i).card := sum_le_sum (fun x hx => card_le_card (fun y hy =>
              mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_sdiff.mp hy).1⟩, (mem_sdiff.mp hy).2⟩))
        _ = (L.A i).card * (L2Sfwd i).card := by rw [sum_const, smul_eq_mul]
    have hdeg := L.deg_eq i
    have hmul : (L.A i).card * (L2Sfwd i).card + (L.B i).card * (L2Sfwd i).card = r * (L2Sfwd i).card := by
      rw [← add_mul, hdeg]
    omega
  have hL2T_expand : ∀ i : Fin r,
      (L.B i).card * (L.Cminus i).card +
        (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
        r * ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)).card +
        (∑ x ∈ L.A i, (L.B x \ L.B i).card) =
      r * (L2T i).card := by
    intro i
    have hdisj : Disjoint (L.Cminus i) ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)) :=
      disjoint_left.mpr (fun z h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 h1)
    have hcard_L2T : (L2T i).card = (L.Cminus i).card +
        ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)).card := card_union_of_disjoint hdisj
    have hswap : ∑ x ∈ L.A i, (L.B x \ L.B i).card =
        ∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∈ L.B x)).card := by
      have h1 : ∀ x ∈ L.A i, (L.B x \ L.B i).card = ∑ z ∈ L.Cminus i, if z ∈ L.B x then 1 else 0 := by
        intro x hx
        have hsub : L.B x \ L.B i ⊆ L.Cminus i := fun z hz =>
          mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, (mem_sdiff.mp hz).1⟩, (mem_sdiff.mp hz).2⟩
        rw [← sum_filter]
        have heq : (L.Cminus i).filter (fun z => z ∈ L.B x) = L.B x \ L.B i := by
          ext z; simp only [mem_filter, mem_sdiff]
          exact ⟨fun ⟨hC, hzx⟩ => ⟨hzx, (mem_sdiff.mp hC).2⟩, fun hz => ⟨hsub (mem_sdiff.mpr hz), hz.1⟩⟩
        rw [heq, card_eq_sum_ones]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl (fun z _ => by symm; rw [card_eq_sum_ones, sum_filter])
    have hC_sum :
        (L.B i).card * (L.Cminus i).card +
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∈ L.B x)).card) =
        r * (L.Cminus i).card := by
      have hcombine :
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
          (∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∈ L.B x)).card) =
          (L.A i).card * (L.Cminus i).card := by
        rw [← sum_add_distrib]
        calc
          _ = ∑ _z ∈ L.Cminus i, (L.A i).card := sum_congr rfl (fun z _ => by
                have hpart : ((L.A i).filter (fun x => z ∈ L.B x)).card +
                    ((L.A i).filter (fun x => z ∉ L.B x)).card = (L.A i).card := by
                  convert card_filter_add_not (L.A i) (fun x => z ∈ L.B x)
                omega)
          _ = (L.Cminus i).card * (L.A i).card := by rw [sum_const, smul_eq_mul]
          _ = (L.A i).card * (L.Cminus i).card := mul_comm _ _
      have hdeg := L.deg_eq i
      have hmul : (L.A i).card * (L.Cminus i).card + (L.B i).card * (L.Cminus i).card =
          r * (L.Cminus i).card := by rw [← add_mul, hdeg]
      omega
    rw [hswap, hcard_L2T, mul_add]
    omega
  have hdT_split : ∀ i : Fin r, ∀ w ∈ L.B i,
      dT w ≤ ((L.B i ∪ L.Cminus i).filter (fun z => w < z ∧ eTrel w z)).card +
        ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card := by
    intro i w hw
    have hsub : univ.filter (fun z => eTrel w z) ⊆
        ((L.B i ∪ L.Cminus i).filter (fun z => w < z ∧ eTrel w z)) ∪
          ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)) := by
      intro z hz
      have hwz : eTrel w z := (mem_filter.mp hz).2
      have hlt : w < z := hT_top w z hwz
      by_cases hmem : z ∈ L.B i ∪ L.Cminus i
      · exact mem_union_left _ (mem_filter.mpr ⟨hmem, hlt, hwz⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨?_, w, hw, hwz⟩)
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, fun h => hmem (mem_union_left _ h)⟩,
          fun h => hmem (mem_union_right _ h)⟩
    exact (card_le_card hsub).trans (card_union_le _ _)
  -- Unused nonnegative credit U_i per vertex i ∈ Fin r:
  let Ucred : Fin r → ℕ := fun i =>
    r * (L2Sback i).card +
      (if z0 ∈ L.B i then (F0 ∩ L.A i).card else 0) +
      e2 * (L.A i).card +
      (L.B i).card * ((L2Sfwd i).card + (L.Cminus i).card - (L.A i).card)
  -- Helper: given ANY Hall injection σ and ANY non-edge cap-saving Tcap at z0 such that
  --   penalty(σ, M) ≤ Tcap + ∑ i, Ucred i,
  -- we conclude the exact goal!
  have conclude_of_hall : ∀ (σ : Fin r → Fin (r + e2)) (_hσ_inj : Function.Injective σ)
      (_hσ_mem : ∀ u, σ u ∈ L.B u) (M : Fin r → ℕ) (_hM_le : ∀ u, M u ≤ r)
      (_hCore : (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        (((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
          (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) -
          L.C1 w z)) ≤ L.R_AB)
      (Tcap : ℕ)
      (hTcap : Tcap +
        (∑ i : Fin r,
          (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
            (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card)) ≤
        (∑ i : Fin r, ∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) + L.R_AB)
      (hCancel : (∑ i : Fin r, ((if σ i = z0 then M i * k else 0) +
          (if L.wMax i = z0 then (r - M i) * k else 0))) ≤ Tcap + ∑ i : Fin r, Ucred i),
      r * internalArcs E v + r * r * r ≤
        r * r * e2 + r * (∑ u ∈ S, (layer2 E u).card) + ∑ u ∈ S, internalArcs E u := by
    intro σ _hσ_inj hσ_mem M hM_le _hCore Tcap hTcap hCancel
    have hprimal_i : ∀ i : Fin r,
        r * r ≤ r * (layer2 E (eS i).1 \ (S ∪ T)).card +
          r * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card +
          (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
            (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card) +
          ((if σ i = z0 then M i * k else 0) + (if L.wMax i = z0 then (r - M i) * k else 0)) := by
      intro i
      have h1 := (hL2U_lower i (σ i) (hσ_mem i)).trans
        (Nat.add_le_add_right (Nat.add_le_add_right (hdT_split i (σ i) (hσ_mem i)) _) _)
      have h2 := (hL2U_lower i (L.wMax i) (L.wMax_mem i)).trans
        (Nat.add_le_add_right (Nat.add_le_add_right (hdT_split i (L.wMax i) (L.wMax_mem i)) _) _)
      have h2_clean : ((L.B i ∪ L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card =
          ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card := by
        congr 1; ext z; simp only [mem_filter, mem_union]
        exact ⟨fun ⟨h, hlt, he⟩ => ⟨h.elim (fun hB => (not_lt_of_ge (L.le_wMax hB) hlt).elim) id, hlt, he⟩,
          fun ⟨hC, hlt, he⟩ => ⟨Or.inr hC, hlt, he⟩⟩
      rw [h2_clean] at h2
      have hm1 := Nat.mul_le_mul_left (M i) h1
      have hm2 := Nat.mul_le_mul_left (r - M i) h2
      have hsumM : M i + (r - M i) = r := Nat.add_sub_of_le (hM_le i)
      have hif1 : M i * (if σ i = z0 then k else 0) = if σ i = z0 then M i * k else 0 := by
        by_cases h : σ i = z0 <;> simp [h]
      have hif2 : (r - M i) * (if L.wMax i = z0 then k else 0) =
          if L.wMax i = z0 then (r - M i) * k else 0 := by
        by_cases h : L.wMax i = z0 <;> simp [h]
      have hd1 : M i * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card +
          (r - M i) * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card =
          r * ((Wmiss i).filter (fun z => ∃ w' ∈ L.B i, eTrel w' z)).card := by rw [← add_mul, hsumM]
      have hd2 : M i * (layer2 E (eS i).1 \ (S ∪ T)).card +
          (r - M i) * (layer2 E (eS i).1 \ (S ∪ T)).card =
          r * (layer2 E (eS i).1 \ (S ∪ T)).card := by rw [← add_mul, hsumM]
      have hrr : r * r = M i * r + (r - M i) * r := by rw [← add_mul, hsumM]
      simp only [mul_add, hif1, hif2] at hm1 hm2
      omega
    have htv_eq : internalArcs E v = ∑ i : Fin r, (L.A i).card := by
      unfold internalArcs; rw [← sum_coe_sort S, ← Equiv.sum_comp eS]
      exact sum_congr rfl (fun i _ => (hAf_card i).symm)
    have hsum_L2 : ∑ u ∈ S, (layer2 E u).card = ∑ i : Fin r, (layer2 E (eS i).1).card := by
      rw [← sum_coe_sort S, ← Equiv.sum_comp eS]
    have hsum_tu : ∑ u ∈ S, internalArcs E u = ∑ i : Fin r, internalArcs E (eS i).1 := by
      rw [← sum_coe_sort S, ← Equiv.sum_comp eS]
    have hr2e2_eq : (∑ i : Fin r, (L.B i).card * e2) + (∑ i : Fin r, e2 * (L.A i).card) = r * r * e2 := by
      rw [← sum_add_distrib]
      calc
        ∑ i : Fin r, ((L.B i).card * e2 + e2 * (L.A i).card)
            = ∑ _i : Fin r, r * e2 := sum_congr rfl (fun i _ => by
                have := L.deg_eq i; rw [mul_comm e2, ← add_mul, add_comm, this])
        _ = r * (r * e2) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ = r * r * e2 := by ring
    have hR_eq :
        L.R_AB + (∑ i : Fin r, (L.B i).card * ((L2Sfwd i).card + (L.Cminus i).card - (L.A i).card)) =
          (∑ i : Fin r, (L.B i).card * e2) +
          (∑ i : Fin r, (L.B i).card * (L2Sfwd i).card) +
          (∑ i : Fin r, (L.B i).card * (L.Cminus i).card) +
          (∑ i : Fin r, ∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) := by
      unfold LayerIncidence.R_AB
      have h1 : ∀ i : Fin r,
          (L.B i).card * ((r + e2) - (L.B i).card) +
            (L.B i).card * ((L2Sfwd i).card + (L.Cminus i).card - (L.A i).card) =
          (L.B i).card * e2 + (L.B i).card * (L2Sfwd i).card + (L.B i).card * (L.Cminus i).card := by
        intro i
        have hM := hMagic i
        have hd := L.deg_eq i
        have hsub : (r + e2) - (L.B i).card = e2 + (L.A i).card := by omega
        rw [hsub, mul_add, add_assoc, ← mul_add, Nat.add_sub_of_le hM, mul_add, add_assoc]
      have hsum1 : (∑ i : Fin r, (L.B i).card * ((r + e2) - (L.B i).card)) +
          (∑ i : Fin r, (L.B i).card * ((L2Sfwd i).card + (L.Cminus i).card - (L.A i).card)) =
          (∑ i : Fin r, (L.B i).card * e2) + (∑ i : Fin r, (L.B i).card * (L2Sfwd i).card) +
          (∑ i : Fin r, (L.B i).card * (L.Cminus i).card) := by
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl (fun i _ => h1 i)
      omega
    have hsum_primal := sum_le_sum (fun i (_ : i ∈ univ) => hprimal_i i)
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum_primal
    have hsum_L2_low := sum_le_sum (fun i (_ : i ∈ univ) => Nat.mul_le_mul_left r (hL2_lower i))
    simp only [mul_add, sum_add_distrib] at hsum_L2_low
    have hsum_Step1 :
        r * (∑ i : Fin r, (L.A i).card) +
          (∑ i : Fin r, ∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) +
          (∑ i : Fin r, if z0 ∈ L.B i then (F0 ∩ L.A i).card else 0) =
        (∑ i : Fin r, internalArcs E (eS i).1) +
          (∑ i : Fin r, ∑ x ∈ L.A i, (L.A x \ L.A i).card) +
          (∑ i : Fin r, ∑ x ∈ L.A i, (L.B x \ L.B i).card) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => hStep1_i i)
    have hsum_L2S := sum_le_sum (fun i (_ : i ∈ univ) => hL2S_surplus i)
    simp only [sum_add_distrib] at hsum_L2S
    have hsum_L2T :
        (∑ i : Fin r, (L.B i).card * (L.Cminus i).card) +
          (∑ i : Fin r, ∑ z ∈ L.Cminus i, ((L.A i).filter (fun x => z ∉ L.B x)).card) +
          (∑ i : Fin r, r * ((Wmiss i).filter (fun z => ∃ w ∈ L.B i, eTrel w z)).card) +
          (∑ i : Fin r, ∑ x ∈ L.A i, (L.B x \ L.B i).card) =
        ∑ i : Fin r, r * (L2T i).card := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => hL2T_expand i)
    have hUcred_sum : ∑ i : Fin r, Ucred i =
        (∑ i : Fin r, r * (L2Sback i).card) +
        (∑ i : Fin r, if z0 ∈ L.B i then (F0 ∩ L.A i).card else 0) +
        (∑ i : Fin r, e2 * (L.A i).card) +
        (∑ i : Fin r, (L.B i).card * ((L2Sfwd i).card + (L.Cminus i).card - (L.A i).card)) := by
      dsimp [Ucred]; simp only [sum_add_distrib]
    rw [sum_add_distrib] at hCancel hTcap
    rw [show r * (r * r) = r * r * r by ring] at hsum_primal
    have hL2_mul : r * (∑ i : Fin r, (layer2 E (eS i).1).card) =
        ∑ i : Fin r, r * (layer2 E (eS i).1).card := mul_sum _ _ _
    rw [htv_eq, hsum_L2, hsum_tu]
    omega
  -- Helper turning hCore + any non-edge subset K ⊆ {z > z0 | ¬ eTrel z0 z} into hTcap!
  have mk_Tcap : ∀ (σ : Fin r → Fin (r + e2)) (M : Fin r → ℕ),
      (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
        (((∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
          (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))) -
          L.C1 w z)) ≤ L.R_AB →
      ∀ (K : Finset (Fin (r + e2))),
      (∀ z ∈ K, z0 < z ∧ ¬ eTrel z0 z) →
      (∑ z ∈ K, (((∑ u ∈ univ.filter (fun u => σ u = z0 ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
          (∑ u ∈ univ.filter (fun u => L.wMax u = z0 ∧ z ∈ L.Cminus u), (r - M u))) - L.C1 z0 z)) +
        (∑ i : Fin r,
          (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
            (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card)) ≤
      (∑ i : Fin r, ∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) + L.R_AB := by
    intro σ M hCore K hK
    let Λ (w z : Fin (r + e2)) : ℕ :=
      (∑ u ∈ univ.filter (fun u => σ u = w ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
        (∑ u ∈ univ.filter (fun u => L.wMax u = w ∧ z ∈ L.Cminus u), (r - M u))
    have hEBB :
        (∑ i : Fin r, ∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) =
        ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          if eTrel w z then L.C1 w z else 0 := by
      have h1 : ∀ i : Fin r,
          (∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) =
          ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
            if eTrel w z ∧ w ∈ L.B i ∧ z ∈ L.B i then 1 else 0 := by
        intro i
        have hL : (∑ w ∈ L.B i, ((L.B i).filter (fun z => eTrel w z)).card) =
            ∑ w : Fin (r + e2), if w ∈ L.B i then ((L.B i).filter (fun z => eTrel w z)).card else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [hL]
        refine sum_congr rfl (fun w _ => ?_)
        by_cases hwi : w ∈ L.B i
        · have hcardL : ((L.B i).filter (fun z => eTrel w z)).card =
              ∑ z : Fin (r + e2), if z ∈ L.B i ∧ eTrel w z then 1 else 0 := by
            rw [card_eq_sum_ones, ← sum_filter]
            congr 1; ext z; simp [mem_filter]
          rw [ite_eq_left hwi, hcardL, sum_filter]
          refine sum_congr rfl (fun z _ => ?_)
          by_cases hzi : z ∈ L.B i <;> by_cases he : eTrel w z
          · simp [hwi, hzi, he, hT_top w z he]
          · simp [hwi, hzi, he]
          · simp [hwi, hzi, he]
          · simp [hwi, hzi, he]
        · rw [ite_eq_right hwi]; symm; exact sum_eq_zero (fun z _ => by simp [hwi])
      simp_rw [h1]; rw [sum_comm]
      refine sum_congr rfl (fun w _ => ?_)
      rw [sum_comm]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases he : eTrel w z
      · rw [ite_eq_left he]; unfold LayerIncidence.C1; rw [card_eq_sum_ones, sum_filter]
        exact sum_congr rfl (fun i _ => by simp [he])
      · rw [ite_eq_right he]; exact sum_eq_zero (fun i _ => by simp [he])
    have hLam_eq :
        (∑ i : Fin r,
          (M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card +
            (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card)) =
        ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          if eTrel w z then Λ w z else 0 := by
      have h1 : ∀ i : Fin r,
          M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card =
          ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
            if eTrel w z ∧ σ i = w ∧ z ∈ L.B i ∪ L.Cminus i then M i else 0 := by
        intro i
        have honly : ∀ w : Fin (r + e2),
            (∑ z ∈ univ.filter (fun z => w < z),
              if eTrel w z ∧ σ i = w ∧ z ∈ L.B i ∪ L.Cminus i then M i else 0) =
            if w = σ i then M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card
            else 0 := by
          intro w
          by_cases hw : w = σ i
          · subst hw
            have hR : M i * ((L.B i ∪ L.Cminus i).filter (fun z => σ i < z ∧ eTrel (σ i) z)).card =
                ∑ z : Fin (r + e2), if z ∈ L.B i ∪ L.Cminus i ∧ σ i < z ∧ eTrel (σ i) z then M i else 0 := by
              rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_filter]
              congr 1; ext z; simp [mem_filter]
            rw [ite_eq_left rfl, sum_filter, hR]
            refine sum_congr rfl (fun z _ => ?_)
            by_cases h1 : σ i < z <;> by_cases h2 : z ∈ L.B i ∪ L.Cminus i <;>
              by_cases h3 : eTrel (σ i) z <;> simp [h1, h2, h3]
          · rw [ite_eq_right hw]; exact sum_eq_zero (fun z _ => by simp [Ne.symm hw])
        simp_rw [honly]; simp
      have h2 : ∀ i : Fin r,
          (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card =
          ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
            if eTrel w z ∧ L.wMax i = w ∧ z ∈ L.Cminus i then (r - M i) else 0 := by
        intro i
        have honly : ∀ w : Fin (r + e2),
            (∑ z ∈ univ.filter (fun z => w < z),
              if eTrel w z ∧ L.wMax i = w ∧ z ∈ L.Cminus i then (r - M i) else 0) =
            if w = L.wMax i then (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card
            else 0 := by
          intro w
          by_cases hw : w = L.wMax i
          · subst hw
            have hR : (r - M i) * ((L.Cminus i).filter (fun z => L.wMax i < z ∧ eTrel (L.wMax i) z)).card =
                ∑ z : Fin (r + e2), if z ∈ L.Cminus i ∧ L.wMax i < z ∧ eTrel (L.wMax i) z then r - M i else 0 := by
              rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_filter]
              congr 1; ext z; simp [mem_filter]
            rw [ite_eq_left rfl, sum_filter, hR]
            refine sum_congr rfl (fun z _ => ?_)
            by_cases h1 : L.wMax i < z <;> by_cases h2 : z ∈ L.Cminus i <;>
              by_cases h3 : eTrel (L.wMax i) z <;> simp [h1, h2, h3]
          · rw [ite_eq_right hw]; exact sum_eq_zero (fun z _ => by simp [Ne.symm hw])
        simp_rw [honly]; simp
      rw [sum_add_distrib]; simp_rw [h1, h2]
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin r))), ← sum_add_distrib]
      refine sum_congr rfl (fun w _ => ?_)
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin r))), ← sum_add_distrib]
      refine sum_congr rfl (fun z _ => ?_)
      by_cases he : eTrel w z
      · rw [ite_eq_left he]; dsimp [Λ]; rw [sum_filter, sum_filter]
        congr 1
        · exact sum_congr rfl (fun u _ => by simp [he])
        · exact sum_congr rfl (fun u _ => by simp [he])
      · rw [ite_eq_right he]
        have hz1 : (∑ u : Fin r, if eTrel w z ∧ σ u = w ∧ z ∈ L.B u ∪ L.Cminus u then M u else 0) = 0 :=
          sum_eq_zero (fun u _ => by simp [he])
        have hz2 : (∑ u : Fin r, if eTrel w z ∧ L.wMax u = w ∧ z ∈ L.Cminus u then r - M u else 0) = 0 :=
          sum_eq_zero (fun u _ => by simp [he])
        omega
    rw [hEBB, hLam_eq]
    -- At (w = z0, z ∈ K), eTrel z0 z is FALSE, so we recover the FULL (Λ z0 z - C1 z0 z) term!
    have hK_as_double :
        (∑ z ∈ K, (Λ z0 z - L.C1 z0 z)) =
        ∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z),
          if w = z0 ∧ z ∈ K then (Λ w z - L.C1 w z) else 0 := by
      have honly : ∀ w : Fin (r + e2),
          (∑ z ∈ univ.filter (fun z => w < z), if w = z0 ∧ z ∈ K then Λ w z - L.C1 w z else 0) =
          if w = z0 then ∑ z ∈ K, (Λ z0 z - L.C1 z0 z) else 0 := by
        intro w
        by_cases hw : w = z0
        · subst hw; rw [ite_eq_left rfl, sum_filter]
          have heq : ∀ z : Fin (r + e2),
              (if z0 < z then if z0 = z0 ∧ z ∈ K then Λ z0 z - L.C1 z0 z else 0 else 0) =
              if z ∈ K then Λ z0 z - L.C1 z0 z else 0 := by
            intro z
            by_cases hzK : z ∈ K
            · simp [hzK, (hK z hzK).1]
            · simp [hzK]
          rw [sum_congr rfl (fun z _ => heq z), ← sum_filter, filter_mem_eq_inter, univ_inter]
        · rw [ite_eq_right hw]; exact sum_eq_zero (fun z _ => by simp [hw])
      simp_rw [honly]; simp
    have hpt : ∀ w z : Fin (r + e2),
        (if w = z0 ∧ z ∈ K then Λ w z - L.C1 w z else 0) + (if eTrel w z then Λ w z else 0) ≤
          (if eTrel w z then L.C1 w z else 0) + (Λ w z - L.C1 w z) := by
      intro w z
      by_cases h1 : w = z0 ∧ z ∈ K
      · rcases h1 with ⟨rfl, hzK⟩
        have hne : ¬ eTrel z0 z := (hK z hzK).2
        rw [ite_eq_left ⟨rfl, hzK⟩, ite_eq_right hne, ite_eq_right hne]
        omega
      · rw [ite_eq_right h1]
        by_cases he : eTrel w z
        · rw [ite_eq_left he, ite_eq_left he]; omega
        · rw [ite_eq_right he, ite_eq_right he]; omega
    have hsum_le :
        (∑ z ∈ K, (Λ z0 z - L.C1 z0 z)) +
          (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z), if eTrel w z then Λ w z else 0) ≤
        (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z), if eTrel w z then L.C1 w z else 0) +
          (∑ w : Fin (r + e2), ∑ z ∈ univ.filter (fun z => w < z), (Λ w z - L.C1 w z)) := by
      rw [hK_as_double, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum (fun w _ => ?_)
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum (fun z _ => hpt w z)
    exact hsum_le.trans (Nat.add_le_add_left hCore _)
  -- Now split on Hall's condition for B' u := B u \ {z0}!
  let B' : Fin r → Finset (Fin (r + e2)) := fun u => (L.B u).erase z0
  by_cases hHall : ∀ X : Finset (Fin r), X.card ≤ (X.biUnion B').card
  · -- CASE 1: Hall Avoidance of z0!
    obtain ⟨σ, hσ_inj, hσ_mem'⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective B').mp hHall
    have hσ_mem : ∀ u, σ u ∈ L.B u := fun u => mem_of_mem_erase (hσ_mem' u)
    have hσ_ne0 : ∀ u, σ u ≠ z0 := fun u => (mem_erase.mp (hσ_mem' u)).1
    have hwMax_ne0 : ∀ u, L.wMax u ≠ z0 := by
      intro u heq
      have hle : σ u ≤ z0 := heq ▸ L.le_wMax (hσ_mem u)
      exact hσ_ne0 u (Fin.ext (Nat.le_zero.mp hle))
    obtain ⟨M, hM_le, _, hCore⟩ := L.hall_core_bound σ hσ_inj hσ_mem
    apply conclude_of_hall σ hσ_inj hσ_mem M hM_le hCore 0
    · simpa using mk_Tcap σ M hCore ∅ (by simp)
    · have hzero : (∑ i : Fin r, ((if σ i = z0 then M i * k else 0) +
          (if L.wMax i = z0 then (r - M i) * k else 0))) = 0 :=
        sum_eq_zero (fun i _ => by simp [hσ_ne0 i, hwMax_ne0 i])
      omega
  · -- CASE 2: Hall Obstruction => Exact Minimal Prefix X = {0, ..., uStar}!
    push Not at hHall
    let badSets := (univ : Finset (Fin r)).powerset.filter (fun X => (X.biUnion B').card < X.card)
    have hbad_ne : badSets.Nonempty := by
      obtain ⟨X, hX⟩ := hHall
      exact ⟨X, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ X), hX⟩⟩
    obtain ⟨X, hX_mem, hX_min⟩ := exists_min_image badSets Finset.card hbad_ne
    have hX_lt : (X.biUnion B').card < X.card := (mem_filter.mp hX_mem).2
    have hX_ne : X.Nonempty := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hX_lt)
    let uStar : Fin r := X.max' hX_ne
    have huStar_mem : uStar ∈ X := max'_mem X hX_ne
    -- Prefix rigidity!
    have hX_sub_pref : X ⊆ univ.filter (fun u : Fin r => u ≤ uStar) :=
      fun u hu => mem_filter.mpr ⟨mem_univ u, le_max' X u hu⟩
    have hpref_card : (univ.filter (fun u : Fin r => u ≤ uStar)).card = uStar.1 + 1 :=
      card_filter_le_fin uStar
    have hBuStar_sub : B' uStar ⊆ X.biUnion B' := subset_biUnion_of_mem B' huStar_mem
    have hB'card_ge : (L.B uStar).card ≤ (B' uStar).card + 1 := by
      dsimp [B']
      by_cases h0 : z0 ∈ L.B uStar
      · rw [card_erase_of_mem h0]; have := L.B_card_ge uStar; omega
      · rw [erase_eq_of_notMem h0]; omega
    have hX_le : X.card ≤ uStar.1 + 1 := (card_le_card hX_sub_pref).trans_eq hpref_card
    have hBu_ge : uStar.1 + 1 ≤ (L.B uStar).card := L.B_card_ge uStar
    have hBu'_le : (B' uStar).card ≤ (X.biUnion B').card := card_le_card hBuStar_sub
    -- Equality forced everywhere!
    have hX_card_eq : X.card = uStar.1 + 1 := by omega
    have hX_eq_pref : X = univ.filter (fun u : Fin r => u ≤ uStar) :=
      eq_of_subset_of_card_le hX_sub_pref (by omega)
    have hz0_in_uStar : z0 ∈ L.B uStar := by
      by_contra hnot
      have : (B' uStar).card = (L.B uStar).card := by dsimp [B']; rw [erase_eq_of_notMem hnot]
      omega
    have hBuStar_card_eq : (L.B uStar).card = uStar.1 + 1 := by omega
    have hU_eq_BuStar' : X.biUnion B' = B' uStar :=
      (eq_of_subset_of_card_le hBuStar_sub (by omega)).symm
    have hAuStar_eq : L.A uStar = univ.filter (fun x : Fin r => uStar < x) := by
      have hsub : L.A uStar ⊆ univ.filter (fun x : Fin r => uStar < x) :=
        fun x hx => mem_filter.mpr ⟨mem_univ x, L.A_top uStar x hx⟩
      have hgt_card := card_filter_gt_fin uStar
      have hd := L.deg_eq uStar
      exact eq_of_subset_of_card_le hsub (by omega)
    -- Construct Hall injection σ with σ uStar = z0!
    -- Part 2a: σ1 on X.erase uStar → B' uStar (by minimality of X!)
    have hHall1 : ∀ Y : Finset {u : Fin r // u ∈ X.erase uStar},
        Y.card ≤ (Y.biUnion (fun u => B' u.1)).card := by
      intro Y
      let Y0 : Finset (Fin r) := Y.image Subtype.val
      have hY0_sub : Y0 ⊆ X.erase uStar := fun u hu => by
        obtain ⟨y, _, rfl⟩ := mem_image.mp hu; exact y.2
      have hY0_card : Y0.card = Y.card := card_image_of_injective Y Subtype.val_injective
      have hY0_lt : Y0.card < X.card := by
        calc Y0.card ≤ (X.erase uStar).card := card_le_card hY0_sub
        _ < X.card := card_erase_lt_of_mem huStar_mem
      have hY0_good : Y0.card ≤ (Y0.biUnion B').card := by
        by_contra hbad
        have hm : Y0 ∈ badSets := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ Y0), Nat.lt_of_not_ge hbad⟩
        have hmin := hX_min Y0 hm
        omega
      have hbi_eq : Y.biUnion (fun u => B' u.1) = Y0.biUnion B' := by
        ext z; simp only [mem_biUnion, Y0, mem_image]
        exact ⟨fun ⟨y, hy, hz⟩ => ⟨y.1, ⟨y, hy, rfl⟩, hz⟩,
          fun ⟨u, ⟨y, hy, heq⟩, hz⟩ => ⟨y, hy, heq ▸ hz⟩⟩
      rw [hbi_eq, ← hY0_card]
      exact hY0_good
    obtain ⟨σ1, hσ1_inj, hσ1_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (fun u : {u : Fin r // u ∈ X.erase uStar} => B' u.1)).mp hHall1
    -- Part 2b: σ2 on (univ \ X) → (univ \ L.B uStar)
    have hHall2 : ∀ Z : Finset {u : Fin r // u ∈ univ \ X},
        Z.card ≤ (Z.biUnion (fun u => L.B u.1 \ L.B uStar)).card := by
      intro Z
      rcases Z.eq_empty_or_nonempty with rfl | hZne
      · simp
      · let Z0 : Finset (Fin r) := Z.image Subtype.val
        have hZ0_ne : Z0.Nonempty := hZne.image Subtype.val
        let vStar := Z0.max' hZ0_ne
        have hvStar_Z0 : vStar ∈ Z0 := max'_mem Z0 hZ0_ne
        obtain ⟨vSub, hvSub_Z, hvSub_eq⟩ := mem_image.mp hvStar_Z0
        have hZ0_sub : Z0 ⊆ univ \ X := fun u hu => by
          obtain ⟨y, _, rfl⟩ := mem_image.mp hu; exact y.2
        have hdisj_XZ : Disjoint X Z0 := disjoint_left.mpr (fun u h1 h2 => (mem_sdiff.mp (hZ0_sub h2)).2 h1)
        have hv_gt : uStar < vStar := by
          by_contra hle
          exact (mem_sdiff.mp (hZ0_sub hvStar_Z0)).2 (by rw [hX_eq_pref]; exact mem_filter.mpr ⟨mem_univ _, le_of_not_gt hle⟩)
        have hXZ_sub : X ∪ Z0 ⊆ univ.filter (fun u : Fin r => u ≤ vStar) := by
          intro u hu
          refine mem_filter.mpr ⟨mem_univ u, ?_⟩
          rcases mem_union.mp hu with hX' | hZ'
          · exact (le_max' X u hX').trans hv_gt.le
          · exact le_max' Z0 u hZ'
        have hpref_v : (univ.filter (fun u : Fin r => u ≤ vStar)).card = vStar.1 + 1 :=
          card_filter_le_fin vStar
        have hcard_XZ : X.card + Z0.card ≤ vStar.1 + 1 := by
          rw [← card_union_of_disjoint hdisj_XZ]
          exact (card_le_card hXZ_sub).trans_eq hpref_v
        have hZ0_card : Z0.card = Z.card := card_image_of_injective Z Subtype.val_injective
        have hBv_ge : vStar.1 + 1 ≤ (L.B vStar).card := L.B_card_ge vStar
        have hdiff_ge : Z.card ≤ (L.B vStar \ L.B uStar).card := by
          have hs := card_sdiff_add_card_inter (L.B vStar) (L.B uStar)
          have hi : (L.B vStar ∩ L.B uStar).card ≤ (L.B uStar).card := card_le_card inter_subset_right
          omega
        have hsub_bi : L.B vStar \ L.B uStar ⊆ Z.biUnion (fun u => L.B u.1 \ L.B uStar) := by
          rw [← hvSub_eq]
          exact subset_biUnion_of_mem (fun u : {u : Fin r // u ∈ univ \ X} => L.B u.1 \ L.B uStar) hvSub_Z
        exact hdiff_ge.trans (card_le_card hsub_bi)
    obtain ⟨σ2, hσ2_inj, hσ2_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (fun u : {u : Fin r // u ∈ univ \ X} => L.B u.1 \ L.B uStar)).mp hHall2
    -- Combine σ1, σ2, and σ uStar = z0 into full Hall injection σ!
    let σ : Fin r → Fin (r + e2) := fun u =>
      if h1 : u = uStar then z0
      else if h2 : u ∈ X then σ1 ⟨u, mem_erase.mpr ⟨h1, h2⟩⟩
      else σ2 ⟨u, mem_sdiff.mpr ⟨mem_univ u, h2⟩⟩
    have hσ1_in_B'uStar : ∀ y : {u : Fin r // u ∈ X.erase uStar}, σ1 y ∈ B' uStar := by
      intro y
      rw [← hU_eq_BuStar']
      exact mem_biUnion.mpr ⟨y.1, mem_of_mem_erase y.2, hσ1_mem y⟩
    have hσ_mem : ∀ u, σ u ∈ L.B u := by
      intro u
      dsimp [σ]
      split_ifs with h1 h2
      · subst h1; exact hz0_in_uStar
      · exact mem_of_mem_erase (hσ1_mem _)
      · exact (mem_sdiff.mp (hσ2_mem _)).1
    have hσ_inj : Function.Injective σ := by
      intro a b hab
      dsimp [σ] at hab
      by_cases ha1 : a = uStar
      · rw [dite_eq_left ha1] at hab
        by_cases hb1 : b = uStar
        · exact ha1.trans hb1.symm
        · rw [dite_eq_right hb1] at hab
          by_cases hb2 : b ∈ X
          · rw [dite_eq_left hb2] at hab
            exact ((mem_erase.mp (hσ1_mem _)).1 hab.symm).elim
          · rw [dite_eq_right hb2] at hab
            exact ((mem_sdiff.mp (hσ2_mem _)).2 (hab ▸ hz0_in_uStar)).elim
      · rw [dite_eq_right ha1] at hab
        by_cases hb1 : b = uStar
        · rw [dite_eq_left hb1] at hab
          by_cases ha2 : a ∈ X
          · rw [dite_eq_left ha2] at hab
            exact ((mem_erase.mp (hσ1_mem _)).1 hab).elim
          · rw [dite_eq_right ha2] at hab
            exact ((mem_sdiff.mp (hσ2_mem _)).2 (hab.symm ▸ hz0_in_uStar)).elim
        · rw [dite_eq_right hb1] at hab
          by_cases ha2 : a ∈ X <;> by_cases hb2 : b ∈ X
          · rw [dite_eq_left ha2, dite_eq_left hb2] at hab
            exact congrArg Subtype.val (hσ1_inj hab)
          · rw [dite_eq_left ha2, dite_eq_right hb2] at hab
            exact ((mem_sdiff.mp (hσ2_mem _)).2 (hab ▸ mem_of_mem_erase (hσ1_in_B'uStar _))).elim
          · rw [dite_eq_right ha2, dite_eq_left hb2] at hab
            exact ((mem_sdiff.mp (hσ2_mem _)).2 (hab.symm ▸ mem_of_mem_erase (hσ1_in_B'uStar _))).elim
          · rw [dite_eq_right ha2, dite_eq_right hb2] at hab
            exact congrArg Subtype.val (hσ2_inj hab)
    have hσ_uStar : σ uStar = z0 := by dsimp [σ]; rw [dite_eq_left rfl]
    -- Show wMax u ≠ z0 for all u ≠ uStar!
    have hwMax_ne0_of_ne : ∀ u : Fin r, u ≠ uStar → L.wMax u ≠ z0 := by
      intro u hne h0
      have hB_sub_z0 : L.B u ⊆ {z0} := fun z hz => by
        rw [mem_singleton]
        have hle : z ≤ z0 := h0 ▸ L.le_wMax hz
        exact Fin.ext (Nat.le_zero.mp hle)
      have hBu_le1 : (L.B u).card ≤ 1 := (card_le_card hB_sub_z0).trans_eq (card_singleton z0)
      have hBu_ge := L.B_card_ge u
      have hu_eq0 : u.1 = 0 := by omega
      have hB'u_emp : B' u = ∅ := by
        ext z; simp only [B', mem_erase, notMem_empty, iff_false, not_and]
        intro hne' hz
        exact hne' (mem_singleton.mp (hB_sub_z0 hz))
      have hsing_bad : ({u} : Finset (Fin r)) ∈ badSets := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
        simp [hB'u_emp]
      have hX_le1 : X.card ≤ 1 := (hX_min {u} hsing_bad).trans_eq (card_singleton u)
      have huStar0 : uStar.1 = 0 := by omega
      exact hne (Fin.ext (by omega))
    -- Obtain weights M from hall_core_bound!
    obtain ⟨M, hM_le, hM_eq, hCore⟩ := L.hall_core_bound σ hσ_inj hσ_mem
    -- Compute exact penalty at z0: ONLY u = uStar contributes, total ≤ M uStar * k!
    have hpen_le :
        (∑ i : Fin r, ((if σ i = z0 then M i * k else 0) +
          (if L.wMax i = z0 then (r - M i) * k else 0))) = M uStar * k := by
      have hpt : ∀ i : Fin r,
          ((if σ i = z0 then M i * k else 0) + (if L.wMax i = z0 then (r - M i) * k else 0)) =
          if i = uStar then M uStar * k else 0 := by
        intro i
        by_cases hi : i = uStar
        · subst hi
          rw [ite_eq_left rfl, ite_eq_left hσ_uStar]
          by_cases hw : L.wMax uStar = z0
          · rw [ite_eq_left hw, hM_eq uStar (hσ_uStar.trans hw.symm)]; simp
          · rw [ite_eq_right hw]; simp
        · rw [ite_eq_right hi]
          have hσ_ne : σ i ≠ z0 := fun h => hi (hσ_inj (h.trans hσ_uStar.symm))
          have hw_ne : L.wMax i ≠ z0 := hwMax_ne0_of_ne i hi
          rw [ite_eq_right hσ_ne, ite_eq_right hw_ne]
      simp_rw [hpt]; simp
    -- Split into Subcase 2A (z0 ∈ B (r-1)) vs Subcase 2B (z0 ∉ B (r-1))!
    let sinkS : Fin r := ⟨r - 1, by omega⟩
    have hAsink_emp : L.A sinkS = ∅ := by
      ext x; simp only [notMem_empty, iff_false]
      intro hx
      have hlt : r - 1 < x.1 := L.A_top sinkS x hx
      have hx2 := x.2
      omega
    have hBsink_card : (L.B sinkS).card = r := by
      have hd := L.deg_eq sinkS; rw [hAsink_emp, card_empty, zero_add] at hd; exact hd
    by_cases h2A : z0 ∈ L.B sinkS
    · -- SUBCASE 2A: z0 ∈ B (r - 1) => L2Sback(sinkS) = F0 => Ucred sinkS ≥ r * k ≥ M uStar * k!
      have hL2Sback_sink : L2Sback sinkS = F0 := by
        dsimp [L2Sback]
        rw [ite_eq_left h2A]
        have hfwd : L2Sfwd sinkS = ∅ := by simp [L2Sfwd, hAsink_emp]
        rw [hAsink_emp, hfwd]
        ext j; simp only [mem_sdiff, mem_union, mem_insert, notMem_empty, or_false]
        exact ⟨fun h => h.1, fun hj => ⟨hj, fun heq => hi_not_F0 sinkS h2A (heq ▸ hj)⟩⟩
      have hU_sink : M uStar * k ≤ Ucred sinkS := by
        dsimp [Ucred]
        rw [hL2Sback_sink]
        have hm := Nat.mul_le_mul_right k (hM_le uStar)
        dsimp [k] at hm ⊢
        omega
      have hU_le : Ucred sinkS ≤ ∑ i : Fin r, Ucred i :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ sinkS)
      apply conclude_of_hall σ hσ_inj hσ_mem M hM_le hCore 0
      · simpa using mk_Tcap σ M hCore ∅ (by simp)
      · omega
    · -- SUBCASE 2B: z0 ∉ B (r - 1) => e2 ≥ 1, uStar < sinkS, B sinkS ⊆ Z, degree-cap + pointwise Ucred!
      have he2_ge1 : 1 ≤ e2 := by
        have hsub : insert z0 (L.B sinkS) ⊆ univ := subset_univ _
        have hcard := card_le_card hsub
        rw [card_insert_of_notMem h2A, hBsink_card, card_univ, Fintype.card_fin] at hcard
        omega
      have huStar_lt_sink : uStar < sinkS := by
        by_contra hge
        have hle : r - 1 ≤ uStar.1 := by simpa [sinkS, Fin.le_def] using not_lt.mp hge
        have heq : uStar = sinkS := Fin.ext (by have := uStar.2; dsimp [sinkS]; omega)
        exact h2A (heq ▸ hz0_in_uStar)
      have hsink_in_AuStar : sinkS ∈ L.A uStar := by
        rw [hAuStar_eq]; exact mem_filter.mpr ⟨mem_univ _, huStar_lt_sink⟩
      -- B sinkS ⊆ Z := {z > z0 | z ∈ B uStar ∪ Cminus uStar}
      let Z : Finset (Fin (r + e2)) := (L.B uStar ∪ L.Cminus uStar).filter (fun z => z0 < z)
      have hBsink_sub_Z : L.B sinkS ⊆ Z := by
        intro z hz
        have hne0 : z ≠ z0 := fun h => h2A (h ▸ hz)
        have hgt0 : z0 < z := Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h)))
        refine mem_filter.mpr ⟨?_, hgt0⟩
        by_cases hB : z ∈ L.B uStar
        · exact mem_union_left _ hB
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨sinkS, hsink_in_AuStar, hz⟩, hB⟩)
      have hZ_card : r ≤ Z.card := by have := card_le_card hBsink_sub_Z; omega
      -- Pick K ⊆ {z ∈ Z | ¬ eTrel z0 z} of exact size k!
      have hK_avail : k ≤ (Z.filter (fun z => ¬ eTrel z0 z)).card := by
        have hsub_e : Z.filter (fun z => eTrel z0 z) ⊆ univ.filter (fun z => eTrel z0 z) :=
          fun z hz => mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2⟩
        have hle_dT : (Z.filter (fun z => eTrel z0 z)).card ≤ dT z0 := card_le_card hsub_e
        have hsp := card_filter_add_not Z (fun z => eTrel z0 z)
        omega
      obtain ⟨K, hK_sub, hK_card⟩ := exists_subset_card_eq hK_avail
      have hK_prop : ∀ z ∈ K, z0 < z ∧ ¬ eTrel z0 z := by
        intro z hz
        have hf := mem_filter.mp (hK_sub hz)
        exact ⟨(mem_filter.mp hf.1).2, hf.2⟩
      let Tcap := ∑ z ∈ K,
        (((∑ u ∈ univ.filter (fun u => σ u = z0 ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
          (∑ u ∈ univ.filter (fun u => L.wMax u = z0 ∧ z ∈ L.Cminus u), (r - M u))) - L.C1 z0 z)
      -- Lower bound Tcap + ∑_{u ∈ S0} |B u ∩ K| ≥ M uStar * k
      have hTcap_lower : M uStar * k ≤
          Tcap + ∑ u ∈ univ.filter (fun u : Fin r => z0 ∈ L.B u), (L.B u ∩ K).card := by
        have hC1_swap : ∑ z ∈ K, L.C1 z0 z =
            ∑ u ∈ univ.filter (fun u : Fin r => z0 ∈ L.B u), (L.B u ∩ K).card := by
          have h1 : ∀ z ∈ K, L.C1 z0 z =
              ∑ u ∈ univ.filter (fun u : Fin r => z0 ∈ L.B u), if z ∈ L.B u then 1 else 0 := by
            intro z _
            unfold LayerIncidence.C1
            rw [card_eq_sum_ones, sum_filter, sum_filter]
            refine sum_congr rfl (fun u _ => ?_)
            by_cases h0 : z0 ∈ L.B u <;> by_cases hz : z ∈ L.B u <;> simp [h0, hz]
          rw [sum_congr rfl h1, sum_comm]
          refine sum_congr rfl (fun u _ => ?_)
          rw [← sum_filter, card_eq_sum_ones]
          congr 1; ext z; simp only [mem_filter, mem_inter]; tauto
        have hpt : ∀ z ∈ K, M uStar ≤
            (((∑ u ∈ univ.filter (fun u => σ u = z0 ∧ z ∈ L.B u ∪ L.Cminus u), M u) +
              (∑ u ∈ univ.filter (fun u => L.wMax u = z0 ∧ z ∈ L.Cminus u), (r - M u))) - L.C1 z0 z) +
              L.C1 z0 z := by
          intro z hz
          have hzZ : z ∈ L.B uStar ∪ L.Cminus uStar := (mem_filter.mp (mem_filter.mp (hK_sub hz)).1).1
          have hmem_uStar : uStar ∈ univ.filter (fun u => σ u = z0 ∧ z ∈ L.B u ∪ L.Cminus u) :=
            mem_filter.mpr ⟨mem_univ _, hσ_uStar, hzZ⟩
          have hle_sum : M uStar ≤ ∑ u ∈ univ.filter (fun u => σ u = z0 ∧ z ∈ L.B u ∪ L.Cminus u), M u :=
            single_le_sum (fun _ _ => Nat.zero_le _) hmem_uStar
          omega
        have hsum_K := sum_le_sum hpt
        rw [sum_add_distrib, sum_const, smul_eq_mul, hK_card, mul_comm, hC1_swap] at hsum_K
        exact hsum_K
      -- Pointwise unused-credit bound: for every u ∈ S0, |B u ∩ K| ≤ k ≤ Ucred u!
      have hU_pt : ∀ u ∈ univ.filter (fun u : Fin r => z0 ∈ L.B u), (L.B u ∩ K).card ≤ Ucred u := by
        intro u hu
        have hz0u : z0 ∈ L.B u := (mem_filter.mp hu).2
        have hle_k : (L.B u ∩ K).card ≤ k := (card_le_card inter_subset_right).trans_eq hK_card
        have hk_le_r : k ≤ r := by
          dsimp [k]; exact (card_le_univ F0).trans_eq (Fintype.card_fin r)
        have hk_le_U : k ≤ Ucred u := by
          by_cases hne : (L2Sback u).Nonempty
          · have h1 : 1 ≤ (L2Sback u).card := card_pos.mpr hne
            dsimp [Ucred]
            have hr_le : r ≤ r * (L2Sback u).card := Nat.le_mul_of_pos_right r h1
            omega
          · rw [not_nonempty_iff_eq_empty] at hne
            have hF0_sub : F0 ⊆ (F0 ∩ L.A u) ∪ L2Sfwd u := by
              intro j hjF
              have hnot_back : j ∉ L2Sback u := by rw [hne]; exact notMem_empty j
              dsimp [L2Sback] at hnot_back
              rw [ite_eq_left hz0u, mem_sdiff] at hnot_back
              have hin : j ∈ ({u} ∪ L.A u) ∪ L2Sfwd u := by
                by_contra hno; exact hnot_back ⟨hjF, hno⟩
              rcases mem_union.mp hin with h1 | h2
              · rcases mem_union.mp h1 with hsing | hA
                · exact (hi_not_F0 u hz0u (mem_singleton.mp hsing ▸ hjF)).elim
                · exact mem_union_left _ (mem_inter.mpr ⟨hjF, hA⟩)
              · exact mem_union_right _ h2
            have hk_le : k ≤ (F0 ∩ L.A u).card + (L2Sfwd u).card :=
              (card_le_card hF0_sub).trans (card_union_le _ _)
            have hBu_ge1 : 1 ≤ (L.B u).card := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos u.1) (L.B_card_ge u))
            have hM := hMagic u
            have h1 : (L.A u).card ≤ e2 * (L.A u).card := Nat.le_mul_of_pos_left _ he2_ge1
            have h2 : (L2Sfwd u).card + (L.Cminus u).card - (L.A u).card ≤
                (L.B u).card * ((L2Sfwd u).card + (L.Cminus u).card - (L.A u).card) :=
              Nat.le_mul_of_pos_left _ hBu_ge1
            dsimp [Ucred]
            rw [ite_eq_left hz0u]
            omega
        exact hle_k.trans hk_le_U
      have hU_sum_ge :
          (∑ u ∈ univ.filter (fun u : Fin r => z0 ∈ L.B u), (L.B u ∩ K).card) ≤
            ∑ i : Fin r, Ucred i :=
        (sum_le_sum hU_pt).trans (sum_le_sum_of_subset (subset_univ _))
      apply conclude_of_hall σ hσ_inj hσ_mem M hM_le hCore Tcap
      · exact mk_Tcap σ M hCore K hK_prop
      · omega

end DigraphTheorems

end
end LeanCH.Breakthroughs20261207.UniversalLocalConservation

/-- info: 'LeanCH.Breakthroughs20261207.UniversalLocalConservation.median_shift_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalLocalConservation.median_shift_bound

/-- info: 'LeanCH.Breakthroughs20261207.UniversalLocalConservation.LayerIncidence.hall_core_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalLocalConservation.LayerIncidence.hall_core_bound

/-- info: 'LeanCH.Breakthroughs20261207.UniversalLocalConservation.universal_acyclic_local_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalLocalConservation.universal_acyclic_local_conservation

/-- info: 'LeanCH.Breakthroughs20261207.UniversalLocalConservation.source_backarc_local_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.UniversalLocalConservation.source_backarc_local_conservation
