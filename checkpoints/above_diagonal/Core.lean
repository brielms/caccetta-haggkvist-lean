import checkpoints.shen_extension.TightPair
import checkpoints.shen_extension.PublicResults
import LeanCH.BR.BRq2
import LeanCH.BR.BRq3Base

/-!
# Core BFS, Completion, Retained-Budget, and Successor-Assembly Infrastructure
(`checkpoints/above_diagonal/Core.lean`)

Self-contained foundation for proving the full above-the-diagonal Caccetta–Häggkvist theorem
`∀ {q r}, r ≤ q → CHdegAt q r` (equivalently `r * (r - 1) < n` for all `r ≥ 1`), sitting
directly on `LeanCH.BR` and `checkpoints.shen_extension.{TightPair, PublicResults}`.
-/

set_option linter.style.longLine false

namespace LeanCH.AboveDiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-! ### 1. Core Definitions -/

/-- Caccetta–Häggkvist at cutoff `q` and minimum out-degree `d` in vertex-set form. -/
def CHdegAt (q d : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty →
    (∀ v ∈ W, d ≤ (outN D W v).card) → QFree D W q → q * d < W.card

/-- Odd-cutoff half-depth allowance: at odd `q = 2m + 1`, the top radius `m + 1` may lose 1 vertex. -/
def allowance (q j : ℕ) : ℕ := if q % 2 = 1 ∧ j = q - q / 2 then 1 else 0

/-- Exact BFS layer `i` from `u` inside `(D, V)`. -/
noncomputable def bfs (D : CH.Digraph) (V : Finset ℕ) (u i : ℕ) : Finset ℕ := by
  classical exact if i = 0 then {u} else ball D V u i \ ball D V u (i - 1)

/-- Punctured ball of radius `k`: union of BFS layers `1..k`. -/
noncomputable def puncture (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) : Finset ℕ :=
  (Icc 1 k).biUnion (bfs D V u)

/-! ### 2. Walk, BFS, and Puncture Lemmas -/

theorem lift_walk {D F : CH.Digraph} {W U : Finset ℕ} {e : ℕ → ℕ}
    (mem : ∀ x ∈ W, e x ∈ U) (arc : ∀ x y, F (e x) (e y) = D x y)
    {x y n : ℕ} (w : Walk D W x y n) : Walk F U (e x) (e y) n := by
  induction w with
  | refl => exact .refl _
  | step vy xy _ ih => exact .step (mem _ vy) ((arc _ _).trans xy) ih

theorem proj_walk {D F : CH.Digraph} {W U : Finset ℕ} {p : ℕ → ℕ}
    (mem : ∀ x ∈ U, p x ∈ W) (arc : ∀ x y, F x y = D (p x) (p y))
    {x y n : ℕ} (w : Walk F U x y n) : Walk D W (p x) (p y) n := by
  induction w with
  | refl => exact .refl _
  | step vy xy _ ih => exact .step (mem _ vy) ((arc _ _).symm.trans xy) ih

theorem ball_mono {D : CH.Digraph} {V : Finset ℕ} {u i j : ℕ} (ij : i ≤ j) :
    ball D V u i ⊆ ball D V u j := by
  intro x hx
  obtain ⟨hxV, m, hm, w⟩ := mem_ball.mp hx
  exact mem_ball.mpr ⟨hxV, m, hm.trans ij, w⟩

theorem bfs_zero (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) : bfs D V u 0 = {u} := by
  classical simp [bfs]

theorem bfs_pos {D : CH.Digraph} {V : Finset ℕ} {u i : ℕ} (hi : i ≠ 0) :
    bfs D V u i = ball D V u i \ ball D V u (i - 1) := by
  classical simp [bfs, hi]

theorem bfs_sub {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} (hu : u ∈ V) (i : ℕ) :
    bfs D V u i ⊆ V := by
  classical
  cases i with
  | zero => rw [bfs_zero]; exact singleton_subset_iff.mpr hu
  | succ i => rw [bfs_pos (Nat.succ_ne_zero i)]; exact sdiff_subset.trans ball_subset

theorem bfs_disj {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} (i j : ℕ) (hne : i ≠ j) :
    Disjoint (bfs D V u i) (bfs D V u j) := by
  classical
  wlog hij : i < j generalizing i j
  · exact (this j i hne.symm (by omega)).symm
  apply disjoint_left.mpr
  intro x hxi hxj
  rw [bfs_pos (by omega)] at hxj
  have hxm : x ∈ ball D V u i := by
    cases i with
    | zero =>
      rw [bfs_zero, mem_singleton] at hxi; subst hxi
      exact self_mem_ball (ball_subset (mem_sdiff.mp hxj).1)
    | succ i =>
      rw [bfs_pos (Nat.succ_ne_zero i)] at hxi
      exact (mem_sdiff.mp hxi).1
  exact (mem_sdiff.mp hxj).2 (ball_mono (by omega : i ≤ j - 1) hxm)

theorem mem_bfs_ball {D : CH.Digraph} {V : Finset ℕ} {u i x : ℕ}
    (hu : u ∈ V) (hx : x ∈ bfs D V u i) : x ∈ ball D V u i := by
  classical
  cases i with
  | zero => rw [bfs_zero, mem_singleton] at hx; subst hx; exact self_mem_ball hu
  | succ i => rw [bfs_pos (Nat.succ_ne_zero i)] at hx; exact (mem_sdiff.mp hx).1

theorem bfs_depth {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} (i : ℕ) :
    ∀ x ∈ bfs D V u i, Walk D V u x i := by
  classical
  intro x hx
  cases i with
  | zero => rw [bfs_zero, mem_singleton] at hx; subst hx; exact .refl _
  | succ i =>
    rw [bfs_pos (Nat.succ_ne_zero i)] at hx
    obtain ⟨hx1, hx0⟩ := mem_sdiff.mp hx
    obtain ⟨hxV, m, hm, w⟩ := mem_ball.mp hx1
    have hmeq : m = i + 1 := by
      by_contra hne
      exact hx0 (mem_ball.mpr ⟨hxV, m, by omega, w⟩)
    rwa [hmeq] at w

theorem bfs_parent {D : CH.Digraph} {V : Finset ℕ} {u i z : ℕ}
    (hu : u ∈ V) (hi : 1 ≤ i) (hz : z ∈ bfs D V u i) :
    ∃ p ∈ bfs D V u (i - 1), D p z = true := by
  classical
  rw [bfs_pos (by omega)] at hz
  obtain ⟨hz1, hz0⟩ := mem_sdiff.mp hz
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz0 ⊢
  obtain ⟨p, hp, hpz⟩ := ball_succ_pred hu hz1 hz0
  refine ⟨p, ?_, hpz⟩
  cases k with
  | zero =>
    rw [bfs_zero, mem_singleton]
    obtain ⟨_, m, hm, w⟩ := mem_ball.mp hp
    have : m = 0 := by omega
    subst this; cases w; rfl
  | succ k =>
    rw [bfs_pos (Nat.succ_ne_zero k), mem_sdiff]
    refine ⟨hp, fun hpk => hz0 ?_⟩
    obtain ⟨_, m, hm, wp⟩ := mem_ball.mp hpk
    exact mem_ball.mpr ⟨ball_subset hz1, m + 1, by omega, wp.snoc (ball_subset hz1) hpz⟩

theorem ball_eq_biUnion_bfs {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} (hu : u ∈ V) (k : ℕ) :
    ball D V u k = (Icc 0 k).biUnion (bfs D V u) := by
  classical
  induction k with
  | zero =>
    ext x
    rw [Icc_self, singleton_biUnion, bfs_zero, mem_singleton]
    constructor
    · intro hx; obtain ⟨_, m, hm, w⟩ := mem_ball.mp hx
      have : m = 0 := by omega
      subst this; cases w; rfl
    · rintro rfl; exact self_mem_ball hu
  | succ k ih =>
    ext x
    rw [show Icc 0 (k + 1) = insert (k + 1) (Icc 0 k) by ext a; simp only [mem_Icc, mem_insert]; omega]
    rw [biUnion_insert, mem_union, ← ih, bfs_pos (Nat.succ_ne_zero k), mem_sdiff]
    constructor
    · intro hx; by_cases hxk : x ∈ ball D V u k
      · exact Or.inr hxk
      · exact Or.inl ⟨hx, hxk⟩
    · rintro (⟨hx, _⟩ | hxk)
      · exact hx
      · exact ball_mono (Nat.le_succ k) hxk

theorem puncture_zero (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) : puncture D V u 0 = ∅ := by
  simp [puncture]

theorem puncture_succ (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) :
    puncture D V u (k + 1) = puncture D V u k ∪ bfs D V u (k + 1) := by
  classical
  ext x
  simp only [puncture, mem_union, mem_biUnion, mem_Icc]
  constructor
  · rintro ⟨i, ⟨i1, ik⟩, hi⟩
    rcases Nat.lt_or_eq_of_le ik with hlt | rfl
    · exact Or.inl ⟨i, ⟨i1, by omega⟩, hi⟩
    · exact Or.inr hi
  · rintro (⟨i, ⟨i1, ik⟩, hi⟩ | h)
    · exact ⟨i, ⟨i1, by omega⟩, hi⟩
    · exact ⟨k + 1, ⟨by omega, le_rfl⟩, h⟩

theorem puncture_card (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) :
    (puncture D V u k).card = ∑ i ∈ Icc 1 k, (bfs D V u i).card :=
  card_biUnion (fun a _ b _ h => bfs_disj a b h)

theorem puncture_next_card (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) :
    (puncture D V u (k + 1)).card = (puncture D V u k).card + (bfs D V u (k + 1)).card := by
  rw [puncture_card, puncture_card, sum_Icc_succ_top (by omega)]

theorem puncture_mono {D : CH.Digraph} {V : Finset ℕ} {u i j : ℕ} (ij : i ≤ j) :
    puncture D V u i ⊆ puncture D V u j := by
  intro x hx
  obtain ⟨m, hm, mx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans ij⟩, mx⟩

theorem puncture_sub {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} (hu : u ∈ V) :
    puncture D V u k ⊆ V := by
  intro x hx
  obtain ⟨m, _, mx⟩ := mem_biUnion.mp hx
  exact bfs_sub hu m mx

theorem ball_eq_insert_puncture {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} (hu : u ∈ V) (k : ℕ) :
    ball D V u k = insert u (puncture D V u k) := by
  classical
  rw [ball_eq_biUnion_bfs hu k]
  have hsplit : Icc 0 k = insert 0 (Icc 1 k) := by ext a; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, biUnion_insert, bfs_zero, singleton_union]; rfl

theorem root_not_mem_puncture {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} :
    u ∉ puncture D V u k := by
  intro hu
  obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  exact disjoint_left.mp (bfs_disj 0 i (by omega)) (by rw [bfs_zero]; exact mem_singleton_self u) hui

theorem ball_card_puncture {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} (hu : u ∈ V) (k : ℕ) :
    (ball D V u k).card = (puncture D V u k).card + 1 := by
  rw [ball_eq_insert_puncture hu k, card_insert_of_notMem root_not_mem_puncture]

theorem bfs_step {D : CH.Digraph} {V : Finset ℕ} {u : ℕ}
    (hu : u ∈ V) (i : ℕ)
    {v x : ℕ} (hv : v ∈ bfs D V u i) (hx : x ∈ outN D V v) :
    ∃ j, j ≤ i + 1 ∧ x ∈ bfs D V u j := by
  have hxV := (mem_outN.mp hx).1
  have hvx := (mem_outN.mp hx).2
  have hxb : x ∈ ball D V u (i + 1) :=
    mem_ball.mpr ⟨hxV, i + 1, le_rfl, (bfs_depth i v hv).snoc hxV hvx⟩
  rw [ball_eq_biUnion_bfs hu (i + 1)] at hxb
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxb
  exact ⟨j, (mem_Icc.mp hj).2, hxj⟩

theorem puncture_step {D : CH.Digraph} {V : Finset ℕ} {u q k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k + 1 ≤ q)
    {v x : ℕ} (hv : v ∈ puncture D V u k) (hx : x ∈ outN D V v) :
    x ∈ puncture D V u (k + 1) := by
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
  obtain ⟨i1, ik⟩ := mem_Icc.mp hi
  obtain ⟨j, hj, hxj⟩ := bfs_step hu i hvi hx
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · rw [bfs_zero, mem_singleton] at hxj; subst hxj
    exact absurd ((bfs_depth i v hvi).snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
      (free _ (i + 1) (by omega) (by omega))
  · exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨jpos, by omega⟩, hxj⟩

theorem walk_in_puncture {D : CH.Digraph} {V : Finset ℕ} {u q k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (kq : k ≤ q) :
    ∀ {m j x y}, x ∈ puncture D V u j → j + m ≤ k → Walk D V x y m →
      y ∈ puncture D V u (j + m) ∧ Walk D (puncture D V u k) x y m := by
  intro m
  induction m with
  | zero =>
    intro j x y hx _ w; cases w; exact ⟨hx, .refl _⟩
  | succ m ih =>
    intro j x y hx hjm w
    cases w with
    | step hv hxv w' =>
      have hv1 := puncture_step free hu (by omega) hx (mem_outN.mpr ⟨hv, hxv⟩)
      have hvU := puncture_mono (by omega : j + 1 ≤ k) hv1
      obtain ⟨hy, hw'⟩ := ih hv1 (by omega) w'
      rw [show j + 1 + m = j + (m + 1) by omega] at hy
      exact ⟨hy, .step hvU hxv hw'⟩

theorem bfs_one_eq_outN {D : CH.Digraph} {V : Finset ℕ} {u q : ℕ}
    (free : QFree D V q) (hq : 1 ≤ q) (hu : u ∈ V) :
    bfs D V u 1 = outN D V u := by
  classical
  ext x
  rw [bfs_pos one_ne_zero, mem_sdiff, mem_ball_one hu]
  have hb0 : x ∈ ball D V u 0 ↔ x = u := by
    rw [ball_eq_biUnion_bfs hu 0]; simp [bfs_zero]
  rw [show (1 : ℕ) - 1 = 0 from rfl, hb0]
  constructor
  · rintro ⟨rfl | hx, hne⟩
    · exact absurd rfl hne
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, fun heq => loopfree free hq hu (heq ▸ (mem_outN.mp hx).2)⟩

theorem bfs_layer2_ge {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hq : 2 ≤ q) (hr : 1 ≤ r) (rq : r ≤ q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V) (h1 : (bfs D V u 1).card = r) :
    r ≤ (bfs D V u 2).card := by
  have hsub1 : bfs D V u 1 ⊆ V := bfs_sub hu 1
  have hne1 : (bfs D V u 1).Nonempty := card_pos.mp (by omega)
  obtain ⟨s, hs, hsink⟩ := exists_sink (free.mono_set hsub1) hne1 (by omega)
  have hinc : outN D V s ⊆ bfs D V u 2 := by
    intro x hx
    have hxP := puncture_step (k := 1) free hu (by omega)
      (mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hs⟩) hx
    rw [puncture_succ] at hxP
    rcases mem_union.mp hxP with h1m | h2m
    · rw [puncture, Icc_self, singleton_biUnion] at h1m
      exact absurd (mem_outN.mp hx).2 (hsink x h1m)
    · exact h2m
  exact (deg s (hsub1 hs)).trans (card_le_card hinc)

/-! ### 3. Out-Regular Subgraph & Acyclic Topological Ranking -/

theorem exists_out_regular {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ∃ F : CH.Digraph, (∀ x y, F x y = true → D x y = true) ∧
      QFree F V q ∧ ∀ v ∈ V, (outN F V v).card = r := by
  classical
  have hex : ∀ v, ∃ S : Finset ℕ, v ∈ V → S ⊆ outN D V v ∧ S.card = r := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (deg v hv)
      exact ⟨S, fun _ => ⟨hS, hSc⟩⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose sel hsel using hex
  let F : CH.Digraph := fun x y => decide (x ∈ V ∧ y ∈ sel x)
  have hsub : ∀ x y, F x y = true → D x y = true := by
    intro x y hxy
    obtain ⟨hx, hy⟩ := of_decide_eq_true hxy
    exact (mem_outN.mp ((hsel x hx).1 hy)).2
  refine ⟨F, hsub, qfree_sub hsub free, fun v hv => ?_⟩
  have heq : outN F V v = sel v := by
    ext y
    simp only [mem_outN, F, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hy⟩; exact hy
    · intro hy; exact ⟨(mem_outN.mp ((hsel v hv).1 hy)).1, hv, hy⟩
  rw [heq, (hsel v hv).2]

theorem exists_rank {D : CH.Digraph} {q : ℕ} :
    ∀ (A : Finset ℕ), QFree D A q → A.card ≤ q →
      ∃ rank : ℕ → ℕ, ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y := by
  classical
  intro A
  induction hcard : A.card generalizing A with
  | zero =>
    intro _ _
    exact ⟨fun _ => 0, fun x hx => absurd hx (card_eq_zero.mp hcard ▸ notMem_empty x)⟩
  | succ n ih =>
    intro free hle
    have hne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨s, hs, hsink⟩ := exists_sink free hne (hcard.symm ▸ hle)
    have her : (A.erase s).card = n := by rw [card_erase_of_mem hs]; omega
    obtain ⟨r0, hr0⟩ := ih (A.erase s) her (free.mono_set (erase_subset _ _)) (by omega)
    let M := 1 + (A.erase s).sup r0
    refine ⟨fun x => if x = s then M else r0 x, fun x hx y hy hxy => ?_⟩
    by_cases hxs : x = s
    · rw [hxs] at hxy; exact absurd hxy (hsink y hy)
    · by_cases hys : y = s
      · rw [hys]
        simp only [hxs, ↓reduceIte, M]
        have : r0 x ≤ (A.erase s).sup r0 := le_sup (mem_erase.mpr ⟨hxs, hx⟩)
        omega
      · simp only [hxs, hys, ↓reduceIte]
        exact hr0 x (mem_erase.mpr ⟨hxs, hx⟩) y (mem_erase.mpr ⟨hys, hy⟩) hxy

/-! ### 4. Deficiency Completion with Projection & Local Puncture Deficit -/

/-- `d`-deficiency completion exposing both embedding `e : V ↪ U` and projection `p : U → V`
with `p (e v) = v` and `F x y = D (p x) (p y)`. -/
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
    · obtain ⟨w, hw⟩ := card_pos.mp (hmin v hv)
      exact ⟨w, fun _ => mem_outN.mp hw⟩
    · exact ⟨v, fun h => (hv h).elim⟩
  choose f hfspec using hchoose
  let gap := fun v => d - (outN D V v).card
  let S : Finset (Σ _ : ℕ, ℕ) := V.sigma (fun v => range (gap v + 1))
  let enc : (Σ _ : ℕ, ℕ) → ℕ := fun pr => Nat.pair pr.1 pr.2
  let U := S.image enc
  let p : ℕ → ℕ := fun x =>
    if (Nat.unpair x).2 = 0 then (Nat.unpair x).1 else f (Nat.unpair x).1
  let F : CH.Digraph := fun x y => D (p x) (p y)
  have henc : Function.Injective enc := by
    rintro ⟨v, i⟩ ⟨w, j⟩ heq
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp heq; rfl
  have hmem (v i : ℕ) (hv : v ∈ V) (hi : i ≤ gap v) : Nat.pair v i ∈ U :=
    mem_image.mpr ⟨⟨v, i⟩, mem_sigma.mpr ⟨hv, mem_range.mpr (by dsimp only; omega)⟩, rfl⟩
  have hp0 (v : ℕ) : p (Nat.pair v 0) = v := by simp [p]
  have hpi (v i : ℕ) (hi : i ≠ 0) : p (Nat.pair v i) = f v := by simp [p, hi]
  have hpV : ∀ x ∈ U, p x ∈ V := by
    intro x hx
    obtain ⟨⟨v, i⟩, hvi, rfl⟩ := mem_image.mp hx
    have hv := (mem_sigma.mp hvi).1
    by_cases hi : i = 0
    · subst i; change p (Nat.pair v 0) ∈ V; rw [hp0]; exact hv
    · change p (Nat.pair v i) ∈ V; rw [hpi v i hi]; exact (hfspec v hv).1
  have hwalk : ∀ {a b m}, Walk F U a b m → Walk D V (p a) (p b) m :=
    fun w => proj_walk hpV (fun _ _ => rfl) w
  refine ⟨F, U, (fun v => Nat.pair v 0), p,
    (fun a m hm hmq w => hf (p a) m hm hmq (hwalk w)), ?_, ?_, ?_, ?_, hp0, hpV, fun _ _ => rfl⟩
  · intro x hx
    have hv := hpV x hx
    let A := (outN D V (p x)).image (fun w => Nat.pair w 0)
    let B := (range (gap (p x))).image (fun i => Nat.pair (p x) (i + 1))
    have hAc : A.card = (outN D V (p x)).card :=
      card_image_of_injective _ (fun a b h => (Nat.pair_eq_pair.mp h).1)
    have hBc : B.card = gap (p x) := by
      rw [card_image_of_injective]
      · exact card_range _
      · intro i j h; have := (Nat.pair_eq_pair.mp h).2; omega
    have hAB : Disjoint A B := by
      apply disjoint_left.mpr
      intro y hyA hyB
      obtain ⟨w, _, hw⟩ := mem_image.mp hyA
      obtain ⟨i, _, hi⟩ := mem_image.mp hyB
      have := (Nat.pair_eq_pair.mp (hw.trans hi.symm)).2; omega
    have hsub : A ∪ B ⊆ outN F U x := by
      intro y hy
      rcases mem_union.mp hy with hyA | hyB
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp hyA
        refine mem_outN.mpr ⟨hmem w 0 (outN_subset hw) (by omega), ?_⟩
        change D (p x) (p (Nat.pair w 0)) = true; rw [hp0]; exact (mem_outN.mp hw).2
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hyB
        have hi' := mem_range.mp hi
        refine mem_outN.mpr ⟨hmem (p x) (i + 1) hv (by omega), ?_⟩
        change D (p x) (p (Nat.pair (p x) (i + 1))) = true
        rw [hpi _ _ (by omega)]; exact (hfspec (p x) hv).2
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hAB, hAc, hBc] at hcard
    dsimp only [gap] at hcard; omega
  · rw [card_image_of_injective _ henc, card_sigma]
    simp only [card_range, sum_add_distrib, sum_const, smul_eq_mul, mul_one, gap]
    omega
  · intro a b h; exact (Nat.pair_eq_pair.mp h).1
  · intro v hv; exact hmem v 0 hv (by omega)

theorem deficiency_bound_of_size {D : CH.Digraph} {V : Finset ℕ} {q d : ℕ}
    (ch : CHdegAt q d) (free : QFree D V q) (hmin : ∀ v ∈ V, 1 ≤ (outN D V v).card)
    (hne : V.Nonempty) :
    q * d < V.card + ∑ v ∈ V, (d - (outN D V v).card) := by
  obtain ⟨F, U, e, _, hf, hdeg, hsz, _, hmem, _, _, _⟩ :=
    exists_deficiency_completion_proj (d := d) free hmin
  obtain ⟨v0, hv0⟩ := hne
  have := ch F U ⟨e v0, hmem v0 hv0⟩ hdeg hf
  omega

theorem puncture_deficit_local {D : CH.Digraph} {V : Finset ℕ} {u q d k m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : k + 1 ≤ q)
    (deg : ∀ x ∈ V, d ≤ (outN D V x).card)
    (ch : CHdegAt q m) (ne : (puncture D V u k).Nonempty)
    (area : (puncture D V u k).card ≤ q * m) :
    d < (bfs D V u (k + 1)).card + m := by
  classical
  by_contra! small
  let P := puncture D V u k
  have pv : P ⊆ V := puncture_sub hu
  have hdeg : ∀ v ∈ P, m ≤ (outN D P v).card := by
    intro v hv
    have hsub : outN D V v ⊆ outN D P v ∪ bfs D V u (k + 1) := by
      intro x hx
      have hx1 := puncture_step free hu time hv hx
      rw [puncture_succ] at hx1
      rcases mem_union.mp hx1 with hp | hb
      · exact mem_union_left _ (mem_outN.mpr ⟨hp, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ hb
    have hc := (deg v (pv hv)).trans ((card_le_card hsub).trans (card_union_le _ _))
    omega
  have hbig := ch D P ne hdeg (free.mono_set pv)
  dsimp only [P] at hbig; omega

/-! ### 5. Unified Retained-Segment Budget (Works for BOTH `puncture(u, k)` AND Shaved Suffix `U_tail`!) -/

theorem cheap_segment {D : CH.Digraph} {N : Finset ℕ} {q : ℕ}
    (hq : 1 ≤ q) (free : QFree D N q) (cap : N.card ≤ 2 * q) :
    ∀ h, h ≤ N.card → ∃ S ⊆ N, S.card = h ∧
      (∀ z ∈ S, (outN D (N \ S) z).card ≤ 1) ∧
      (∑ z ∈ S, (outN D (N \ S) z).card) ≤ N.card - q := by
  classical
  intro h
  induction h with
  | zero => intro _; exact ⟨∅, empty_subset _, card_empty, by simp, by simp⟩
  | succ h ih =>
    intro hn
    obtain ⟨S, sn, sc, one, tot⟩ := ih (by omega)
    let R := N \ S
    have rc : R.card + S.card = N.card := card_sdiff_add_card_eq_card sn
    have ne : R.Nonempty := card_pos.mp (by omega)
    have rs : R ⊆ N := sdiff_subset
    obtain ⟨x, xr, lx⟩ : ∃ x ∈ R, (outN D R x).card ≤ (if R.card ≤ q then 0 else 1) := by
      split
      next le =>
        obtain ⟨x, hx, sink⟩ := exists_sink (free.mono_set rs) ne le
        have empty : outN D R x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
          sink y (mem_outN.mp hy).1 (mem_outN.mp hy).2
        exact ⟨x, hx, by simp [empty]⟩
      next gt =>
        by_contra! no
        have lb := corB hq (free.mono_set rs) (fun v hv => no v hv) ne
        omega
    obtain ⟨xn, xs⟩ := mem_sdiff.mp xr
    let T := insert x S
    have mono (v : ℕ) : (outN D (N \ T) v).card ≤ (outN D R v).card := by
      apply card_le_card
      intro y hy
      obtain ⟨⟨yn, yt⟩, edge⟩ := And.intro (mem_sdiff.mp (mem_outN.mp hy).1) (mem_outN.mp hy).2
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨yn, fun ys => yt (mem_insert_of_mem ys)⟩, edge⟩
    have prev : (∑ z ∈ S, (outN D (N \ T) z).card) ≤ ∑ z ∈ S, (outN D R z).card :=
      sum_le_sum fun z _ => mono z
    have units : (∑ z ∈ S, (outN D R z).card) ≤ h := by
      calc _ ≤ ∑ _z ∈ S, 1 := sum_le_sum one
        _ = h := by simp [sc]
    refine ⟨T, insert_subset xn sn, by simp [T, xs, sc], ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with hzx | zs
      · rw [hzx]; exact (mono x).trans (lx.trans (by split <;> omega))
      · exact (mono z).trans (one z zs)
    · change (∑ z ∈ insert x S, (outN D (N \ T) z).card) ≤ _
      rw [sum_insert xs]
      have mx := mono x
      dsimp only [R] at rc prev units lx mx
      split at lx <;> omega

/-- **Unified retained-segment budget** for ANY closed triple `(U, N, T)` inside `(D, V)`.
Exposes the exact retained subset `S ⊆ N` of cardinality `h`, enabling BOTH the `t + 1` free jump
(since `(U ∪ N) \ (U ∪ S) = N \ S` has size `N.card - h`) AND unified reuse on `U_tail`! -/
theorem closed_shell_retained_budget {D : CH.Digraph} {V U N T : Finset ℕ} {q r d h loss : ℕ}
    (free : QFree D V q) (hq : 1 ≤ q)
    (nv : N ⊆ V) (un : Disjoint U N)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, r ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, r ≤ (outN D V z).card)
    (nq : N.card ≤ 2 * q) (hsize : h ≤ N.card)
    (width : N.card + d ≤ r + h) (safe : 1 ≤ loss ∨ N.card ≤ q) (d1 : 1 ≤ d)
    (short : T.card + loss < r) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + h + h * (d - (loss + 1)) + (N.card - q) := by
  classical
  obtain ⟨S, sn, sc, one, total⟩ := cheap_segment hq (free.mono_set nv) nq h hsize
  have ds : Disjoint U S := un.mono_right sn
  have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨xa, xmiss⟩ := mem_sdiff.mp hx
      refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
      rcases mem_union.mp (closedU v vu xa) with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (mem_sdiff.mpr ⟨a, xs⟩)).elim
    have hcap := card_le_card hsub
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card sn
    have := degU v vu
    omega
  have keep : ∀ z ∈ S, loss + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro z zs
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (closedN z (sn zs) hx) with a | xt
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
    · exact d1.trans (core v a)
    · have := keep v a
      rcases safe with e1 | narrow
      · have := one v a; omega
      · have row := single_le_sum (f := fun z => (outN D (N \ S) z).card)
          (fun _ _ => Nat.zero_le _) a
        omega
  have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
    sum_eq_zero fun z hz => Nat.sub_eq_zero_of_le (core z hz)
  have costs : (∑ z ∈ S, (d - (outN D (U ∪ S) z).card)) ≤ h * (d - (loss + 1)) + (N.card - q) := by
    calc _ ≤ ∑ z ∈ S, (d - (loss + 1) + (outN D (N \ S) z).card) :=
          sum_le_sum fun z hz => by have := keep z hz; omega
      _ = h * (d - (loss + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
          rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), sc]
      _ ≤ _ := Nat.add_le_add_left total _
  refine ⟨S, sn, sc, pos, ?_⟩
  rw [card_union_of_disjoint ds, sum_union ds, zero, zero_add, sc]
  omega

/-- Mixed-degree failure cost inside `(F, Uc)` (used by `DPFloor.dpStep` `s3`). -/
theorem mixed_failure_cost {D : CH.Digraph} {V : Finset ℕ} {u q r k d h e : ℕ}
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
  set U := puncture D V u k
  set N := bfs D V u (k + 1)
  set T := bfs D V u (k + 2)
  have uv : U ⊆ V := puncture_sub hu
  have nv : N ⊆ V := bfs_sub hu _
  have un : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨i, hi, ix⟩ := mem_biUnion.mp xu
    exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) ix xn
  obtain ⟨S, sn, sc, one, total⟩ := cheap_segment (by omega) (free.mono_set nv) nq h hsize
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
    · exact d1.trans (core v a)
    · have := keep v a
      rcases safe with e1 | narrow
      · have := one v a; omega
      · have row := single_le_sum (f := fun z => (outN D (N \ S) z).card)
          (fun _ _ => Nat.zero_le _) a
        omega
  have ne : (U ∪ S).Nonempty := (card_pos.mp (by omega : 0 < S.card)).mono subset_union_right
  have zero : ∑ z ∈ U, (d - (outN D (U ∪ S) z).card) = 0 :=
    sum_eq_zero fun z hz => Nat.sub_eq_zero_of_le (core z hz)
  have costs : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ h * (d - (e + 1)) + (N.card - q) := by
    calc _ ≤ ∑ z ∈ S, (d - (e + 1) + (outN D (N \ S) z).card) :=
          sum_le_sum fun z hz => by have := keep z hz; omega
      _ = h * (d - (e + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
          rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), sc]
      _ ≤ _ := Nat.add_le_add_left total _
  have lb := deficiency_bound_of_size ch (free.mono_set wv) pos ne
  rw [card_union_of_disjoint ds, sum_union ds, zero, zero_add, sc] at lb
  omega

/-! ### 6. Shallow Ball Floor Depth `K q r` (Under Strong Induction `d < r`) -/

def depth (q r d : ℕ) : ℕ := min q (2 + d * (q - d) / r)

def K (q r : ℕ) : ℕ :=
  let d := min (r - 1) ((q + 1) / 2)
  if 2 ≤ d ∧ d < r ∧ 2 * r - 1 ≤ d * d then min (q - q / 2) (depth q r d) else 0

theorem floor_step_ind {D : CH.Digraph} {V : Finset ℕ} {u q r k d p e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k1 : 1 ≤ k) (kq : k + 2 ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q)
    (sq : 2 * r - 1 ≤ d * d) (reach : k * r + d * d ≤ q * d) (ch : CHdegAt q d)
    (core : (puncture D V u k).card = k * r + p)
    (width : (bfs D V u (k + 1)).card + p = r + e) :
    r ≤ (bfs D V u (k + 2)).card + e := by
  by_contra! short
  have er : e < r := by omega
  have big : 0 < k * r := Nat.mul_pos (by omega) (by omega)
  have nextSize : (puncture D V u (k + 1)).card = (k + 1) * r + e := by
    rw [puncture_next_card, core, Nat.add_mul, one_mul]; omega
  by_cases high : d ≤ e + 1
  · have ne : (puncture D V u (k + 1)).Nonempty := card_pos.mp (by omega)
    have hpd := puncture_deficit_local (d := r) (m := d) free hu (by omega) deg ch ne
    by_cases hle : (puncture D V u (k + 1)).card ≤ q * d
    · have h1 := hpd hle
      rw [show k + 1 + 1 = k + 2 by omega] at h1; omega
    · rw [nextSize, Nat.add_mul, one_mul] at hle; omega
  have he1 : e + 1 < d := by omega
  let N := bfs D V u (k + 1)
  have hnq : N.card ≤ 2 * q := by change (bfs D V u (k + 1)).card ≤ 2 * q; omega
  by_cases hlt : p < d + e
  · let h := d + e - p
    have hh : h + p = d + e := Nat.sub_add_cancel (by omega)
    have hsafe : 1 ≤ e ∨ N.card ≤ q := by
      by_cases he0 : e = 0
      · right; change (bfs D V u (k + 1)).card ≤ q; omega
      · left; omega
    obtain ⟨S, sn, sc, pos, cost⟩ := closed_shell_retained_budget (U := puncture D V u k)
      (N := N) (T := bfs D V u (k + 2)) (d := d) (h := h) (loss := e) free (by omega)
      (bfs_sub hu _)
      (by
        apply disjoint_left.mpr; intro x xu xn
        obtain ⟨i, hi, ix⟩ := mem_biUnion.mp xu
        exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) ix xn)
      (fun v hv x hx => by
        have := puncture_step free hu (by omega) hv hx; rwa [puncture_succ] at this)
      (fun z hz x hx => by
        have z1 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ hz
        have := puncture_step free hu (by omega) z1 hx
        rwa [puncture_succ (k := k + 1), puncture_succ (k := k)] at this)
      (fun v hv => deg v (puncture_sub hu hv)) (fun z hz => deg z (bfs_sub hu _ hz))
      hnq (by change h ≤ (bfs D V u (k + 1)).card; omega)
      (by change (bfs D V u (k + 1)).card + d ≤ r + h; omega) hsafe (by omega) short
    have wv : puncture D V u k ∪ S ⊆ V := union_subset (puncture_sub hu) (sn.trans (bfs_sub hu _))
    have ne : (puncture D V u k ∪ S).Nonempty := (card_pos.mp (by omega : 0 < S.card)).mono subset_union_right
    have lb := deficiency_bound_of_size ch (free.mono_set wv) pos ne
    have hqd : q * d < (puncture D V u k).card + h + h * (d - (e + 1)) + (N.card - q) := by omega
    let a := d - (e + 1)
    have ha : d = a + (e + 1) := (Nat.sub_add_cancel (by omega)).symm
    have ident : p + h + h * a + e * e + p * a = d * d := by
      calc p + h + h * a + e * e + p * a
          = (h + p) * (a + 1) + e * e := by ring
        _ = (d + e) * (a + 1) + e * e := by rw [hh]
        _ = (a + (e + 1) + e) * (a + 1) + e * e := by rw [ha]
        _ = (a + (e + 1)) * (a + (e + 1)) := by ring
        _ = d * d := by rw [← ha]
    by_cases hNle : N.card ≤ q
    · have h0 : N.card - q = 0 := by omega
      rw [h0, core] at hqd
      change q * d < k * r + p + h + h * a + 0 at hqd
      omega
    · have hp_lt : p < e := by change ¬ (bfs D V u (k + 1)).card ≤ q at hNle; omega
      have es : e ≤ e * e := by nlinarith [Nat.mul_le_mul_left e (show 1 ≤ e by omega)]
      rw [core] at hqd
      change q * d < k * r + p + h + h * a + ((bfs D V u (k + 1)).card - q) at hqd
      omega
  · by_cases hN0 : N.card = 0
    · have hN0' : (bfs D V u (k + 1)).card = 0 := hN0
      have ne : (puncture D V u k).Nonempty := card_pos.mp (by omega)
      have hdegU : ∀ v ∈ puncture D V u k, r ≤ (outN D (puncture D V u k) v).card := by
        intro v hv
        have hsub : outN D V v ⊆ outN D (puncture D V u k) v := by
          intro x hx
          have hx1 := puncture_step free hu (by omega) hv hx
          rw [puncture_succ] at hx1
          rcases mem_union.mp hx1 with hu' | hn'
          · exact mem_outN.mpr ⟨hu', (mem_outN.mp hx).2⟩
          · exact absurd hn' (card_eq_zero.mp hN0' ▸ notMem_empty x)
        exact (deg v (puncture_sub hu hv)).trans (card_le_card hsub)
      have hdegD : ∀ v ∈ puncture D V u k, d ≤ (outN D (puncture D V u k) v).card :=
        fun v hv => dr.trans (hdegU v hv)
      have hbig := ch D (puncture D V u k) ne hdegD (free.mono_set (puncture_sub hu))
      have hp : p = r + e := by omega
      rw [core] at hbig; omega
    · have hN0' : (bfs D V u (k + 1)).card ≠ 0 := hN0
      have hNle : N.card ≤ q := by change (bfs D V u (k + 1)).card ≤ q; omega
      obtain ⟨S, sn, sc, pos, cost⟩ := closed_shell_retained_budget (U := puncture D V u k)
        (N := N) (T := bfs D V u (k + 2)) (d := d) (h := 1) (loss := e) free (by omega)
        (bfs_sub hu _)
        (by
          apply disjoint_left.mpr; intro x xu xn
          obtain ⟨i, hi, ix⟩ := mem_biUnion.mp xu
          exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) ix xn)
        (fun v hv x hx => by
          have := puncture_step free hu (by omega) hv hx; rwa [puncture_succ] at this)
        (fun z hz x hx => by
          have z1 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ hz
          have := puncture_step free hu (by omega) z1 hx
          rwa [puncture_succ (k := k + 1), puncture_succ (k := k)] at this)
        (fun v hv => deg v (puncture_sub hu hv)) (fun z hz => deg z (bfs_sub hu _ hz))
        hnq (by omega) (by change (bfs D V u (k + 1)).card + d ≤ r + 1; omega)
        (Or.inr hNle) (by omega) short
      have wv : puncture D V u k ∪ S ⊆ V := union_subset (puncture_sub hu) (sn.trans (bfs_sub hu _))
      have ne : (puncture D V u k ∪ S).Nonempty := (card_pos.mp (by omega : 0 < S.card)).mono subset_union_right
      have lb := deficiency_bound_of_size ch (free.mono_set wv) pos ne
      have h0 : N.card - q = 0 := by omega
      have hp_ub : p ≤ r + e - 1 := by omega
      rw [h0, core] at cost
      omega

theorem floor_through_K {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = r) (hu : u ∈ V)
    (hr : 2 ≤ r) (rq : r ≤ q) (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) :
    ∀ j, j ≤ K q r → r * j ≤ (puncture D V u j).card := by
  intro j hj
  have deg : ∀ v ∈ V, r ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have h1 : (bfs D V u 1).card = r := by rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
  by_cases hj2 : j ≤ 2
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp [puncture_zero]
    · rw [puncture_card, Icc_self, sum_singleton]; omega
    · have w2 := bfs_layer2_ge free (by omega) (by omega) rq deg hu h1
      rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
      omega
  unfold K at hj; dsimp only at hj
  split at hj
  next hcert =>
    obtain ⟨d2, dlt, hsq⟩ := hcert
    set d := min (r - 1) ((q + 1) / 2)
    have hjd : j ≤ depth q r d := (le_min_iff.mp hj).2
    unfold depth at hjd
    obtain ⟨hjq, hjdiv⟩ := le_min_iff.mp hjd
    have hprod : d * (q - d) + d * d = q * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    have hmul : (j - 2) * r ≤ d * (q - d) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp (Nat.sub_le_of_le_add (by omega))
    -- Strong induction on j
    have hgen : ∀ m, m ≤ q → (m - 2) * r + d * d ≤ q * d → r * m ≤ (puncture D V u m).card := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro mq mreach
        by_cases hm2 : m ≤ 2
        · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
          · simp [puncture_zero]
          · rw [puncture_card, Icc_self, sum_singleton]; omega
          · have w2 := bfs_layer2_ge free (by omega) (by omega) rq deg hu h1
            rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
            omega
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        have prev (a : ℕ) (ha : a ≤ k + 1) : r * a ≤ (puncture D V u a).card := by
          apply ih a (by omega) (by omega)
          have h1 := Nat.mul_le_mul_right r (show a - 2 ≤ k by omega)
          simp only [Nat.add_sub_cancel] at mreach
          omega
        let p := (puncture D V u k).card - k * r
        let e := (puncture D V u (k + 1)).card - (k + 1) * r
        have pc : (puncture D V u k).card = k * r + p := by
          have := prev k (by omega); dsimp [p]; rw [Nat.mul_comm] at this; omega
        have ec : (puncture D V u (k + 1)).card = (k + 1) * r + e := by
          have := prev (k + 1) le_rfl; dsimp [e]; rw [Nat.mul_comm] at this; omega
        have hnxt := puncture_next_card D V u k
        have hwidth : (bfs D V u (k + 1)).card + p = r + e := by
          rw [Nat.add_mul, one_mul] at ec; omega
        have hstep := floor_step_ind free hu deg (by omega) mq d2 (by omega) rq hsq
          (by simpa using mreach) (hInd d (by omega) dlt) pc hwidth
        have hnxt2 := puncture_next_card D V u (k + 1)
        rw [show k + 1 + 1 = k + 2 by omega] at hnxt2
        rw [Nat.mul_comm, Nat.add_mul, show 2 * r = r + r by ring]
        rw [Nat.add_mul, one_mul] at ec; omega
    exact hgen j hjq (by omega)
  next => omega

/-! ### 7. Successor Assembly (`ch_of_successors`) & Known Base Regions (`r ≤ 9`, `q > 2r - 6`) -/

/-- **Successor assembly with odd-`q` allowance:**
If every `r`-regular `q`-free graph satisfies the successor floor at every depth `k + 2` in
`(K q r, q - q/2]` (with a 1-unit allowance at the top odd radius `q - q/2`), then `CHdegAt q r` holds! -/
theorem ch_of_successors {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (succ : ∀ k, K q r < k + 2 → k + 2 ≤ q - q / 2 →
      ∀ {D : CH.Digraph} {V : Finset ℕ} {u e : ℕ}, QFree D V q → u ∈ V →
        (∀ v ∈ V, (outN D V v).card = r) →
        (∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card) →
        (puncture D V u (k + 1)).card = r * (k + 1) + e →
        r ≤ (bfs D V u (k + 2)).card + (e + allowance q (k + 2))) :
    CHdegAt q r := by
  intro D V ne deg free
  obtain ⟨F, _, fFree, reg⟩ := exists_out_regular free deg
  have floors : ∀ j, j ≤ q - q / 2 → ∀ u ∈ V, r * j ≤ (puncture F V u j).card + allowance q j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro half u hu
      by_cases shallow : j ≤ K q r
      · have := floor_through_K fFree reg hu r2 rq hInd j shallow; omega
      by_cases small : j ≤ 1
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simp [puncture_zero]
        · rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN fFree (by omega) hu, reg u hu]
          omega
      let k := j - 2
      have hjeq : j = k + 2 := by dsimp [k]; omega
      have low : ∀ v ∈ V, ∀ t, t < k + 2 → r * t ≤ (puncture F V v t).card := by
        intro v hv t lt
        have ht := ih t (by omega) (by omega) v hv
        have ha : allowance q t = 0 := by unfold allowance; split_ifs <;> omega
        omega
      obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
      have hw := succ k (by omega) (by omega) fFree hu reg low prev
      have hnxt := puncture_next_card F V u (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at hnxt
      rw [hjeq, Nat.mul_succ, hnxt, prev]
      omega
  by_contra! fail
  let m := q / 2
  have hinner : ∀ v ∈ V, r * m + 1 ≤ (ball F V v m).card := by
    intro v hv
    have f := floors m (by dsimp [m]; omega) v hv
    have al : allowance q m = 0 := by unfold allowance; split_ifs <;> omega
    rw [ball_card_puncture hv]; omega
  have hsmall : ∀ v ∈ V, r * (q - 2 * m) + 1 ≤ (ball F V v (q - 2 * m)).card := by
    intro v hv
    by_cases hodd : q % 2 = 1
    · rw [show q - 2 * m = 1 by dsimp [m]; omega, Nat.mul_one, ball_card_puncture hv,
        puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN fFree (by omega) hv, reg v hv]
    · rw [show q - 2 * m = 0 by dsimp [m]; omega, Nat.mul_zero, Nat.zero_add,
        ball_card_puncture hv, puncture_zero, card_empty]
  have houter : ∀ v ∈ V, r * (q - m) + (1 - allowance q (q - m)) ≤ (ball F V v (q - m)).card := by
    intro v hv
    have f := floors (q - m) (by dsimp [m]; omega) v hv
    have al : allowance q (q - m) ≤ 1 := by unfold allowance; split_ifs <;> omega
    rw [ball_card_puncture hv]; omega
  apply LeanCH.BR.TightPair.tight_pair_host fFree (by dsimp [m]; omega) ne fail hinner houter hsmall
  have hmul : q * r = r * m + r * (q - m) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by dsimp [m]; omega), Nat.mul_comm]
  omega

/-- A `q`-free digraph on `range n` has no directed cycle of length at most `q`. -/
theorem noShort_of_qfree {G : CH.Digraph} {n q : ℕ}
    (free : QFree G (range n) q) : ¬ CH.HasDirectedCycleAtMost G n q := by
  rintro ⟨L, hcyc, hlen⟩
  cases L with
  | nil => exact hcyc.elim
  | cons v t =>
    obtain ⟨_, _, hmem, hedges, hclose⟩ := hcyc
    have hwalk_chain : ∀ (a : ℕ) (xs : List ℕ),
        (∀ x ∈ xs, x < n) → CH.EdgesFrom G a xs →
        Walk G (range n) a (xs.getLastD a) xs.length := by
      intro a xs
      induction xs generalizing a with
      | nil => intro _ _; exact .refl a
      | cons b rest ih =>
        intro hxm hed
        obtain ⟨hab, hrest⟩ := hed
        have hb : b < n := hxm b (by simp)
        have hw := ih b (fun x hx => hxm x (by simp [hx])) hrest
        have hlast : (b :: rest).getLastD a = rest.getLastD b := by
          cases rest <;> rfl
        rw [hlast]
        exact Walk.step (mem_range.mpr hb) hab hw
    have hw_open := hwalk_chain v t (fun x hx => hmem x (by simp [hx])) hedges
    have hv : v < n := hmem v (by simp)
    have hw_closed : Walk G (range n) v v (t.length + 1) :=
      hw_open.snoc (mem_range.mpr hv) hclose
    exact free v (t.length + 1) (by omega) (by simpa using hlen) hw_closed

/-- Relabel a finite host by its ranks. Short walks and the minimum degree use the same labelling. -/
theorem range_host_of_qfree {q r : ℕ} {D : CH.Digraph} {W : Finset ℕ} (hq : 1 ≤ q)
    (free : QFree D W q) (deg : ∀ v ∈ W, r ≤ (outN D W v).card) :
    ∃ G : CH.Digraph, CH.Loopless G W.card ∧ CH.MinOutdegreeAtLeast G W.card r ∧
      QFree G (range W.card) q := by
  classical
  let n := W.card
  let e : ℕ → ℕ := fun i => if hi : i < n then (W.equivFin.symm ⟨i, hi⟩).val else 0
  have he_mem : ∀ i < n, e i ∈ W := fun i hi => by
    simp only [e, hi, ↓reduceDIte]; exact (W.equivFin.symm ⟨i, hi⟩).property
  let G : CH.Digraph := fun i j => decide (i < n ∧ j < n ∧ D (e i) (e j) = true)
  have hloop : CH.Loopless G n := by
    intro i hi
    simp only [G, decide_eq_false_iff_not, not_and]
    intro _ _; exact loopfree free hq (he_mem i hi)
  have hdegG : CH.MinOutdegreeAtLeast G n r := by
    intro i hi
    have hdeg_e := deg (e i) (he_mem i hi)
    let f : ℕ → ℕ := fun x => if hx : x ∈ W then (W.equivFin ⟨x, hx⟩).val else 0
    let S := (outN D W (e i)).image f
    have hSc : r ≤ S.card := by
      have hinj : Set.InjOn f (outN D W (e i)) := by
        intro a ha b hb hab
        have haW := outN_subset ha; have hbW := outN_subset hb
        simp only [f, haW, hbW, ↓reduceDIte] at hab
        have := W.equivFin.injective (Fin.ext hab)
        exact congrArg Subtype.val this
      rw [card_image_of_injOn hinj]; exact hdeg_e
    obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq hSc
    refine ⟨T.toList, by simpa using hTc, T.nodup_toList, fun j hj => ?_⟩
    have hjS := hTS (mem_toList.mp hj)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hjS
    have hxW := outN_subset hx
    have hfi : f x < n := by simp only [f, hxW, ↓reduceDIte]; exact (W.equivFin ⟨x, hxW⟩).isLt
    have hefx : e (f x) = x := by
      have hfin : (⟨f x, hfi⟩ : Fin n) = W.equivFin ⟨x, hxW⟩ := by
        ext; simp only [f, hxW, ↓reduceDIte]
      simp only [e, hfi, ↓reduceDIte, hfin]
      simp
    exact ⟨hfi, decide_eq_true ⟨hi, hfi, hefx.symm ▸ (mem_outN.mp hx).2⟩⟩
  have hfreeG : QFree G (range n) q := by
    intro a m hm1 hmq w
    have hwD : Walk D W (e a) (e a) m := by
      have aux : ∀ {x y k}, Walk G (range n) x y k → Walk D W (e x) (e y) k := by
        intro x y k wk
        induction wk with
        | refl => exact .refl _
        | step hb hab _ ih =>
          obtain ⟨_, hj, hde⟩ := of_decide_eq_true hab
          exact .step (he_mem _ hj) hde ih
      exact aux w
    exact free (e a) m hm1 hmq hwD
  exact ⟨G, hloop, hdegG, hfreeG⟩

/-- info: 'LeanCH.AboveDiagonal.range_host_of_qfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms range_host_of_qfree

/-- Bridge from `CH.HasDirectedCycleAtMost` on `Finset.range n` to vertex-set `CHdegAt q r`. -/
theorem chdegAt_of_range {q r : ℕ} (hq : 1 ≤ q)
    (h : ∀ (n : ℕ) (D : CH.Digraph), 0 < n → n ≤ q * r → CH.Loopless D n →
      CH.MinOutdegreeAtLeast D n r → CH.HasDirectedCycleAtMost D n q) :
    CHdegAt q r := by
  intro D W ne deg free
  by_contra! cap
  obtain ⟨G, loopless, degree, hf⟩ := range_host_of_qfree hq free deg
  exact noShort_of_qfree hf (h W.card G (card_pos.mpr ne) cap loopless degree)

theorem ch_base_zero (q : ℕ) : CHdegAt q 0 := fun _ _ ne _ _ => by
  simpa using card_pos.mpr ne

theorem ch_base_one {q : ℕ} : CHdegAt q 1 := by
  intro D W ne deg free
  by_contra! hle
  obtain ⟨s, hs, hsink⟩ := exists_sink free ne (by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (by have := deg s hs; omega : 0 < (outN D W s).card)
  exact hsink y (mem_outN.mp hy).1 (mem_outN.mp hy).2

theorem ch_base_r_le_9 {q r : ℕ} (r1 : 1 ≤ r) (r9 : r ≤ 9) (rq : r ≤ q) : CHdegAt q r := by
  apply chdegAt_of_range (by omega)
  intro n D hn hle hloop hdeg
  have hceil : CH.ceilDiv n r ≤ q := by
    unfold CH.ceilDiv
    exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)).mpr (by
      have := Nat.mul_comm q r; omega)
  obtain ⟨L, hL, hlen⟩ := LeanCH.Results.degree_one_to_nine D hn r1 r9 hloop hdeg
  exact ⟨L, hL, hlen.trans hceil⟩

theorem ch_above_top_strip {q r : ℕ} (r1 : 1 ≤ r) (strip : 2 * r - 6 < q) :
    CHdegAt q r := by
  apply chdegAt_of_range (by omega)
  intro n D hn hle hloop hdeg
  by_cases hbig : 2 * r - 6 < CH.ceilDiv n r
  · have hceil : CH.ceilDiv n r ≤ q := by
      unfold CH.ceilDiv
      exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)).mpr (by
        have := Nat.mul_comm q r; omega)
    obtain ⟨L, hL, hlen⟩ := LeanCH.Results.above_top_strip D hn (by omega) hloop hdeg hbig
    exact ⟨L, hL, hlen.trans hceil⟩
  · let n' := max n ((q - 1) * r + 1)
    let p : ℕ → ℕ := fun i => if i < n then i else 0
    let D' : CH.Digraph := fun i j => D (p i) (p j)
    have hloop' : CH.Loopless D' n' := fun i _ => hloop (p i) (by dsimp [p]; split_ifs <;> omega)
    have hdeg' : CH.MinOutdegreeAtLeast D' n' r := fun i _ => by
      obtain ⟨L, hLlen, hLnd, hLsub⟩ := hdeg (p i) (by dsimp [p]; split_ifs <;> omega)
      refine ⟨L, hLlen, hLnd, fun w hw => ?_⟩
      obtain ⟨hwn, hdw⟩ := hLsub w hw
      refine ⟨by dsimp [n']; omega, ?_⟩
      change D (p i) (p w) = true
      rw [show p w = w by simp only [p, hwn, ↓reduceIte]]
      exact hdw
    have hceil' : CH.ceilDiv n' r = q := by
      have hqr : (q - 1) * r + 1 ≤ q * r := by
        have : q * r = (q - 1) * r + r := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]; rw [Nat.add_mul, one_mul]
        omega
      have hn'le : n' ≤ q * r := max_le hle hqr
      have hn'ge : (q - 1) * r + 1 ≤ n' := le_max_right _ _
      unfold CH.ceilDiv
      have hle' : (n' + r - 1) / r ≤ q :=
        (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r)).mpr (by
          have := Nat.mul_comm q r; omega)
      have hge' : q ≤ (n' + r - 1) / r :=
        (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by
          have : q * r = (q - 1) * r + r := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega]; rw [Nat.add_mul, one_mul]
          omega)
      omega
    have hcyc' := LeanCH.Results.above_top_strip D' (by dsimp [n']; omega) (by omega) hloop' hdeg'
      (by rw [hceil']; exact strip)
    rw [hceil'] at hcyc'
    by_contra hno
    have hfreeD := LeanCH.BR.BRq2.qfree_of_noShort hloop hno
    have hfreeD' : QFree D' (range n') q := by
      intro a m hm1 hmq w
      have hwD : Walk D (range n) (p a) (p a) m :=
        proj_walk (D := D) (F := D') (W := range n) (U := range n') (p := p)
          (fun x _ => mem_range.mpr (by dsimp only [p]; split_ifs <;> omega)) (fun _ _ => rfl) w
      exact hfreeD (p a) m hm1 hmq hwD
    exact noShort_of_qfree hfreeD' hcyc'

end LeanCH.AboveDiagonal
