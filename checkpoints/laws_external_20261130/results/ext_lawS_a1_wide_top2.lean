import checkpoints.shen_extension.EqualLayerTransit

/-!
# Law S for a Wide Top of Width `≤ q + 1` at Slack `q ≥ r + 1`
## (Brief 2, Deliverable A1 — Kills `[12,12,12,14 | ≤ 10]` at `(13,12)` and `[11,11,11,13 | ≤ 9]` at `(12,11)`)

Generic in `q`, `r`, `k`, `D`, `V`, `L`. No fixed numeric cells, no `sorry`, no `native_decide`,
no `keep` hypothesis, no `nodeep` hypothesis. Self-contained (imports only
`checkpoints.shen_extension.EqualLayerTransit`).

## Main results

1. **`lawS_wide_top_q1`**: Flat prefix `L 1 … L (k-1)` of width `r`, wide top `|L k| ≤ q + 1`,
   `4 ≤ r`, `r + 1 ≤ q`, `2 ≤ k`, `k ≤ r`, `k + 2 ≤ q`, BFS depth walks, quota, step,
   predecessors on `L k`, `Disjoint (L (k-1)) (L k)`:
   **some `z ∈ L k` has at most one head outside `L (k+1)`** (`(outN D V z \ L (k+1)).card ≤ 1`).
2. **`lawS_wide_top_q1_payment`**: hence **`r ≤ (L (k+1)).card + 1`**.
3. **`wide_top_q1_no_dip`**: climb-ready profile form: `(L (k+1)).card + 2 ≤ r → False`.
   At `q = r + 1`, `|L k| = r + 2 = q + 1`, this directly kills the **unique** shortest survivor
   `[12, 12, 12, 14 | ≤ 10]` at `(13, 12)` and `[11, 11, 11, 13 | ≤ 9]` at `(12, 11)`.

## Proof idea (at `q = r + 1`, `|L k| ≤ r + 2`)
- `noBack_lt` (`r < q`) gives forward-closure on `L 1 … L (k-1)` (zero tails below `L k`).
- Let `Z ⊆ L k` be the vertices with a deep head in `L 0 … L (k-2)`.
- If `Z = ∅`, `lcv2` on `(L (k-1), L k)` finishes immediately.
- If `Z ≠ ∅`, for each `z ∈ Z` (`z → y ∈ L j`, BFS predecessor `p_z ∈ L (k-1)`), `rigid_reach`
  on the flat block `L j … L (k-1)` shows every `a ∈ L (k-1) \ {p_z}` is reached from `y` within
  `k - 1 - j` steps, so `a` misses `p_z`, `z`, and every in-neighbour of `z` in `L k`.
- Hence `|Z| ≤ 2` (else a sink of `L (k-1) \ {p_1, p_2, p_3}` misses 3 vertices of `L k`).
- Setting `P = {p_z : z ∈ Z}`, `U = Z ∪ N^-(Z) ∩ L k`, `A* = L (k-1) \ P`, `B* = L k \ U`:
  every `a ∈ A*` keeps all `≥ r` heads in `A* ∪ B*`; a sink `s` of `A*` forces `r ≤ |B*|`, so
  `|U| ∈ {1, 2}`.
  - If `|U| = 1`, then `U = Z`, `|P| = 1`, `|B*| ≤ q`, every `b ∈ B*` loses at most `{p_1}`
    (keeping `≥ 1` head in `A* ∪ B*`), contradicting `lc_short`.
  - If `|U| = 2`, then `|B*| = r`, so `s` fans onto all of `B*`; hence no `b ∈ B*` can point
    into `P` (closing `z → y ⇝ s → b → p_z → z` of length `≤ k + 2 ≤ q`), and `b` loses at most
    `U \ Z` (size `≤ 1`), keeping `≥ 1` head in `A* ∪ B*`, again contradicting `lc_short`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ExtLawSA1WideTop2
open Finset BRq2 BRq3


/-- Vertices of `X` strictly above `x` in the rank `h`. -/
def above (h : ℕ → ℕ) (X : Finset ℕ) (x : ℕ) : Finset ℕ := X.filter (fun w => h x < h w)

/-- `x` is reached from `y` by a walk of at most `s` arcs. -/
def Near (D : CH.Digraph) (V : Finset ℕ) (y s x : ℕ) : Prop := ∃ m, m ≤ s ∧ Walk D V y x m

theorem Near.mono {D : CH.Digraph} {V : Finset ℕ} {y s s' x : ℕ} (n : Near D V y s x)
    (le : s ≤ s') : Near D V y s' x := by
  obtain ⟨m, ms, w⟩ := n; exact ⟨m, ms.trans le, w⟩

theorem Near.next {D : CH.Digraph} {V : Finset ℕ} {y s x w : ℕ} (n : Near D V y s x)
    (hw : w ∈ outN D V x) : Near D V y (s+1) w := by
  obtain ⟨m, ms, wk⟩ := n
  exact ⟨m+1, by omega, wk.snoc (mem_outN.mp hw).1 (mem_outN.mp hw).2⟩

theorem above_card_lt {h : ℕ → ℕ} {X : Finset ℕ} {x : ℕ} (xm : x ∈ X) :
    (above h X x).card + 1 ≤ X.card := by
  have sub : above h X x ⊆ X.erase x := fun w wm =>
    mem_erase.mpr ⟨fun e => by subst e; simp [above] at wm, (mem_filter.mp wm).1⟩
  have := card_le_card sub
  rw [card_erase_of_mem xm] at this
  have := card_pos.mpr ⟨x, xm⟩
  omega

/-- A set `S ⊆ X` has a member with at most `|X| - |S|` vertices above it. -/
theorem exists_top (h : ℕ → ℕ) {X S : Finset ℕ} (sub : S ⊆ X) (ne : S.Nonempty) :
    ∃ x ∈ S, (above h X x).card + S.card ≤ X.card := by
  obtain ⟨x, xm, hx⟩ := exists_max_image S h ne
  refine ⟨x, xm, ?_⟩
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) sub)
  · rw [disjoint_left]
    intro w wa ws
    have := (mem_filter.mp wa).2
    have := hx w ws
    omega

/-- Among heads `H` above `x`, the top one has `|H|` fewer vertices above it. -/
theorem exists_head (h : ℕ → ℕ) {X H : Finset ℕ} {x : ℕ} (sub : H ⊆ X) (ne : H.Nonempty)
    (up : ∀ w ∈ H, h x < h w) :
    ∃ w ∈ H, (above h X w).card + H.card ≤ (above h X x).card := by
  obtain ⟨w, wm, hw⟩ := exists_max_image H h ne
  refine ⟨w, wm, ?_⟩
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro u um
    rcases mem_union.mp um with u1 | u2
    · obtain ⟨uX, lt⟩ := mem_filter.mp u1
      exact mem_filter.mpr ⟨uX, (up w wm).trans lt⟩
    · exact mem_filter.mpr ⟨sub u2, up u u2⟩
  · rw [disjoint_left]
    intro u ua uh
    have := (mem_filter.mp ua).2
    have := hw u uh
    omega

/-- The hypotheses of the flat setting. -/
structure Flat (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (h : ℕ → ℕ → ℕ)
    (r t : ℕ) (e b : ℕ → ℕ) : Prop where
  size : ∀ i, i ≤ t → (L i).card ≤ r + e i
  rank : ∀ i, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h i x < h i w
  quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card + b v
  step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1)

/-- The invariant at layer `i` with slack `K`. -/
def Good (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (h : ℕ → ℕ → ℕ) (r y i K : ℕ) :
    Prop :=
  r ≤ K ∨ (∃ x ∈ L i, Near D V y i x ∧ (above (h i) (L i) x).card + i + 1 ≤ r + K) ∨
    (∃ x ∈ L i, Near D V y (i+1) x ∧ (above (h i) (L i) x).card ≤ K)

theorem Good.mono {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {h : ℕ → ℕ → ℕ}
    {r y i K K' : ℕ} (g : Good D V L h r y i K) (le : K ≤ K') : Good D V L h r y i K' := by
  rcases g with g | ⟨x, xm, n, c⟩ | ⟨x, xm, n, c⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨x, xm, n, by omega⟩)
  · exact Or.inr (Or.inr ⟨x, xm, n, by omega⟩)

namespace Flat

variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {h : ℕ → ℕ → ℕ} {r t : ℕ}
  {e b : ℕ → ℕ}

theorem split (F : Flat D V L h r t e b) {i x : ℕ} (hi : i < t) (xm : x ∈ L i) :
    r ≤ (outN D V x ∩ L i).card + (outN D V x ∩ L (i+1)).card + b x := by
  have sub : outN D V x ⊆ (outN D V x ∩ L i) ∪ (outN D V x ∩ L (i+1)) := by
    intro w wm
    rcases mem_union.mp (F.step i hi x xm wm) with a | a
    · exact mem_union_left _ (mem_inter.mpr ⟨wm, a⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨wm, a⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := F.quota i hi x xm
  omega

theorem in_le (F : Flat D V L h r t e b) {i x : ℕ} (hi : i < t) (xm : x ∈ L i) :
    (outN D V x ∩ L i).card ≤ (above (h i) (L i) x).card := by
  apply card_le_card
  intro w wm
  obtain ⟨wo, wl⟩ := mem_inter.mp wm
  exact mem_filter.mpr ⟨wl, F.rank i hi x xm w wl (mem_outN.mp wo).2⟩

theorem descend (F : Flat D V L h r t e b) {i x s y : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y s x) (ne : (outN D V x ∩ L i).Nonempty) :
    ∃ x' ∈ L i, Near D V y (s+1) x' ∧
      (above (h i) (L i) x').card + (outN D V x ∩ L i).card ≤ (above (h i) (L i) x).card := by
  obtain ⟨w, wm, le⟩ := exists_head (h i) (X := L i) (x := x) inter_subset_right ne
    (fun w wm => F.rank i hi x xm w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2)
  exact ⟨w, (mem_inter.mp wm).2, near.next (mem_inter.mp wm).1, le⟩

theorem push (F : Flat D V L h r t e b) {i x s y : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y s x) :
    r ≤ (outN D V x ∩ L i).card + b x ∨
      ∃ z ∈ L (i+1), Near D V y (s+1) z ∧
        (above (h (i+1)) (L (i+1)) z).card ≤ e (i+1) + b x + (outN D V x ∩ L i).card := by
  have sp := F.split hi xm
  by_cases ne : (outN D V x ∩ L (i+1)).Nonempty
  · right
    obtain ⟨z, zm, le⟩ := exists_top (h (i+1)) (X := L (i+1)) inter_subset_right ne
    have sz := F.size (i+1) (by omega)
    refine ⟨z, (mem_inter.mp zm).2, near.next (mem_inter.mp zm).1, ?_⟩
    omega
  · left
    rw [not_nonempty_iff_eq_empty.mp ne, card_empty] at sp
    omega

theorem iterate (F : Flat D V L h r t e b) {i x s y : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y s x) (k : ℕ) :
    (∃ x' ∈ L i, Near D V y (s+k) x' ∧
      (outN D V x' ∩ L i).card + k ≤ (above (h i) (L i) x).card) ∨
      (∃ x' ∈ L i, Near D V y (s+k) x' ∧ (outN D V x' ∩ L i).card = 0) := by
  suffices ∃ x' ∈ L i, Near D V y (s+k) x' ∧
      ((outN D V x' ∩ L i).card = 0 ∨ (above (h i) (L i) x').card + k ≤ (above (h i) (L i) x).card) by
    obtain ⟨x', xm', n', alt⟩ := this
    rcases alt with z | lt
    · exact Or.inr ⟨x', xm', n', z⟩
    · have := F.in_le hi xm'
      exact Or.inl ⟨x', xm', n', by omega⟩
  induction k with
  | zero => exact ⟨x, xm, near, Or.inr (by omega)⟩
  | succ k ih =>
    obtain ⟨x', xm', n', alt⟩ := ih
    by_cases ne : (outN D V x' ∩ L i).Nonempty
    · have pos := card_pos.mpr ne
      rcases alt with z | lt
      · omega
      obtain ⟨x'', xm'', n'', le⟩ := F.descend hi xm' n' ne
      exact ⟨x'', xm'', n'', Or.inr (by omega)⟩
    · rw [not_nonempty_iff_eq_empty] at ne
      exact ⟨x', xm', n'.mono (by omega), Or.inl (by rw [ne, card_empty])⟩

/-- From a vertex reached within `i + 1`, with `d + b x ≤ c`, the invariant at `i + 1`. -/
theorem two (F : Flat D V L h r t e b) {i x y c : ℕ} (hi : i < t) (xm : x ∈ L i)
    (near : Near D V y (i + 1) x) (hc : (outN D V x ∩ L i).card + b x ≤ c) :
    Good D V L h r y (i+1) (c + e (i+1)) := by
  rcases F.push hi xm near with g | ⟨z, zm, n, le⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr ⟨z, zm, n, by omega⟩)

theorem good_step (F : Flat D V L h r t e b) {i K y : ℕ} (hi : i < t)
    (g : Good D V L h r y i K) :
    Good D V L h r y (i+1) (K + e (i+1) + ∑ v ∈ L i, b v) := by
  classical
  have single : ∀ v ∈ L i, b v ≤ ∑ v ∈ L i, b v := fun v vm =>
    single_le_sum (fun _ _ => Nat.zero_le _) vm
  have pair : ∀ v ∈ L i, ∀ w ∈ L i, v ≠ w → b v + b w ≤ ∑ v ∈ L i, b v := by
    intro v vm w wm ne
    rw [← sum_pair ne]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro u um
    rcases mem_insert.mp um with rfl | um
    · exact vm
    · rw [mem_singleton.mp um]; exact wm
  rcases g with g | ⟨x, xm, n, c⟩ | ⟨x, xm, n, c⟩
  · exact Or.inl (by omega)
  · -- case 1: `x` reached within `i`, `μ x + i + 1 ≤ r + K`
    have dle := F.in_le hi xm
    have bx := single x xm
    by_cases da : (outN D V x ∩ L i).card = (above (h i) (L i) x).card
    · -- an in-layer sink reached within `i + 1`
      obtain ⟨x0, x0m, n0, z0⟩ : ∃ x0 ∈ L i, Near D V y (i+1) x0 ∧
          (outN D V x0 ∩ L i).card = 0 := by
        by_cases d0 : (outN D V x ∩ L i).card = 0
        · exact ⟨x, xm, n.mono (by omega), d0⟩
        · obtain ⟨x', xm', n', le⟩ := F.descend hi xm n (card_pos.mp (by omega))
          have := F.in_le hi xm'
          exact ⟨x', xm', n', by omega⟩
      have := single x0 x0m
      exact (F.two hi x0m n0 (c := b x0) (by omega)).mono (by omega)
    · rcases F.push hi xm n with g | ⟨z, zm, nz, le⟩
      · by_cases d0 : (outN D V x ∩ L i).card = 0
        · exact Or.inl (by omega)
        obtain ⟨x', xm', n', le⟩ := F.descend hi xm n (card_pos.mp (by omega))
        have ne : x ≠ x' := by rintro rfl; omega
        have := pair x xm x' xm' ne
        have := F.in_le hi xm'
        exact (F.two hi xm' n' (c := (above (h i) (L i) x').card + b x') (by omega)).mono
          (by omega)
      · refine Or.inr (Or.inl ⟨z, zm, nz, ?_⟩)
        omega
  · -- case 2: `x` reached within `i + 1`, `μ x ≤ K`
    have := F.in_le hi xm
    have := single x xm
    exact (F.two hi xm n (c := K + b x) (by omega)).mono (by omega)

theorem final (F : Flat D V L h r t e b) {u K y : ℕ} (tu : t = u + 1)
    (g : Good D V L h r y u K) (M : Finset ℕ) (Mt : M ⊆ L t)
    (far : ∀ z ∈ M, ¬ Near D V y (max (t+1) r) z) :
    M.card ≤ K + e t + ∑ v ∈ L u, b v := by
  classical
  subst tu
  have sizeT := F.size (u+1) le_rfl
  have hu : u < u + 1 := Nat.lt_succ_self u
  -- a vertex of `L u` reached within `T - 1` with at most `K` in-layer heads
  have key : r ≤ K ∨ ∃ x ∈ L u, Near D V y (max (u+1+1) r - 1) x ∧
      (outN D V x ∩ L u).card ≤ K := by
    rcases g with g | ⟨x, xm, n, c⟩ | ⟨x, xm, n, c⟩
    · exact Or.inl g
    · rcases F.iterate hu xm n (max (u+1+1) r - 1 - u) with ⟨x', xm', n', le⟩ | ⟨x', xm', n', z⟩
      · refine Or.inr ⟨x', xm', n'.mono (by omega), ?_⟩
        have : r ≤ max (u+1+1) r := le_max_right _ _
        omega
      · exact Or.inr ⟨x', xm', n'.mono (by omega), by omega⟩
    · have := F.in_le hu xm
      exact Or.inr ⟨x, xm, n.mono (by omega), by omega⟩
  rcases key with g | ⟨x, xm, n, c⟩
  · have := card_le_card Mt
    omega
  · have sp := F.split hu xm
    have bx : b x ≤ ∑ v ∈ L u, b v := single_le_sum (fun _ _ => Nat.zero_le _) xm
    have dis : Disjoint M (outN D V x ∩ L (u+1)) := by
      rw [disjoint_left]
      intro z zM zF
      exact far z zM ((n.next (mem_inter.mp zF).1).mono (by omega))
    have := card_le_card (union_subset Mt (inter_subset_right : outN D V x ∩ L (u+1) ⊆ L (u+1)))
    rw [card_union_of_disjoint dis] at this
    omega

end Flat

/-- **FL_e (rank form).** For `y ∈ L 0`, the vertices of `L t` not reached within
`max (t+1) r` steps number at most `e 0 + … + e t + Σ_{j<t} Σ_{v ∈ L j} b v`. -/
theorem flat_excess {D : CH.Digraph} {V : Finset ℕ} {r t y : ℕ} (L : ℕ → Finset ℕ)
    (h : ℕ → ℕ → ℕ) (e b : ℕ → ℕ) (t1 : 1 ≤ t)
    (size : ∀ i, i ≤ t → (L i).card = r + e i)
    (rank : ∀ i, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h i x < h i w)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card + b v)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (start : y ∈ L 0) (M : Finset ℕ) (Mt : M ⊆ L t)
    (far : ∀ z ∈ M, ¬ ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m) :
    M.card ≤ (∑ j ∈ range (t+1), e j) + ∑ j ∈ range t, ∑ v ∈ L j, b v := by
  have F : Flat D V L h r t e b := ⟨fun i hi => (size i hi).le, rank, quota, step⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have inv : ∀ i, i ≤ u → Good D V L h r y i
      ((∑ j ∈ range (i+1), e j) + ∑ j ∈ range i, ∑ v ∈ L j, b v) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨y, start, ⟨0, le_rfl, .refl y⟩, ?_⟩)
      have := above_card_lt (h := h 0) start
      rw [size 0 (by omega)] at this
      simp
      omega
    | succ i ih =>
      intro hi
      have g := F.good_step (by omega : i < u + 1) (ih (by omega))
      refine g.mono (le_of_eq ?_)
      rw [sum_range_succ e (i+1), sum_range_succ (fun j => ∑ v ∈ L j, b v) i]
      ring
  have := F.final rfl (inv u le_rfl) M Mt far
  rw [sum_range_succ e (u+1), sum_range_succ (fun j => ∑ v ∈ L j, b v) u]
  omega

/-- **FL (rank form).** Widths `r`, out-degree `≥ r`: every `z ∈ L t` is reached from every
`y ∈ L 0` within `max (t+1) r` steps. -/
theorem flat_lemma {D : CH.Digraph} {V : Finset ℕ} {r t y : ℕ} (L : ℕ → Finset ℕ)
    (h : ℕ → ℕ → ℕ) (t1 : 1 ≤ t)
    (size : ∀ i, i ≤ t → (L i).card = r)
    (rank : ∀ i, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h i x < h i w)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (start : y ∈ L 0) {z : ℕ} (goal : z ∈ L t) :
    ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m := by
  by_contra no
  have := flat_excess L h (fun _ => 0) (fun _ => 0) t1 (fun i hi => size i hi) rank
    (fun i hi v vm => by simpa using quota i hi v vm) step start {z}
    (singleton_subset_iff.mpr goal) (fun w wm => by rw [mem_singleton.mp wm]; exact no)
  simp at this

/-- A set with no closed walk of length `1..q` inside it and at most `q` vertices has a rank
increasing along its arcs. -/
theorem exists_rank {D : CH.Digraph} {q : ℕ} : ∀ (W : Finset ℕ), QFree D W q → W.card ≤ q →
    ∃ h : ℕ → ℕ, ∀ x ∈ W, ∀ w ∈ W, D x w = true → h x < h w := by
  classical
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro free small
    rcases W.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨s, sm, stop⟩ := exists_sink free ne small
    obtain ⟨h', hh'⟩ := ih (W.erase s) (erase_ssubset sm) (free.mono_set (erase_subset _ _))
      ((card_le_card (erase_subset _ _)).trans small)
    refine ⟨fun x => if x = s then (W.erase s).sup h' + 1 else h' x, ?_⟩
    intro x xm w wm arc
    have xs : x ≠ s := by rintro rfl; exact stop w wm arc
    by_cases ws : w = s
    · simp only [xs, ws, ite_true, ite_false]
      have := le_sup (f := h') (mem_erase.mpr ⟨xs, xm⟩)
      omega
    · simp only [xs, ws, ite_false]
      exact hh' x (mem_erase.mpr ⟨xs, xm⟩) w (mem_erase.mpr ⟨ws, wm⟩) arc

/-- **FL_e** with acyclicity from `QFree D V q` and `|L i| ≤ q` for `i < t`. -/
theorem flat_excess_free {D : CH.Digraph} {V : Finset ℕ} {q r t y : ℕ} (L : ℕ → Finset ℕ)
    (e b : ℕ → ℕ) (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (t1 : 1 ≤ t)
    (small : ∀ i, i < t → (L i).card ≤ q)
    (size : ∀ i, i ≤ t → (L i).card = r + e i)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card + b v)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (start : y ∈ L 0) (M : Finset ℕ) (Mt : M ⊆ L t)
    (far : ∀ z ∈ M, ¬ ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m) :
    M.card ≤ (∑ j ∈ range (t+1), e j) + ∑ j ∈ range t, ∑ v ∈ L j, b v := by
  classical
  have ranks : ∀ i, ∃ h : ℕ → ℕ, i < t → ∀ x ∈ L i, ∀ w ∈ L i, D x w = true → h x < h w := by
    intro i
    by_cases hi : i < t
    · obtain ⟨h, hh⟩ := exists_rank (L i) (free.mono_set (sub i)) (small i hi)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hi' => absurd hi' hi⟩
  choose h hh using ranks
  exact flat_excess L h e b t1 size (fun i hi => hh i hi) quota step start M Mt far

/-- **FL** with acyclicity from `QFree D V q` and `r ≤ q`. -/
theorem flat_lemma_free {D : CH.Digraph} {V : Finset ℕ} {q r t y : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (t1 : 1 ≤ t) (hq : r ≤ q)
    (size : ∀ i, i ≤ t → (L i).card = r)
    (quota : ∀ i, i < t → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, i < t → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (start : y ∈ L 0) {z : ℕ} (goal : z ∈ L t) :
    ∃ m, m ≤ max (t+1) r ∧ Walk D V y z m := by
  by_contra no
  have := flat_excess_free L (fun _ => 0) (fun _ => 0) free sub t1
    (fun i hi => by rw [size i (by omega)]; exact hq) (fun i hi => size i hi)
    (fun i hi v vm => by simpa using quota i hi v vm) step start {z}
    (singleton_subset_iff.mpr goal) (fun w wm => by rw [mem_singleton.mp wm]; exact no)
  simp at this

theorem walk_zero {D : CH.Digraph} {V : Finset ℕ} {a b : ℕ} (w : Walk D V a b 0) : a = b := by
  cases w; rfl

/-- FL between flat layers `j < i`, exposing the bound `max (i - j + 1) r`. -/
theorem reach_max {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) {i j : ℕ} (ji : j < i)
    (size : ∀ l, j ≤ l → l ≤ i → (L l).card = r)
    (quota : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, r ≤ (outN D V v).card)
    (keep : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l + 1))
    {y z : ℕ} (hy : y ∈ L j) (hz : z ∈ L i) : ∃ m, m ≤ max (i - j + 1) r ∧ Walk D V y z m := by
  obtain ⟨m, hm, w⟩ := flat_lemma_free (q := q) (r := r) (t := i - j) (y := y)
    (fun l => L (j + l)) free (fun l => sub _) (by omega) rq.le
    (fun l hl => size (j + l) (by omega) (by omega))
    (fun l hl v vm => quota (j + l) (by omega) (by omega) v vm)
    (fun l hl v vm => by
      have := keep (j + l) (by omega) (by omega) v vm
      simpa [Nat.add_assoc] using this)
    (by simpa using hy) (z := z) (by rw [show j + (i - j) = i by omega]; exact hz)
  exact ⟨m, hm, w⟩

/-- `flat_noBack` needing widths `r` only on `L 1 … L (k-1)` (the top layer may be wide). -/
theorem noBack_lt {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r < q) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi ik v vm x xm
    obtain ⟨j, ji, xj⟩ := step i hi ik v vm x xm
    have arc := (mem_outN.mp xm).2
    have xV := sub j xj
    by_cases big : i ≤ j
    · rcases (show j = i ∨ j = i + 1 by omega) with rfl | rfl
      · exact mem_union_left _ xj
      · exact mem_union_right _ xj
    exfalso
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · have := walk_zero (depth 0 (by omega) x xj)
      subst this
      exact free u (i+1) (by omega) (by omega) ((depth i (by omega) v vm).snoc xV arc)
    · obtain ⟨m, hm, w⟩ := reach_max L free sub rq (by omega : j < i)
        (fun l a b => size l (by omega) (by omega)) (fun l a b => quota l (by omega) (by omega))
        (fun l jl li => ih l li (by omega) (by omega)) xj vm
      have : max (i - j + 1) r ≤ q - 1 := max_le (by omega) (by omega)
      exact free x (m+1) (by omega) (by omega) (w.snoc xV arc)

/-- **Back heads of a wide top layer.** Flat `L 1 … L (k-1)`, any width on `L k`, every vertex of
`L k` with an in-neighbour in `L (k-1)`, `r + 2 ≤ q`: an arc from `L k` never lands in
`L 0 ∪ … ∪ L (k-2)`. -/
theorem top_back_low {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (rq : r + 2 ≤ q) (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
    ∀ s ∈ L k, ∀ j, j + 2 ≤ k → ∀ x ∈ L j, ¬ D s x = true := by
  have keep := noBack_lt L free sub (by omega) kq depth size quota step
  intro s sm j jk x xj arc
  have xV := sub j xj
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · have := walk_zero (depth 0 (by omega) x xj)
    subst this
    exact free u (k+1) (by omega) (by omega) ((depth k le_rfl s sm).snoc xV arc)
  · obtain ⟨p, pm, pa⟩ := pred s sm
    obtain ⟨m, hm, w⟩ := reach_max L free sub (by omega) (i := k-1) (j := j) (by omega)
      (fun l a b => size l (by omega) (by omega)) (fun l a b => quota l (by omega) (by omega))
      (fun l a b => keep l (by omega) (by omega)) xj pm
    have : max (k - 1 - j + 1) r ≤ q - 2 := max_le (by omega) (by omega)
    exact free x (m+1+1) (by omega) (by omega) ((w.snoc (sub k sm) pa).snoc xV arc)


/-! ## PayExcess7: the clean-vertex lemma via a shortest cycle -/

section Cycle
variable {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}

/-- Along a periodic arc sequence `F`, a walk of length `d` from `F n` to `F (n + d)`. -/
theorem F_walk (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true) :
    ∀ n d, Walk D W (F n) (F (n + d)) d := by
  intro n d
  induction d with
  | zero => simpa using (Walk.refl (D := D) (W := W) (F n))
  | succ d ih =>
    have := ih.snoc (arcF (n + d)).1 (arcF (n + d)).2
    simpa [Nat.add_assoc] using this

/-- `F` is injective on windows shorter than the minimal closed-walk length `g`. -/
theorem F_inj (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) {x y : ℕ} (xy : x < y) (yx : y < x + g) :
    F x ≠ F y := by
  intro e
  have w := F_walk arcF x (y - x)
  rw [show x + (y - x) = y by omega, ← e] at w
  exact minw _ _ (by omega) (by omega) w

/-- Equal values of `F` at indices `≤ g + 1` differ by `0` or `g`. -/
theorem F_eq (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n) (g2 : 2 ≤ g)
    {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) :
    x = y ∨ x = y + g ∨ y = x + g := by
  have key : ∀ a b, a < b → b ≤ g + 1 → F a = F b → b = a + g := by
    intro a b ab hb hab
    by_cases h : b < a + g
    · exact absurd hab (F_inj arcF minw ab h)
    · have pb : F b = F (b - g) := by
        have := per (b - g); rwa [show b - g + g = b by omega] at this
      rw [pb] at hab
      rcases lt_trichotomy a (b - g) with h1 | h1 | h1
      · exact absurd hab (F_inj arcF minw h1 (by omega))
      · omega
      · exact absurd hab.symm (F_inj arcF minw h1 (by omega))
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inr (Or.inr (key x y h hy e))
  · exact Or.inl h
  · exact Or.inr (Or.inl (key y x h hx e.symm))

/-- **Reach along the cycle.** If `F i` reaches a cycle vertex `w` by a walk of length `ℓ ≥ 1`,
then `w = F (i + d)` for some `1 ≤ d ≤ ℓ`. -/
theorem F_reach (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n)
    {i ℓ w : ℕ} (ig : i < g) (wc : ∃ j, j < g ∧ F j = w) (wk : Walk D W (F i) w ℓ) (l1 : 1 ≤ ℓ) :
    ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ F (i + d) = w := by
  obtain ⟨j, jg, rfl⟩ := wc
  obtain ⟨j', ij', j'i, e⟩ : ∃ j', i < j' ∧ j' ≤ i + g ∧ F j' = F j := by
    by_cases h : i < j
    · exact ⟨j, h, by omega, rfl⟩
    · exact ⟨j + g, by omega, by omega, per j⟩
  have back := F_walk arcF j' (i + g - j')
  rw [show j' + (i + g - j') = i + g by omega, per i, e] at back
  have cl := back.append wk
  refine ⟨j' - i, by omega, ?_, by rw [show i + (j' - i) = j' by omega, e]⟩
  by_contra h
  exact minw _ _ (by omega) (by omega) cl

end Cycle

/-- **Local clean-vertex lemma.** No digraph on `A ∪ B` (disjoint) has: no closed walk of length
`1..q`, `|A| = r`, `3 ≤ r ≤ q`, `|B| ≤ q`, every `a ∈ A` with `≥ r` heads in `A ∪ B`, and every
`b ∈ B` with a head in `A ∪ B`. -/
theorem local_cv {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r3 : 3 ≤ r) (rq : r ≤ q) (hA : A.card = r) (hB : B.card ≤ q)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, (outN D (A ∪ B) b).Nonempty) : False := by
  classical
  have hWc : (A ∪ B).card = r + B.card := by rw [card_union_of_disjoint disj, hA]
  have nosink : ∀ v ∈ A ∪ B, ∃ z ∈ A ∪ B, D v z = true := by
    intro v vm
    rcases mem_union.mp vm with h | h
    · obtain ⟨z, zm⟩ := card_pos.mp (by have := degA v h; omega : 0 < (outN D (A ∪ B) v).card)
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
    · obtain ⟨z, zm⟩ := degB v h
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
  have hne : (A ∪ B).Nonempty := by
    obtain ⟨a, am⟩ := card_pos.mp (by omega : 0 < A.card)
    exact ⟨a, mem_union_left _ am⟩
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g := by
    by_contra hno
    have fr : QFree D (A ∪ B) (A ∪ B).card := fun a ℓ h1 _ w => hno ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hne le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D (A ∪ B) c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) wc
  have g2 : 2 ≤ g := by omega
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  set F : ℕ → ℕ := fun n => f (n % g) with hFdef
  have per : ∀ n, F (n + g) = F n := by intro n; simp [hFdef, Nat.add_mod_right]
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true := by
    intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [hFdef, e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [hFdef, e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  have memF : ∀ n, F n ∈ A ∪ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per g2 e hx hy
  -- the cycle `C`
  set C := (range g).image F with hC
  have Csub : C ⊆ A ∪ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have memC : ∀ w, w ∈ C ↔ ∃ j, j < g ∧ F j = w := by
    intro w; simp [hC, mem_image, mem_range]
  have Ccard : C.card = g := by
    rw [hC, card_image_of_injOn, card_range]
    intro x hx y hy e
    have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
    rcases Feq e (by omega) (by omega) with h | h | h <;> omega
  set O := (A ∪ B) \ C with hO
  have Ocard : O.card + g = r + B.card := by
    rw [hO, card_sdiff_of_subset Csub, Ccard]; have := card_le_card Csub; omega
  -- the cycle meets `A`
  have meetA : ∃ a ∈ A, a ∈ C := by
    by_contra h
    push Not at h
    have : C ⊆ B := by
      intro w wm
      rcases mem_union.mp (Csub wm) with h1 | h1
      · exact absurd wm (h w h1)
      · exact h1
    have := card_le_card this
    omega
  -- each vertex of `A` on the cycle has all of `O` among its heads, and `|O| = r - 1`
  have Oin : ∀ a ∈ A, a ∈ C → O ⊆ outN D (A ∪ B) a ∧ O.card + 1 = r := by
    intro a am ac
    obtain ⟨i, ig, rfl⟩ := (memC _).mp ac
    have one : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ((memC w).mp wC)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have c1 := (card_le_card one).trans (card_singleton _).le
    have split := card_inter_add_card_sdiff (outN D (A ∪ B) (F i)) C
    have sd : outN D (A ∪ B) (F i) \ C ⊆ O := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
      exact mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩
    have dA := degA _ am
    have hOle : O.card ≤ r - 1 := by omega
    have eqO : outN D (A ∪ B) (F i) \ C = O :=
      eq_of_subset_of_card_le sd (by omega)
    refine ⟨fun w wm => (mem_sdiff.mp (eqO ▸ wm : w ∈ outN D (A ∪ B) (F i) \ C)).1, ?_⟩
    have := card_le_card sd
    omega
  obtain ⟨a0, a0A, a0C⟩ := meetA
  have Ocr : O.card + 1 = r := (Oin a0 a0A a0C).2
  -- a sink `o` of `G[O]`
  have Osub : O ⊆ A ∪ B := sdiff_subset
  obtain ⟨o, om, ostop⟩ := exists_sink (free.mono_set Osub)
    (card_pos.mp (by omega)) (by omega)
  have oW := Osub om
  -- two-step law: a head `w ∈ C` of a vertex `x ∈ O` lies one or two steps after every
  -- vertex of `A` on the cycle
  have two : ∀ i, i < g → F i ∈ A → ∀ x ∈ O, ∀ w ∈ outN D (A ∪ B) x, w ∈ C →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig iA x xm w wo wC
    have ax : D (F i) x = true :=
      (mem_outN.mp ((Oin _ iA ((memC _).mpr ⟨i, ig, rfl⟩)).1 xm)).2
    exact F_reach arcF minw per ig ((memC w).mp wC)
      (.step (Osub xm) ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))) (by omega)
  have oC : ∀ w ∈ outN D (A ∪ B) o, w ∈ C := by
    intro w wo
    by_contra wC
    exact ostop w (mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩) (mem_outN.mp wo).2
  have AC := card_inter_add_card_sdiff A C
  have AsubO : A \ C ⊆ O := by
    intro x xm
    obtain ⟨xA, xC⟩ := mem_sdiff.mp xm
    exact mem_sdiff.mpr ⟨mem_union_left _ xA, xC⟩
  obtain ⟨i0, i0g, hi0⟩ := (memC _).mp a0C
  by_cases hp1 : (A \ C).card = r - 1
  · -- `O ⊆ A`, so the sink `o` has `≥ r ≥ 3` heads, all one or two steps after `a0`
    have eqO : A \ C = O := eq_of_subset_of_card_le AsubO (by omega)
    have oA : o ∈ A := (mem_sdiff.mp (eqO ▸ om : o ∈ A \ C)).1
    have sub2 : outN D (A ∪ B) o ⊆ {F (i0 + 1), F (i0 + 2)} := by
      intro w wo
      obtain ⟨d, d1, d2, e⟩ := two i0 i0g (hi0 ▸ a0A) o om w wo (oC w wo)
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · rw [← e]; exact mem_insert_self _ _
      · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
    have := (card_le_card sub2).trans card_le_two
    have := degA o oA
    omega
  · have p2 : 1 < (A ∩ C).card := by have := card_le_card AsubO; omega
    obtain ⟨a1, a1m, a2, a2m, a12⟩ := one_lt_card.mp p2
    obtain ⟨i1, i1g, h1⟩ := (memC _).mp (mem_inter.mp a1m).2
    obtain ⟨i2, i2g, h2⟩ := (memC _).mp (mem_inter.mp a2m).2
    have i12 : i1 ≠ i2 := by rintro rfl; exact a12 (h1 ▸ h2)
    have A1 : F i1 ∈ A := h1 ▸ (mem_inter.mp a1m).1
    have A2 : F i2 ∈ A := h2 ▸ (mem_inter.mp a2m).1
    by_cases hx : (A \ C).Nonempty
    · -- a vertex `x ∈ A` off the cycle has two heads on the cycle, each one or two steps after
      -- both `a1` and `a2`: impossible
      obtain ⟨x, xm⟩ := hx
      have xO := AsubO xm
      have xA := (mem_sdiff.mp xm).1
      have noloop : ¬ D x x = true := fun h =>
        free x 1 le_rfl (by omega) (.step (Osub xO) h (.refl x))
      have inO : outN D (A ∪ B) x \ C ⊆ O.erase x := by
        intro w wm
        obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
        refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩⟩
        rintro rfl; exact noloop (mem_outN.mp wo).2
      have c2 := card_le_card inO
      rw [card_erase_of_mem xO] at c2
      have sp := card_inter_add_card_sdiff (outN D (A ∪ B) x) C
      have dx := degA x xA
      obtain ⟨w1, w1m, w2, w2m, w12⟩ := one_lt_card.mp (show 1 < (outN D (A ∪ B) x ∩ C).card by
        omega)
      obtain ⟨w1o, w1C⟩ := mem_inter.mp w1m
      obtain ⟨w2o, w2C⟩ := mem_inter.mp w2m
      obtain ⟨d11, a11, b11, e11⟩ := two i1 i1g A1 x xO w1 w1o w1C
      obtain ⟨d21, a21, b21, e21⟩ := two i2 i2g A2 x xO w1 w1o w1C
      obtain ⟨d12, a12', b12, e12⟩ := two i1 i1g A1 x xO w2 w2o w2C
      obtain ⟨d22, a22, b22, e22⟩ := two i2 i2g A2 x xO w2 w2o w2C
      have r1 := Feq (e11.trans e21.symm) (by omega) (by omega)
      have r2 := Feq (e12.trans e22.symm) (by omega) (by omega)
      have dne : d11 ≠ d12 := by
        rintro rfl; exact w12 (e11.symm.trans e12)
      omega
    · -- `A ⊆ C`: three vertices of `A` on the cycle all lie one or two steps before a head of `o`
      have AC' : A ⊆ C := by
        intro a am
        by_contra h
        exact hx ⟨a, mem_sdiff.mpr ⟨am, h⟩⟩
      have p3 : 2 < (A ∩ C).card := by
        rw [inter_eq_left.mpr AC']; omega
      obtain ⟨b1, b1m, b2, b2m, b3, b3m, b12, b13, b23⟩ := two_lt_card.mp p3
      obtain ⟨j1, j1g, k1⟩ := (memC _).mp (mem_inter.mp b1m).2
      obtain ⟨j2, j2g, k2⟩ := (memC _).mp (mem_inter.mp b2m).2
      obtain ⟨j3, j3g, k3⟩ := (memC _).mp (mem_inter.mp b3m).2
      have j12 : j1 ≠ j2 := by rintro rfl; exact b12 (k1 ▸ k2)
      have j13 : j1 ≠ j3 := by rintro rfl; exact b13 (k1 ▸ k3)
      have j23 : j2 ≠ j3 := by rintro rfl; exact b23 (k2 ▸ k3)
      obtain ⟨w, wW, ow⟩ := nosink o oW
      have wo : w ∈ outN D (A ∪ B) o := mem_outN.mpr ⟨wW, ow⟩
      obtain ⟨d1, x1, y1, e1⟩ := two j1 j1g (k1 ▸ (mem_inter.mp b1m).1) o om w wo (oC w wo)
      obtain ⟨d2, x2, y2, e2⟩ := two j2 j2g (k2 ▸ (mem_inter.mp b2m).1) o om w wo (oC w wo)
      obtain ⟨d3, x3, y3, e3⟩ := two j3 j3g (k3 ▸ (mem_inter.mp b3m).1) o om w wo (oC w wo)
      have r12 := Feq (e1.trans e2.symm) (by omega) (by omega)
      have r13 := Feq (e1.trans e3.symm) (by omega) (by omega)
      have r23 := Feq (e2.trans e3.symm) (by omega) (by omega)
      omega



/-- **LCV(a).** `A ∪ B` (disjoint) with no closed walk of length `1..q`, `|A| = r + a ≤ q`,
`3 ≤ r`, `|B| ≤ q`, every vertex of `A` with `≥ r` heads in `A ∪ B`, every vertex of `B` with
`≥ a + 1` heads in `A ∪ B`: impossible. -/
theorem local_lcv {D : CH.Digraph} {q r : ℕ} {B : Finset ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (hB : B.card ≤ q) :
    ∀ a (A : Finset ℕ), Disjoint A B → QFree D (A ∪ B) q → A.card = r + a → A.card ≤ q →
      (∀ x ∈ A, r ≤ (outN D (A ∪ B) x).card) →
      (∀ b ∈ B, a + 1 ≤ (outN D (A ∪ B) b).card) → False := by
  classical
  intro a
  induction a with
  | zero =>
    intro A disj free hA _ degA degB
    exact local_cv disj free r3 rq (by simpa using hA) hB degA
      (fun b bm => card_pos.mp (by have := degB b bm; omega))
  | succ a ih =>
    intro A disj free hA hAq degA degB
    -- a source `z` of `G[A]`: no arc from `A` into `z`
    obtain ⟨h, hh⟩ := exists_rank A (free.mono_set subset_union_left) hAq
    obtain ⟨z, zm, zmin⟩ := exists_min_image A h (card_pos.mp (by omega))
    have noin : ∀ x ∈ A, ¬ D x z = true := by
      intro x xm arc
      have := hh x xm z zm arc
      have := zmin x xm
      omega
    have sub' : A.erase z ∪ B ⊆ A ∪ B := union_subset_union (erase_subset _ _) subset_rfl
    refine ih (A.erase z) (disjoint_of_subset_left (erase_subset _ _) disj)
      (free.mono_set sub') (by rw [card_erase_of_mem zm]; omega)
      ((card_le_card (erase_subset _ _)).trans hAq) ?_ ?_
    · intro x xm
      have xA := mem_of_mem_erase xm
      refine (degA x xA).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      refine mem_outN.mpr ⟨?_, arc⟩
      rcases mem_union.mp yW with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noin x xA arc
      · exact mem_union_right _ h1
    · intro b bm
      have := degB b bm
      have sub2 : (outN D (A ∪ B) b).erase z ⊆ outN D (A.erase z ∪ B) b := by
        intro y ym
        obtain ⟨yz, yo⟩ := mem_erase.mp ym
        obtain ⟨yW, arc⟩ := mem_outN.mp yo
        refine mem_outN.mpr ⟨?_, arc⟩
        rcases mem_union.mp yW with h1 | h1
        · exact mem_union_left _ (mem_erase.mpr ⟨yz, h1⟩)
        · exact mem_union_right _ h1
      have := card_le_card sub2
      have := pred_card_le_card_erase (s := outN D (A ∪ B) b) (a := z)
      omega


/-- **Rigid reach.** Flat forward-closed block `L j … L (k-1)` (width `r`, out-degree `≥ r`),
`1 ≤ r ≤ q`, `j + 2 ≤ k`, `k - j + 1 ≤ r`. If `x ∈ L j` reaches `p ∈ L (k-1)` by no walk of length
`≤ r - 1`, then `x` reaches every other vertex of `L (k-1)` within `k - 1 - j` steps. -/
theorem rigid_reach {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (kj : k - j + 1 ≤ r)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k - 1))
    (far : ¬ ∃ n, n ≤ r - 1 ∧ Walk D V x p n) :
    ∀ a ∈ L (k-1), a ≠ p → ∃ n, n ≤ k - 1 - j ∧ Walk D V x a n := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        (by rw [size (j+l) (by omega) (by omega)]; exact rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h hh using ranks
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      rw [size (j+i) (by omega) (by omega)]; omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      rw [size (j+0) (by omega) (by omega)] at this
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  set i0 := t - 1 with hi0
  have i0t : i0 < t := by omega
  have Lk1 : j + (i0 + 1) = k - 1 := by omega
  have hA : (L (k-1)).card = r := size (k-1) (by omega) le_rfl
  -- heads of a vertex of `L (j + i0)`: in its layer or in `L (k-1)`
  have nxt : ∀ w ∈ L (j + i0),
      r ≤ (outN D V w ∩ L (j + i0)).card + (outN D V w ∩ L (k-1)).card := by
    intro w wm
    have sp := F.split i0t wm
    rw [Lk1] at sp
    omega
  -- a vertex reached early never points to `p`
  have nop : ∀ w n, Near D V x n w → n + 1 ≤ r - 1 → p ∉ outN D V w := by
    intro w n nw hn pw
    obtain ⟨m, hm, wk⟩ := nw.next pw
    exact far ⟨m, by omega, wk⟩
  have miss : ∀ w n, Near D V x n w → n + 1 ≤ r - 1 →
      outN D V w ∩ L (k-1) ⊆ (L (k-1)).erase p := by
    intro w n nw hn z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl
    exact nop w n nw hn (mem_inter.mp zm).1
  -- hence it has an in-layer head
  have hin1 : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 1 →
      1 ≤ (outN D V w ∩ L (j + i0)).card := by
    intro w wm n nw hn
    have c := nxt w wm
    have := card_le_card (miss w n nw hn)
    rw [card_erase_of_mem pm, hA] at this
    omega
  -- the chain law: budget left forces rank height
  have chain : ∀ c, ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + c + 2 = r →
      (outN D V w ∩ L (j + i0)).card + c ≤ (above (h i0) (L (j + i0)) w).card := by
    intro c
    induction c with
    | zero =>
      intro w wm n nw hn
      have := F.in_le i0t wm
      omega
    | succ c ih =>
      intro w wm n nw hn
      have h1 := hin1 w wm n nw (by omega)
      obtain ⟨w', wm', nw', le⟩ := F.descend i0t wm nw (card_pos.mp (by omega))
      have h2 := hin1 w' wm' (n+1) nw' (by omega)
      have := ih w' wm' (n+1) nw' (by omega)
      omega
  intro a am ap
  rcases inv i0 i0t with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · dsimp only at vm cv
    have c1 := chain (r - 2 - i0) v vm i0 nv (by omega)
    have h1 := hin1 v vm i0 nv (by omega)
    have c2 := nxt v vm
    have eq : outN D V v ∩ L (k-1) = (L (k-1)).erase p := by
      refine eq_of_subset_of_card_le (miss v i0 nv (by omega)) ?_
      rw [card_erase_of_mem pm, hA]
      omega
    have ao : a ∈ outN D V v := by
      have : a ∈ (L (k-1)).erase p := mem_erase.mpr ⟨ap, am⟩
      rw [← eq] at this
      exact (mem_inter.mp this).1
    obtain ⟨m, hm, wk⟩ := nv.next ao
    exact ⟨m, by omega, wk⟩
  · dsimp only at vm cv
    have := F.in_le i0t vm
    have h1 := hin1 v vm (i0+1) nv (by omega)
    omega


theorem outN_erase {D : CH.Digraph} {W : Finset ℕ} {x z : ℕ} :
    outN D (W.erase z) x = (outN D W x).erase z := by
  ext y; simp only [mem_outN, mem_erase]; tauto

/-- A closed walk of length `g ≥ 2` as a `g`-periodic arc sequence. -/
theorem periodic_of_closed {D : CH.Digraph} {X : Finset ℕ} {c g : ℕ} (g2 : 2 ≤ g)
    (wc : Walk D X c c g) :
    ∃ F : ℕ → ℕ, F 0 = c ∧ (∀ n, F (n + g) = F n) ∧
      ∀ n, F (n+1) ∈ X ∧ D (F n) (F (n+1)) = true := by
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  refine ⟨fun n => f (n % g), by simp [f0], ?_, ?_⟩
  · intro n; simp [Nat.add_mod_right]
  · intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this

/-- A periodic arc sequence with no shorter closed walk: its first `g` values are distinct. -/
theorem cycle_card {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}
    (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n)
    (g2 : 2 ≤ g) : ((range g).image F).card = g := by
  rw [card_image_of_injOn, card_range]
  intro x hx y hy e
  have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
  rcases F_eq arcF minw per g2 e (by omega) (by omega) with h | h | h <;> omega

/-- **LCV2 (degree form).** No digraph on `A ∪ B` (disjoint) has: no closed walk of length
`1..q`, `|A| = r`, `3 ≤ r ≤ q`, `|B| ≤ q + 1`, every `a ∈ A` with `≥ d` heads in `A ∪ B` where
`r ≤ d` and (`4 ≤ r` or `r + 1 ≤ d`), and every `b ∈ B` with `≥ 2` heads in `A ∪ B`.
Proof: if `G[B]` has a source `b0`, delete it and apply `local_lcv` (at `r - 1`, excess `1`, or
at `r`, excess `0`). Otherwise `G[B]` is a Hamiltonian `(q+1)`-cycle; every `b ∈ B` has a head
in `A`; a vertex of `A` entered from the cycle has at most two heads on it (two-step law) and
receives at most two arcs from it; at most `r + 2 - d` such vertices exist (acyclic `G[A]`); so
`q + 1 ≤ 2 (r + 2 - d) ≤ 4`. -/
theorem lcv2g {D : CH.Digraph} {q r d : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r3 : 3 ≤ r) (rq : r ≤ q) (rd : r ≤ d) (hr : 4 ≤ r ∨ r + 1 ≤ d)
    (hA : A.card = r) (hB : B.card ≤ q + 1)
    (degA : ∀ a ∈ A, d ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 2 ≤ (outN D (A ∪ B) b).card) : False := by
  classical
  by_cases src : ∃ b0 ∈ B, ∀ b ∈ B, ¬ D b b0 = true
  · obtain ⟨b0, b0B, hb0⟩ := src
    have b0A : b0 ∉ A := disjoint_right.mp disj b0B
    have eW : A ∪ B.erase b0 = (A ∪ B).erase b0 := by
      ext y; simp only [mem_union, mem_erase]; constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨fun e => b0A (e ▸ h), Or.inl h⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h⟩
    have degA' : ∀ x ∈ A, d - 1 ≤ (outN D (A ∪ B.erase b0) x).card := by
      intro x xA
      rw [eW, outN_erase]
      have := degA x xA
      have := pred_card_le_card_erase (s := outN D (A ∪ B) x) (a := b0)
      omega
    have degB' : ∀ b ∈ B.erase b0, 2 ≤ (outN D (A ∪ B.erase b0) b).card := by
      intro b bm
      obtain ⟨-, bB⟩ := mem_erase.mp bm
      rw [eW, outN_erase, erase_eq_of_notMem]
      · exact degB b bB
      · intro h; exact hb0 b bB (mem_outN.mp h).2
    have disj' : Disjoint A (B.erase b0) := disjoint_of_subset_right (erase_subset _ _) disj
    have free' := free.mono_set (union_subset_union subset_rfl (erase_subset b0 B))
    have hB' : (B.erase b0).card ≤ q := by rw [card_erase_of_mem b0B]; omega
    by_cases hd : r + 1 ≤ d
    · exact local_lcv (r := r) (q := q) (B := B.erase b0) r3 rq hB' 0 A disj' free'
        (by omega) (by omega) (fun x xA => by have := degA' x xA; omega)
        (fun b bm => by have := degB' b bm; omega)
    · exact local_lcv (r := r - 1) (q := q) (B := B.erase b0) (by omega) (by omega) hB' 1 A
        disj' free' (by omega) (by omega) (fun x xA => by have := degA' x xA; omega) degB'
  push Not at src
  -- `|B| ≥ r`: a sink of `G[A]` has all its heads in `B`
  have Bbig : r ≤ B.card := by
    obtain ⟨t, tA, ht⟩ := exists_sink (free.mono_set subset_union_left)
      (card_pos.mp (by omega)) (by omega : A.card ≤ q)
    have s : outN D (A ∪ B) t ⊆ B := by
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      rcases mem_union.mp yW with h | h
      · exact absurd arc (ht y h)
      · exact h
    have := card_le_card s; have := degA t tA; omega
  -- `G[B]` has a closed walk
  have notfree : ¬ QFree D B B.card := by
    intro fB
    obtain ⟨h, hh⟩ := exists_rank B fB le_rfl
    obtain ⟨z, zm, zmin⟩ := exists_min_image B h (card_pos.mp (by omega))
    obtain ⟨b, bB, arc⟩ := src z zm
    have := hh b bB z zm arc; have := zmin b bB; omega
  obtain ⟨c, g, g1, gB, wc⟩ : ∃ c g, 1 ≤ g ∧ g ≤ B.card ∧ Walk D B c c g := by
    by_contra h; push Not at h
    exact notfree (fun a ℓ h1 h2 w => h a ℓ h1 h2 w)
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono subset_union_right)
  have Bc : B.card = g := by omega
  obtain ⟨F, -, per, arcB⟩ := periodic_of_closed (by omega) wc
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true :=
    fun n => ⟨mem_union_right _ (arcB n).1, (arcB n).2⟩
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 h2 w => free c ℓ h1 (by omega) w
  have memFB : ∀ n, F n ∈ B := by
    intro n
    have := (arcB (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per (by omega) e hx hy
  have CB : (range g).image F = B := by
    refine eq_of_subset_of_card_le ?_ (by rw [cycle_card arcF minw per (by omega)]; omega)
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memFB n
  have memB : ∀ w, w ∈ B → ∃ j, j < g ∧ F j = w := by
    intro w wm
    rw [← CB] at wm
    obtain ⟨n, nm, e⟩ := mem_image.mp wm
    exact ⟨n, mem_range.mp nm, e⟩
  -- (i) a cycle vertex has one head on the cycle, so a head in `A`
  have hdA : ∀ b ∈ B, ∃ x ∈ A, D b x = true := by
    intro b bB
    obtain ⟨i, ig, rfl⟩ := memB b bB
    have one : outN D (A ∪ B) (F i) ∩ B ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig (memB w wB)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    by_contra h
    push Not at h
    have sub : outN D (A ∪ B) (F i) ⊆ outN D (A ∪ B) (F i) ∩ B := by
      intro w wm
      refine mem_inter.mpr ⟨wm, ?_⟩
      rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
      · exact absurd (mem_outN.mp wm).2 (h w h1)
      · exact h1
    have := (card_le_card (sub.trans one)).trans (card_singleton _).le
    have := degB (F i) bB
    omega
  -- (ii) two-step law
  have two : ∀ i, i < g → ∀ x ∈ A, D (F i) x = true → ∀ w ∈ outN D (A ∪ B) x, w ∈ B →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig x xA ax w wo wB
    exact F_reach arcF minw per ig (memB w wB)
      (.step (mem_union_left _ xA) ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)))
      (by omega)
  -- (iii) every `x ∈ A` has a head on the cycle, hence at most two in-neighbours on it
  have noloop : ∀ x ∈ A ∪ B, ¬ D x x = true := fun x xm h =>
    free x 1 le_rfl (by omega) (.step xm h (.refl x))
  have hdB : ∀ x ∈ A, ∃ w ∈ outN D (A ∪ B) x, w ∈ B := by
    intro x xA
    by_contra h
    push Not at h
    have sub : outN D (A ∪ B) x ⊆ A.erase x := by
      intro w wm
      refine mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact noloop w (mem_union_left _ xA) (mem_outN.mp wm).2
      · rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
        · exact h1
        · exact absurd h1 (h w wm)
    have := card_le_card sub
    rw [card_erase_of_mem xA] at this
    have := degA x xA
    omega
  have inle : ∀ x ∈ A, (B.filter (fun b => D b x = true)).card ≤ 2 := by
    intro x xA
    obtain ⟨w, wo, wB⟩ := hdB x xA
    by_contra hc
    push Not at hc
    obtain ⟨b1, b1m, b2, b2m, b3, b3m, b12, b13, b23⟩ := two_lt_card.mp hc
    obtain ⟨b1B, a1⟩ := mem_filter.mp b1m
    obtain ⟨b2B, a2⟩ := mem_filter.mp b2m
    obtain ⟨b3B, a3⟩ := mem_filter.mp b3m
    obtain ⟨j1, j1g, rfl⟩ := memB b1 b1B
    obtain ⟨j2, j2g, rfl⟩ := memB b2 b2B
    obtain ⟨j3, j3g, rfl⟩ := memB b3 b3B
    have j12 : j1 ≠ j2 := by rintro rfl; exact b12 rfl
    have j13 : j1 ≠ j3 := by rintro rfl; exact b13 rfl
    have j23 : j2 ≠ j3 := by rintro rfl; exact b23 rfl
    obtain ⟨d1, x1, y1, e1⟩ := two j1 j1g x xA a1 w wo wB
    obtain ⟨d2, x2, y2, e2⟩ := two j2 j2g x xA a2 w wo wB
    obtain ⟨d3, x3, y3, e3⟩ := two j3 j3g x xA a3 w wo wB
    have r12 := Feq (e1.trans e2.symm) (by omega) (by omega)
    have r13 := Feq (e1.trans e3.symm) (by omega) (by omega)
    have r23 := Feq (e2.trans e3.symm) (by omega) (by omega)
    omega
  -- (iv) the vertices of `A` with at most two cycle heads: at most two of them
  set X2 := A.filter (fun x => (outN D (A ∪ B) x ∩ B).card ≤ 2) with hX2
  have X2sub : X2 ⊆ A := filter_subset _ _
  have X2c : X2.Nonempty → X2.card + d ≤ r + 2 := by
    intro hne
    obtain ⟨t, tm, ht⟩ := exists_sink (free.mono_set (X2sub.trans subset_union_left))
      hne ((card_le_card X2sub).trans (by omega))
    have tA := X2sub tm
    have sA : outN D (A ∪ B) t ∩ A ⊆ A \ X2 := by
      intro w wm
      obtain ⟨wo, wA⟩ := mem_inter.mp wm
      exact mem_sdiff.mpr ⟨wA, fun wX => ht w wX (mem_outN.mp wo).2⟩
    have sp : outN D (A ∪ B) t ⊆ (outN D (A ∪ B) t ∩ A) ∪ (outN D (A ∪ B) t ∩ B) := by
      intro w wm
      rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨wm, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨wm, h1⟩)
    have c1 := (card_le_card sp).trans (card_union_le _ _)
    have c2 := card_le_card sA
    rw [card_sdiff_of_subset X2sub] at c2
    have c3 := (mem_filter.mp tm).2
    have := degA t tA
    have := card_le_card X2sub
    omega
  -- (v) pigeonhole
  choose! fA hfA1 hfA2 using hdA
  have img : B.image fA ⊆ X2 := by
    intro x xm
    obtain ⟨b, bB, rfl⟩ := mem_image.mp xm
    obtain ⟨i, ig, rfl⟩ := memB b bB
    refine mem_filter.mpr ⟨hfA1 _ bB, ?_⟩
    have sub : outN D (A ∪ B) (fA (F i)) ∩ B ⊆ {F (i + 1), F (i + 2)} := by
      intro w wm
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := two i ig _ (hfA1 _ bB) (hfA2 _ bB) w wo wB
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · rw [← e]; exact mem_insert_self _ _
      · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card sub).trans card_le_two
  have fib : ∀ x ∈ B.image fA, (B.filter (fun b => fA b = x)).card ≤ 2 := by
    intro x xm
    have xA := X2sub (img xm)
    refine (card_le_card ?_).trans (inle x xA)
    intro b bm
    obtain ⟨bB, e⟩ := mem_filter.mp bm
    exact mem_filter.mpr ⟨bB, e ▸ hfA2 b bB⟩
  have h1 := card_le_mul_card_image B 2 fib
  have h2 := card_le_card img
  rcases X2.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty] at h2; omega
  · have := X2c hne; omega

/-- **LCV2.** `lcv2g` at `d = r`, `4 ≤ r`. -/
theorem lcv2 {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r4 : 4 ≤ r) (rq : r ≤ q) (hA : A.card = r)
    (hB : B.card ≤ q + 1)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 2 ≤ (outN D (A ∪ B) b).card) : False :=
  lcv2g disj free (by omega) rq le_rfl (Or.inl r4) hA hB degA degB



/-- **Short local lemma.** `A ∪ B` (disjoint, nonempty) q-free, every `a ∈ A` with `≥ r` heads
and every `b ∈ B` with a head in `A ∪ B`, `|B| ≤ q`, `|A| + |B| + 1 ≤ q + r`: impossible.
Proof: a shortest cycle has length `g ≥ q + 1 > |B|`, so it meets `A`; that vertex has one head on
the cycle and `≥ r - 1` off it, so `|A ∪ B| ≥ g + r - 1 ≥ q + r`. -/
theorem lc_short {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (q1 : 1 ≤ q) (r1 : 1 ≤ r) (hB : B.card ≤ q)
    (hW : A.card + B.card + 1 ≤ q + r) (hne : (A ∪ B).Nonempty)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, (outN D (A ∪ B) b).Nonempty) : False := by
  classical
  have hWc : (A ∪ B).card = A.card + B.card := card_union_of_disjoint disj
  have nosink : ∀ v ∈ A ∪ B, ∃ z ∈ A ∪ B, D v z = true := by
    intro v vm
    rcases mem_union.mp vm with h | h
    · obtain ⟨z, zm⟩ := card_pos.mp (by have := degA v h; omega : 0 < (outN D (A ∪ B) v).card)
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
    · obtain ⟨z, zm⟩ := degB v h
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g := by
    by_contra hno
    have fr : QFree D (A ∪ B) (A ∪ B).card := fun a ℓ h1 _ w => hno ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hne le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D (A ∪ B) c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) wc
  obtain ⟨F, -, per, arcF⟩ := periodic_of_closed (by omega) wc
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  set C := (range g).image F with hC
  have Ccard : C.card = g := cycle_card arcF minw per (by omega)
  have memF : ∀ n, F n ∈ A ∪ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have CW : C ⊆ A ∪ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  obtain ⟨i, ig, iA⟩ : ∃ i, i < g ∧ F i ∈ A := by
    by_contra h
    push Not at h
    have : C ⊆ B := by
      intro w wm
      obtain ⟨n, nm, rfl⟩ := mem_image.mp wm
      rcases mem_union.mp (memF n) with h1 | h1
      · exact absurd h1 (h n (mem_range.mp nm))
      · exact h1
    have := card_le_card this
    omega
  have one : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
    intro w wm
    obtain ⟨wo, wC⟩ := mem_inter.mp wm
    obtain ⟨j, jm, rfl⟩ := mem_image.mp wC
    obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ⟨j, mem_range.mp jm, rfl⟩
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl _)) le_rfl
    obtain rfl : d = 1 := by omega
    exact mem_singleton.mpr e.symm
  have c1 := (card_le_card one).trans (card_singleton _).le
  have off : outN D (A ∪ B) (F i) \ C ⊆ (A ∪ B) \ C := by
    intro w wm
    obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
    exact mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩
  have c2 := card_le_card off
  rw [card_sdiff_of_subset CW, Ccard, hWc] at c2
  have sp := card_inter_add_card_sdiff (outN D (A ∪ B) (F i)) C
  have := degA _ iA
  have := card_le_card CW
  rw [Ccard] at this
  omega



/-! ## Deliverable A1: Wide top of width `≤ q + 1` at `q ≥ r + 1` (no `keep`, no `nodeep`) -/

/-- **Law S at a wide top of width `≤ q + 1`, slack `≥ 1` (Deliverable A1).**
Flat prefix `L 1 … L (k-1)` of width `r`, wide top `|L k| ≤ q + 1`, `4 ≤ r`, `r + 1 ≤ q`,
`2 ≤ k`, `k ≤ r`, `k + 2 ≤ q`, BFS hypotheses (`depth`, `quota`, `step`, `pred`, `disj`):
some `z ∈ L k` has at most one head outside `L (k+1)`. -/
theorem lawS_wide_top_q1 {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r + 1 ≤ q) (k2 : 2 ≤ k)
    (kq : k + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
    ∃ z ∈ L k, (outN D V z \ L (k+1)).card ≤ 1 := by
  classical
  have step' : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j :=
    fun i a b => step i a b.le
  have keep := noBack_lt L free sub (by omega) (by omega) depth size quota step'
  have keepTop : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
    intro a am
    have := keep (k-1) (by omega) (by omega) a am
    rwa [show k - 1 + 1 = k by omega] at this
  by_contra hno
  push Not at hno
  set Z := (L k).filter (fun z => ∃ y ∈ outN D V z, ∃ j, j + 2 ≤ k ∧ y ∈ L j) with hZdef
  have Zsub : Z ⊆ L k := filter_subset _ _
  have nf_nonZ : ∀ z ∈ L k, z ∉ Z → ∀ y ∈ outN D V z, y ∉ L (k+1) → y ∈ L (k-1) ∪ L k := by
    intro z zm zZ y ym yn
    obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
    rcases (show j + 2 ≤ k ∨ j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h | h | h | h
    · exact absurd (mem_filter.mpr ⟨zm, y, ym, j, h, yj⟩) zZ
    · exact mem_union_left _ (h ▸ yj)
    · exact mem_union_right _ (h ▸ yj)
    · exact absurd (h ▸ yj) yn
  -- Helper: if `Z = ∅`, `lcv2` on `(L (k-1), L k)` finishes immediately
  have finish_empty : Z = ∅ → False := by
    intro hZe
    refine lcv2 disj (free.mono_set (union_subset (sub _) (sub k))) r4 (by omega)
      (size (k-1) (by omega) (by omega)) wide ?_ ?_
    · intro a am
      refine (quota (k-1) (by omega) (by omega) a am).trans (card_le_card ?_)
      intro y ym
      exact mem_outN.mpr ⟨keepTop a am ym, (mem_outN.mp ym).2⟩
    · intro z zm
      have zZ : z ∉ Z := by rw [hZe]; simp
      refine (show 2 ≤ (outN D V z \ L (k+1)).card from hno z zm).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
      exact mem_outN.mpr ⟨nf_nonZ z zm zZ y yo yn, (mem_outN.mp yo).2⟩
  -- Case 1: `r + 2 ≤ q` -> `top_back_low` gives `Z = ∅`
  by_cases q2 : r + 2 ≤ q
  · apply finish_empty
    rw [eq_empty_iff_forall_notMem]
    intro z zm
    obtain ⟨zk, y, yo, j, jk, yj⟩ := mem_filter.mp zm
    exact top_back_low L free sub q2 (by omega) depth size quota step' pred z zk j jk y yj
      (mem_outN.mp yo).2
  -- Case 2: `q = r + 1` (so `(L k).card ≤ r + 2`)
  have hq : q = r + 1 := by omega
  by_cases hZe : Z = ∅
  · exact finish_empty hZe
  have Zne : Z.Nonempty := nonempty_iff_ne_empty.mpr hZe
  -- For each `z ∈ Z`, extract predecessor `pf z ∈ L (k-1)`, deep head `yf z ∈ L (jf z)` (`1 ≤ jf z`),
  -- and `rigid_reach` from `yf z` to `L (k-1) \ {pf z}`
  have zinfo : ∀ z, ∃ d : ℕ × ℕ × ℕ, z ∈ Z →
      d.1 ∈ L (k-1) ∧ D d.1 z = true ∧
      d.2.1 ∈ outN D V z ∧ 1 ≤ d.2.2 ∧ d.2.2 + 2 ≤ k ∧ d.2.1 ∈ L d.2.2 ∧
      (∀ a ∈ L (k-1), a ≠ d.1 → ∃ n, n ≤ k - 1 - d.2.2 ∧ Walk D V d.2.1 a n) ∧
      (∀ a ∈ L (k-1), a ≠ d.1 → ¬ D a d.1 = true) ∧
      (∀ a ∈ L (k-1), a ≠ d.1 → ¬ D a z = true) ∧
      (∀ a ∈ L (k-1), a ≠ d.1 → ∀ t ∈ L k, D t z = true → ¬ D a t = true) := by
    intro z
    by_cases zm : z ∈ Z
    swap
    · exact ⟨(0, 0, 0), fun h => absurd h zm⟩
    obtain ⟨zk, y, yo, j, jk, yj⟩ := mem_filter.mp zm
    have jpos : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | jp
      · exfalso
        have e := walk_zero (depth 0 (by omega) y yj)
        have wk := depth k le_rfl z zk
        rw [e] at wk
        exact free y (k + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)
      · exact jp
    obtain ⟨p, pm, pz⟩ := pred z zk
    have farp : ¬ ∃ n, n ≤ r - 1 ∧ Walk D V y p n := by
      rintro ⟨n, hn, wk⟩
      exact free z (n + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (wk.snoc (sub k zk) pz))
    have rr := rigid_reach L free sub (by omega) (by omega) jk (by omega)
      (fun i a b => size i (by omega) (by omega))
      (fun i a b => quota i (by omega) (by omega))
      (fun i a b => keep i (by omega) (by omega)) yj pm farp
    refine ⟨(p, y, j), fun _ => ⟨pm, pz, yo, jpos, jk, yj, rr, ?_, ?_, ?_⟩⟩
    · intro a am ap ap'
      obtain ⟨n, hn, wk⟩ := rr a am ap
      exact farp ⟨n + 1, by omega, wk.snoc (sub _ pm) ap'⟩
    · intro a am ap az
      obtain ⟨n, hn, wk⟩ := rr a am ap
      exact free z (n + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (wk.snoc (sub k zk) az))
    · intro a am ap t tk tz at'
      obtain ⟨n, hn, wk⟩ := rr a am ap
      exact free z (n + 1 + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2
          ((wk.snoc (sub k tk) at').snoc (sub k zk) tz))
  choose df hdf using zinfo
  let pf : ℕ → ℕ := fun z => (df z).1
  let yf : ℕ → ℕ := fun z => (df z).2.1
  let jf : ℕ → ℕ := fun z => (df z).2.2
  -- First prove `Z.card ≤ 2`
  have hZle2 : Z.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨z1, m1, z2, m2, z3, m3, n12, n13, n23⟩ := two_lt_card.mp hgt
    set P3 : Finset ℕ := {pf z1, pf z2, pf z3}
    have hP3c : P3.card ≤ 3 := by
      calc ({pf z1, pf z2, pf z3} : Finset ℕ).card ≤ ({pf z2, pf z3} : Finset ℕ).card + 1 :=
            card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
    have hA3ne : (L (k-1) \ P3).Nonempty := by
      have : r ≤ (L (k-1) \ P3).card + P3.card := by
        rw [← size (k-1) (by omega) (by omega)]
        exact card_le_card_sdiff_add_card
      exact card_pos.mp (by omega)
    obtain ⟨s, sm, sk⟩ := exists_sink (free.mono_set (sdiff_subset.trans (sub (k-1)))) hA3ne
      ((card_le_card sdiff_subset).trans (by rw [size (k-1) (by omega) (by omega)]; omega))
    obtain ⟨sA, sP3⟩ := mem_sdiff.mp sm
    have sp1 : s ≠ pf z1 := fun e => sP3 (by simp [P3, e])
    have sp2 : s ≠ pf z2 := fun e => sP3 (by simp [P3, e])
    have sp3 : s ≠ pf z3 := fun e => sP3 (by simp [P3, e])
    have sub3 : outN D V s ⊆ (((L k).erase z1).erase z2).erase z3 := by
      intro x xm
      have sx := (mem_outN.mp xm).2
      rcases mem_union.mp (keepTop s sA xm) with xA | xB
      · exfalso
        by_cases xP3 : x ∈ P3
        · simp only [P3, mem_insert, mem_singleton] at xP3
          rcases xP3 with rfl | rfl | rfl
          · exact (hdf z1 m1).2.2.2.2.2.2.2.1 s sA sp1 sx
          · exact (hdf z2 m2).2.2.2.2.2.2.2.1 s sA sp2 sx
          · exact (hdf z3 m3).2.2.2.2.2.2.2.1 s sA sp3 sx
        · exact sk x (mem_sdiff.mpr ⟨xA, xP3⟩) sx
      · refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xB⟩⟩⟩
        · rintro rfl; exact (hdf x m3).2.2.2.2.2.2.2.2.1 s sA sp3 sx
        · rintro rfl; exact (hdf x m2).2.2.2.2.2.2.2.2.1 s sA sp2 sx
        · rintro rfl; exact (hdf x m1).2.2.2.2.2.2.2.2.1 s sA sp1 sx
    have c := card_le_card sub3
    rw [card_erase_of_mem (mem_erase.mpr ⟨n23.symm, mem_erase.mpr ⟨n13.symm, Zsub m3⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨n12.symm, Zsub m2⟩), card_erase_of_mem (Zsub m1)] at c
    have := quota (k-1) (by omega) (by omega) s sA
    omega
  -- Define `P = Z.image pf`, `U = Z ∪ {t ∈ L k : ∃ z ∈ Z, D t z}`, `A* = L (k-1) \ P`, `B* = L k \ U`
  set P := Z.image pf with hPdef
  set U := (L k).filter (fun t => t ∈ Z ∨ ∃ z ∈ Z, D t z = true) with hUdef
  set As := L (k-1) \ P with hAsdef
  set Bs := L k \ U with hBsdef
  have Psub : P ⊆ L (k-1) := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    exact (hdf z hz).1
  have hPpos : 1 ≤ P.card := by
    obtain ⟨z0, hz0⟩ := Zne
    exact card_pos.mpr ⟨pf z0, mem_image.mpr ⟨z0, hz0, rfl⟩⟩
  have hPle2 : P.card ≤ Z.card := card_image_le
  have Usub : U ⊆ L k := filter_subset _ _
  have ZsubU : Z ⊆ U := fun z hz => mem_filter.mpr ⟨Zsub hz, Or.inl hz⟩
  have hAscard : As.card + P.card = r := by
    rw [hAsdef, card_sdiff_add_card_eq_card Psub, size (k-1) (by omega) (by omega)]
  have hBscard : Bs.card + U.card = (L k).card := by
    rw [hBsdef, card_sdiff_add_card_eq_card Usub]
  have hAsne : As.Nonempty := card_pos.mp (by omega)
  have keepAs : ∀ a ∈ As, outN D V a ⊆ As ∪ Bs := by
    intro a am x xm
    obtain ⟨aA, aP⟩ := mem_sdiff.mp am
    have ax := (mem_outN.mp xm).2
    rcases mem_union.mp (keepTop a aA xm) with xA | xB
    · refine mem_union_left _ (mem_sdiff.mpr ⟨xA, fun xP => ?_⟩)
      obtain ⟨z, hz, rfl⟩ := mem_image.mp xP
      have ap : a ≠ pf z := fun e => aP (e ▸ mem_image.mpr ⟨z, hz, rfl⟩)
      exact (hdf z hz).2.2.2.2.2.2.2.1 a aA ap ax
    · refine mem_union_right _ (mem_sdiff.mpr ⟨xB, fun xU => ?_⟩)
      rcases (mem_filter.mp xU).2 with xZ | ⟨z, hz, xz⟩
      · have ap : a ≠ pf x := fun e => aP (e ▸ mem_image.mpr ⟨x, xZ, rfl⟩)
        exact (hdf x xZ).2.2.2.2.2.2.2.2.1 a aA ap ax
      · have ap : a ≠ pf z := fun e => aP (e ▸ mem_image.mpr ⟨z, hz, rfl⟩)
        exact (hdf z hz).2.2.2.2.2.2.2.2.2 a aA ap x xB xz ax
  -- Take a sink `s` of `As`: `outN D V s ⊆ Bs`, forcing `r ≤ Bs.card` and `U.card ≤ 2`
  obtain ⟨s, sm, sk⟩ := exists_sink (free.mono_set (sdiff_subset.trans (sub (k-1)))) hAsne
    (by rw [← hAsdef]; omega)
  have sOutBs : outN D V s ⊆ Bs := by
    intro x xm
    rcases mem_union.mp (keepAs s sm xm) with xA | xB
    · exact absurd (mem_outN.mp xm).2 (sk x xA)
    · exact xB
  have hBsge : r ≤ Bs.card :=
    (quota (k-1) (by omega) (by omega) s (mem_sdiff.mp sm).1).trans (card_le_card sOutBs)
  have hUpos : 1 ≤ U.card := (card_pos.mpr Zne).trans_le (card_le_card ZsubU)
  have hUle2 : U.card ≤ 2 := by omega
  have disjAB : Disjoint As Bs := disj.mono sdiff_subset sdiff_subset
  have WsubAB : As ∪ Bs ⊆ V := union_subset (sdiff_subset.trans (sub (k-1))) (sdiff_subset.trans (sub k))
  have degAs : ∀ a ∈ As, r ≤ (outN D (As ∪ Bs) a).card := by
    intro a am
    refine (quota (k-1) (by omega) (by omega) a (mem_sdiff.mp am).1).trans (card_le_card ?_)
    intro y ym
    exact mem_outN.mpr ⟨keepAs a am ym, (mem_outN.mp ym).2⟩
  -- For every `b ∈ Bs`, `b` has `≥ 2` heads in `As ∪ Bs ∪ P ∪ (U \ Z)`
  have headBs_sub : ∀ b ∈ Bs, outN D V b \ L (k+1) ⊆ (outN D (As ∪ Bs) b) ∪ P ∪ (U \ Z) := by
    intro b bm y ym
    obtain ⟨yo, yn⟩ := mem_sdiff.mp ym
    obtain ⟨bK, bU⟩ := mem_sdiff.mp bm
    have bZ : b ∉ Z := fun h => bU (ZsubU h)
    rcases mem_union.mp (nf_nonZ b bK bZ y yo yn) with yA | yK
    · by_cases yP : y ∈ P
      · exact mem_union_left _ (mem_union_right _ yP)
      · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr
          ⟨mem_union_left _ (mem_sdiff.mpr ⟨yA, yP⟩), (mem_outN.mp yo).2⟩))
    · by_cases yU : y ∈ U
      · by_cases yZ : y ∈ Z
        · exfalso
          exact bU (mem_filter.mpr ⟨bK, Or.inr ⟨y, yZ, (mem_outN.mp yo).2⟩⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨yU, yZ⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr
          ⟨mem_union_right _ (mem_sdiff.mpr ⟨yK, yU⟩), (mem_outN.mp yo).2⟩))
  -- Split on `U.card = 1` vs `U.card = 2`
  rcases (show U.card = 1 ∨ U.card = 2 by omega) with hU1 | hU2
  · -- Subcase `U.card = 1`: `Z = U`, `U \ Z = ∅`, `P.card = 1`, `Bs.card ≤ q`, `lc_short`!
    have hUZ : U \ Z = ∅ := by
      have : (U \ Z).card + Z.card = U.card := card_sdiff_add_card_eq_card ZsubU
      have := card_pos.mpr Zne
      exact card_eq_zero.mp (by omega)
    have hZ1 : Z.card = 1 := by
      have := card_le_card ZsubU; have := card_pos.mpr Zne; omega
    have hP1 : P.card = 1 := by omega
    refine lc_short (q := q) (r := r) disjAB (free.mono_set WsubAB) (by omega) (by omega)
      (by omega) (by omega) (by obtain ⟨a, am⟩ := hAsne; exact ⟨a, mem_union_left _ am⟩) degAs ?_
    intro b bm
    have hc := card_le_card (headBs_sub b bm)
    rw [hUZ, union_empty] at hc
    have c2 := (card_union_le (outN D (As ∪ Bs) b) P)
    have h2 := hno b (mem_sdiff.mp bm).1
    exact card_pos.mp (by omega)
  · -- Subcase `U.card = 2`: `Bs.card = r`, so `s` fans onto all of `Bs`; hence `Bs` has NO arc to `P`!
    have hBsr : Bs.card = r := by omega
    have sFan : outN D V s = Bs := eq_of_subset_of_card_le sOutBs
      (by rw [hBsr]; exact quota (k-1) (by omega) (by omega) s (mem_sdiff.mp sm).1)
    have noBsP : ∀ b ∈ Bs, ∀ p ∈ P, ¬ D b p = true := by
      intro b bm p hp bp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      have sb : D s b = true := (mem_outN.mp (sFan ▸ bm : b ∈ outN D V s)).2
      have sp : s ≠ pf z := fun e => (mem_sdiff.mp sm).2 (e ▸ hp)
      obtain ⟨n, hn, wk⟩ := (hdf z hz).2.2.2.2.2.2.1 s (mem_sdiff.mp sm).1 sp
      have hInfo := hdf z hz
      exact free z (n + 1 + 1 + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp hInfo.2.2.1).1 (mem_outN.mp hInfo.2.2.1).2
          (((wk.snoc (sub k (mem_sdiff.mp bm).1) sb).snoc (sub (k-1) hInfo.1) bp).snoc
            (sub k (Zsub hz)) hInfo.2.1))
    have hUZle1 : (U \ Z).card ≤ 1 := by
      have : (U \ Z).card + Z.card = U.card := card_sdiff_add_card_eq_card ZsubU
      have := card_pos.mpr Zne
      omega
    refine lc_short (q := q) (r := r) disjAB (free.mono_set WsubAB) (by omega) (by omega)
      (by omega) (by omega) (by obtain ⟨a, am⟩ := hAsne; exact ⟨a, mem_union_left _ am⟩) degAs ?_
    intro b bm
    have sub2 : outN D V b \ L (k+1) ⊆ outN D (As ∪ Bs) b ∪ (U \ Z) := by
      intro y ym
      rcases mem_union.mp (headBs_sub b bm ym) with h1 | h2
      · rcases mem_union.mp h1 with h1a | h1b
        · exact mem_union_left _ h1a
        · exact (noBsP b bm y h1b (mem_outN.mp (mem_sdiff.mp ym).1).2).elim
      · exact mem_union_right _ h2
    have hc := (card_le_card sub2).trans (card_union_le _ _)
    have h2 := hno b (mem_sdiff.mp bm).1
    exact card_pos.mp (by omega)

/-- **Payment form (Deliverable A1):** `r ≤ (L (k+1)).card + 1` whenever `|L k| ≤ q + 1`,
`4 ≤ r`, `r + 1 ≤ q`, `2 ≤ k`, `k ≤ r`, `k + 2 ≤ q`, flat `L 1 … L (k-1)`. -/
theorem lawS_wide_top_q1_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r + 1 ≤ q) (k2 : 2 ≤ k)
    (kq : k + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
    r ≤ (L (k+1)).card + 1 := by
  classical
  obtain ⟨z, zm, hz⟩ := lawS_wide_top_q1 L free sub r4 rq k2 kq depth size wide disj
    (fun i a b => quota i a b.le) step pred
  have sp : outN D V z ⊆ (outN D V z \ L (k+1)) ∪ L (k+1) := by
    intro y ym
    by_cases h : y ∈ L (k+1)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ym, h⟩)
  have := (card_le_card sp).trans (card_union_le _ _)
  have := quota k (by omega) le_rfl z zm
  omega

/-- **Climb-ready profile form (Deliverable A1):** kills `(r^{k-1}, ≤ q + 1, ≤ r - 2)` for all
`4 ≤ r`, `r + 1 ≤ q`, `2 ≤ k`, `k + 2 ≤ q` — including the unique survivor
`[12, 12, 12, 14 | ≤ 10]` at `(13, 12)` and `[11, 11, 11, 13 | ≤ 9]` at `(12, 11)`. -/
theorem wide_top_q1_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r + 1 ≤ q) (k2 : 2 ≤ k)
    (kq : k + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (wide : (L k).card ≤ q + 1)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (dip : (L (k + 1)).card + 2 ≤ r) : False := by
  have := lawS_wide_top_q1_payment L free sub r4 rq k2 kq depth size wide disj quota step pred
  omega

#print axioms lawS_wide_top_q1
#print axioms lawS_wide_top_q1_payment
#print axioms wide_top_q1_no_dip

end LeanCH.BR.ExtLawSA1WideTop2
