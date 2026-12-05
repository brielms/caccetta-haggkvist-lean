import checkpoints.shen_extension.EqualLayerTransit

/-!
# Law S for `(r^g, r+1, ≤ r)` at all `q ≥ r + 1` and Triangular Far-Bound Descent
## (Deliverables B4 and F)

Generic in `q`, `r`, `k`, `D`, `V`, `L`. No fixed numeric cells, no `sorry`, no `native_decide`.
Self-contained (depends only on `checkpoints.shen_extension.EqualLayerTransit`; minimal helper
lemmas copied from `claude_LawS2.lean` since `claude_*` have no `.olean`s).

## New results

1. **Item F (`tri_descent`, `far_level_gen`, `far_contra_tri`):**
   - `far_level_gen` relaxes `β ≤ r` in `far_level` to `β ≤ r + a + 2` (so at slack `q ≥ r + a`,
     `β = q - 1` is admissible and the `+ a` in `q = r + a` cancels the `- a` in `far_level`).
   - `tri_descent` + `far_contra_tri` replace the 3-step descent bound `r + 3 ≤ 3 * C` in
     `far_contra` by the full triangular descent bound `2 * r ≤ C * (C + 1)` (requiring only
     `C ≥ √(2r)` instead of `C ≥ r / 3 + 1`).

2. **Item B4 (`WideH.tails_le_two`, `lawS_a1_tri`, `lawS_b4_complete`):**
   - `WideH.tails_le_two` proves that under `WideH` (`|L 1| = … = |L (k-2)| = r`, `|L (k-1)| = r + 1`,
     `|L k| ≤ r`, `3 ≤ r`, `r + 1 ≤ q`, `3 ≤ k ≤ r`) together with `2 * k ≤ q + 2` and
     `k + r / 2 ≤ q`, the wide layer `L (k - 1)` has **at most two tails** (vertices with a head
     below `L (k - 1)`). Proof: classify any three distinct tails into deep (`w ∈ L j, j ≤ k - 3`,
     giving a full-fan sink in `L (k - 2)` within `k - 3` steps via `rigid_reach`) vs shallow
     (`w ∈ L (k - 2)`, giving pairwise disjoint `Rch(w)` in `L (k - 2)` with full-fan sinks);
     every combination (≥2 deep, 1 deep + 2 shallow, 3 shallow) closes a cycle of length `≤ q`.
   - `lawS_b4_complete` removes BOTH the `≤ 2 tails` hypothesis AND the `3 * k + 3 ≤ 2 * r`
     range restriction from `claude_LawS2.lawS_a1_two`: for ALL `3 ≤ r`, ALL `r + 1 ≤ q`, and
     ALL `3 ≤ k` in the full H3 depth range `k + 1 ≤ q - q / 2`, the profile `(r^g, r + 1, ≤ r)`
     admits a clean vertex `z ∈ L k` with `outN D V z ⊆ L (k + 1)` and hence `r ≤ (L (k + 1)).card`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ExtLawSB4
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


theorem walk_zero {D : CH.Digraph} {V : Finset ℕ} {a b : ℕ} (w : Walk D V a b 0) : a = b := by
  cases w; rfl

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


section Top
/-! Facts about a layer `Y` whose heads lie in `Y ∪ A`, `|A| = r`, with a rank `h0` on `Y`. -/

variable {D : CH.Digraph} {V : Finset ℕ} {r : ℕ} {Y A : Finset ℕ} {h0 : ℕ → ℕ}

theorem Y_in_pos (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v a : ℕ} (vm : v ∈ Y) (aA : a ∈ A) (nd : ¬ D v a = true) :
    1 ≤ (outN D V v ∩ Y).card := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ A.erase a := by
    intro z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl; exact nd (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have c2 := card_le_card s2
  rw [card_erase_of_mem aA, hA] at c2
  have := qY v vm
  have := card_pos.mpr ⟨a, aA⟩
  omega

theorem Y_fan (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v s : ℕ} (vm : v ∈ Y) (sA : s ∈ A) (nd : ¬ D v s = true)
    (one : (outN D V v ∩ Y).card ≤ 1) : ∀ a ∈ A, a ≠ s → D v a = true := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ A.erase s := by
    intro z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl; exact nd (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have := qY v vm
  have eq : outN D V v ∩ A = A.erase s := by
    refine eq_of_subset_of_card_le s2 ?_
    rw [card_erase_of_mem sA, hA]; omega
  intro a aA as
  have : a ∈ A.erase s := mem_erase.mpr ⟨as, aA⟩
  rw [← eq] at this
  exact (mem_outN.mp (mem_inter.mp this).1).2

theorem Y_fan0 (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v : ℕ} (vm : v ∈ Y) (zero : (outN D V v ∩ Y).card = 0) :
    ∀ a ∈ A, D v a = true := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have := qY v vm
  have eq : outN D V v ∩ A = A :=
    eq_of_subset_of_card_le inter_subset_right (by rw [hA]; omega)
  intro a aA
  rw [← eq] at aA
  exact (mem_outN.mp (mem_inter.mp aA).1).2

theorem Y_in_le (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {v : ℕ} (vm : v ∈ Y) :
    (outN D V v ∩ Y).card ≤ (above h0 Y v).card := by
  apply card_le_card
  intro w wm
  obtain ⟨wo, wl⟩ := mem_inter.mp wm
  exact mem_filter.mpr ⟨wl, hr v vm w wl (mem_outN.mp wo).2⟩

theorem Y_descend (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {v x n : ℕ}
    (vm : v ∈ Y) (nv : Near D V x n v) (ne : (outN D V v ∩ Y).Nonempty) :
    ∃ v' ∈ Y, Near D V x (n+1) v' ∧ D v v' = true ∧
      (above h0 Y v').card + (outN D V v ∩ Y).card ≤ (above h0 Y v).card := by
  obtain ⟨w, wm, le⟩ := exists_head h0 (X := Y) (x := v) inter_subset_right ne
    (fun w wm => hr v vm w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2)
  exact ⟨w, (mem_inter.mp wm).2, nv.next (mem_inter.mp wm).1,
    (mem_outN.mp (mem_inter.mp wm).1).2, le⟩

/-- Descent: while the budget lasts, the walk keeps missing `a` and climbs in rank. -/
theorem Y_descent (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {x a N : ℕ}
    (aA : a ∈ A) (nop : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 1 ≤ N → ¬ D v a = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 1 ≤ N →
      ∃ u ∈ Y, ¬ D u a = true ∧ (above h0 Y u).card + c ≤ (above h0 Y v).card := by
  intro c
  induction c with
  | zero => intro v vm n nv hn; exact ⟨v, vm, nop v vm n nv (by omega), by omega⟩
  | succ c ih =>
    intro v vm n nv hn
    have i1 := Y_in_pos hY qY hA vm aA (nop v vm n nv (by omega))
    obtain ⟨v', vm', nv', -, le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    obtain ⟨u, um, nu, lu⟩ := ih v' vm' (n+1) nv' (by omega)
    exact ⟨u, um, nu, by omega⟩

end Top

/-- **Climb.** Flat forward-closed block `L j … L (k-1)` with a prescribed rank `h0` on
`L (k-2)`: the FL invariant (slack `0`) at `L (k-2)`. -/
theorem climb {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k - 2), ∀ w ∈ L (k - 2), D x w = true → h0 x < h0 w)
    {x : ℕ} (xm : x ∈ L j) :
    (∃ v ∈ L (k-2), Near D V x (k-2-j) v ∧ (above h0 (L (k-2)) v).card + (k-1-j) ≤ r) ∨
    (∃ v ∈ L (k-2), Near D V x (k-1-j) v ∧ (above h0 (L (k-2)) v).card = 0) := by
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
  choose h1 hh using ranks
  have Lk2 : j + (t - 1) = k - 2 := by omega
  let h : ℕ → ℕ → ℕ := Function.update h1 (t-1) h0
  have e0 : h (t-1) = h0 := Function.update_self _ _ _
  have hh' : ∀ l, l < t → ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h l a < h l w := by
    intro l hl a am w wm arc
    by_cases e : l = t - 1
    · subst e
      rw [e0]
      rw [Lk2] at am wm
      exact hr a am w wm arc
    · have : h l = h1 l := Function.update_of_ne e _ _
      rw [this]
      exact hh l hl a am w wm arc
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh' i hi a am w wm arc,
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
  rcases inv (t-1) (by omega) with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · left
    have vm' : v ∈ L (j + (t-1)) := vm
    have cv' : (above (h (t-1)) (L (j + (t-1))) v).card + (t-1) + 1 ≤ r + 0 := cv
    rw [Lk2] at vm' cv'
    rw [e0] at cv'
    exact ⟨v, vm', nv.mono (by omega), by omega⟩
  · right
    have vm' : v ∈ L (j + (t-1)) := vm
    have cv' : (above (h (t-1)) (L (j + (t-1))) v).card ≤ 0 := cv
    rw [Lk2] at vm' cv'
    rw [e0] at cv'
    exact ⟨v, vm', nv.mono (by omega), by omega⟩

/-- **Far vertex, low witness.** If `x ∈ L j` reaches `p ∈ L (k-1)` by no walk of length `≤ N`
(`k - j ≤ N`), some `u ∈ L (k-2)` misses `p` and has at most `r - N` vertices above it. -/
theorem far_low {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k - 2), ∀ w ∈ L (k - 2), D x w = true → h0 x < h0 w)
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k - 1)) {N : ℕ} (hN : k - j ≤ N)
    (far : ¬ ∃ n, n ≤ N ∧ Walk D V x p n) :
    ∃ u ∈ L (k-2), ¬ D u p = true ∧ (above h0 (L (k-2)) u).card + N ≤ r := by
  classical
  have hY : ∀ v ∈ L (k-2), outN D V v ⊆ L (k-2) ∪ L (k-1) := by
    intro v vm
    have := keep (k-2) (by omega) (by omega) v vm
    rwa [show k - 2 + 1 = k - 1 by omega] at this
  have qY : ∀ v ∈ L (k-2), r ≤ (outN D V v).card := quota (k-2) (by omega) (by omega)
  have hA := size (k-1) (by omega) le_rfl
  have nop : ∀ v ∈ L (k-2), ∀ n, Near D V x n v → n + 1 ≤ N → ¬ D v p = true := by
    intro v vm n nv hn vp
    obtain ⟨m, hm, wk⟩ := nv.next (mem_outN.mpr ⟨sub _ pm, vp⟩)
    exact far ⟨m, by omega, wk⟩
  rcases climb L free sub r1 rq jk size quota keep h0 hr xm with ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · obtain ⟨u, um, nu, lu⟩ := Y_descent hY qY hA hr pm nop (N - (k-1-j)) v vm (k-2-j) nv
      (by omega)
    exact ⟨u, um, nu, by omega⟩
  · exfalso
    have := Y_in_le hr (V := V) vm
    have vp := Y_fan0 hY qY hA vm (by omega) p pm
    exact nop v vm (k-1-j) nv (by omega) vp


/-- The top of a rank has no head in its set. -/
theorem top_sink {D : CH.Digraph} {X : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) (ne : X.Nonempty) :
    ∃ x0 ∈ X, ∀ w ∈ X, ¬ D x0 w = true := by
  obtain ⟨x0, xm, hx⟩ := exists_max_image X h ne
  exact ⟨x0, xm, fun w wm arc => by have := hr x0 xm w wm arc; have := hx w wm; omega⟩

/-- Descent along top in-layer heads reaches a vertex with no head in `X`. -/
theorem descend_sink {D : CH.Digraph} {V X : Finset ℕ} {h : ℕ → ℕ} {y : ℕ}
    (XV : X ⊆ V) (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) :
    ∀ c, ∀ x ∈ X, ∀ n, Near D V y n x → (above h X x).card ≤ c →
      ∃ x0 ∈ X, Near D V y (n + c) x0 ∧ ∀ w ∈ X, ¬ D x0 w = true := by
  classical
  intro c
  induction c with
  | zero =>
    intro x xm n nx hc
    refine ⟨x, xm, nx, fun w wm arc => ?_⟩
    have : w ∈ above h X x := mem_filter.mpr ⟨wm, hr x xm w wm arc⟩
    have := card_pos.mpr ⟨w, this⟩
    omega
  | succ c ih =>
    intro x xm n nx hc
    by_cases hs : ∀ w ∈ X, ¬ D x w = true
    · exact ⟨x, xm, nx.mono (by omega), hs⟩
    push Not at hs
    obtain ⟨w, wm, arc⟩ := hs
    have ne : (outN D V x ∩ X).Nonempty := ⟨w, mem_inter.mpr ⟨mem_outN.mpr ⟨XV wm, arc⟩, wm⟩⟩
    obtain ⟨w', wm', le⟩ := exists_head h (X := X) (x := x) inter_subset_right ne
      (fun z zm => hr x xm z (mem_inter.mp zm).2 (mem_outN.mp (mem_inter.mp zm).1).2)
    have pos := card_pos.mpr ne
    obtain ⟨x0, x0m, n0, s0⟩ := ih w' (mem_inter.mp wm').2 (n+1)
      (nx.next (mem_inter.mp wm').1) (by omega)
    exact ⟨x0, x0m, n0.mono (by omega), s0⟩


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

/-- **Clean vertex over a wide inner layer (local core).** `P` (`r ≤ |P| ≤ q`) and `N`
(`1 ≤ |N| ≤ r`) disjoint in a q-free `V`, `3 ≤ r`; a set `T ⊆ P` ("tails") such that every
other vertex of `P` has `≥ r` heads, all in `P ∪ N`; no arc from `P ∪ N` into `T`; every head
of a vertex of `N` lies in `P ∪ N ∪ Top`. Then some `z ∈ N` has all its heads in `Top`.
Proof: `T = ∅`: `local_cv` with `A` an `r`-subset of `P`. `T ≠ ∅`: `lc_short` on `(P \ T, N)`. -/
theorem cv_inner_core {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} {P N T Top : Finset ℕ}
    (disj : Disjoint P N) (free : QFree D V q) (PV : P ⊆ V) (NV : N ⊆ V) (r3 : 3 ≤ r)
    (hPr : r ≤ P.card) (hPq : P.card ≤ q) (hN : N.card ≤ r) (TP : T ⊆ P)
    (quotaP : ∀ p ∈ P, p ∉ T → r ≤ (outN D V p).card)
    (keepP : ∀ p ∈ P, p ∉ T → outN D V p ⊆ P ∪ N)
    (noT : ∀ x ∈ P ∪ N, ∀ s ∈ T, ¬ D x s = true)
    (keepN : ∀ z ∈ N, outN D V z ⊆ P ∪ N ∪ Top) (ne : N.Nonempty) :
    ∃ z ∈ N, outN D V z ⊆ Top := by
  classical
  by_contra hno
  push Not at hno
  have Nhead : ∀ z ∈ N, ∃ y ∈ outN D V z, y ∈ P ∪ N := by
    intro z zm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (hno z zm)
    rcases mem_union.mp (keepN z zm ym) with h | h
    · exact ⟨y, ym, h⟩
    · exact absurd h yn
  have WV : P ∪ N ⊆ V := union_subset PV NV
  by_cases hT : T = ∅
  · subst hT
    obtain ⟨A, AP, hA⟩ := exists_subset_card_eq hPr
    set B := (P \ A) ∪ N with hB
    have AB : Disjoint A B := by
      rw [hB, disjoint_union_right]
      exact ⟨disjoint_sdiff, disj.mono_left AP⟩
    have WE : A ∪ B = P ∪ N := by
      rw [hB, ← union_assoc, union_sdiff_of_subset AP]
    have nT : ∀ p, p ∉ (∅ : Finset ℕ) := fun p => by simp
    have degW : ∀ p ∈ P, r ≤ (outN D (A ∪ B) p).card := by
      intro p pP
      refine (quotaP p pP (nT p)).trans (card_le_card ?_)
      intro y ym
      exact mem_outN.mpr ⟨WE ▸ keepP p pP (nT p) ym, (mem_outN.mp ym).2⟩
    refine local_cv AB (WE ▸ free.mono_set WV) r3 (by omega) hA ?_
      (fun a am => degW a (AP am)) ?_
    · rw [hB]
      refine (card_union_le _ _).trans ?_
      rw [card_sdiff_of_subset AP, hA]
      omega
    · intro b bm
      rcases mem_union.mp bm with h | h
      · exact card_pos.mp (by have := degW b (mem_sdiff.mp h).1; omega)
      · obtain ⟨y, ym, yW⟩ := Nhead b h
        exact ⟨y, mem_outN.mpr ⟨WE ▸ yW, (mem_outN.mp ym).2⟩⟩
  · obtain ⟨s, sT⟩ := nonempty_iff_ne_empty.mpr hT
    set A := P \ T with hA
    have AN : Disjoint A N := disj.mono_left sdiff_subset
    have AW : A ∪ N ⊆ V := union_subset (sdiff_subset.trans PV) NV
    have inW : ∀ x ∈ P ∪ N, ∀ y ∈ outN D V x, y ∈ P ∪ N → y ∈ A ∪ N := by
      intro x xm y ym yW
      rcases mem_union.mp yW with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun yT => noT x xm y yT (mem_outN.mp ym).2⟩)
      · exact mem_union_right _ h
    refine lc_short (q := q) (r := r) AN (free.mono_set AW) (by omega) (by omega) (hN.trans (hPr.trans hPq)) ?_
      (by obtain ⟨z, zm⟩ := ne; exact ⟨z, mem_union_right _ zm⟩) ?_ ?_
    · have : A.card + 1 ≤ P.card := by
        rw [hA, card_sdiff_of_subset TP]
        have := card_pos.mpr ⟨s, sT⟩
        have := card_le_card TP
        omega
      omega
    · intro a am
      obtain ⟨aP, aT⟩ := mem_sdiff.mp am
      refine (quotaP a aP aT).trans (card_le_card ?_)
      intro y ym
      exact mem_outN.mpr ⟨inW a (mem_union_left _ aP) y ym (keepP a aP aT ym),
        (mem_outN.mp ym).2⟩
    · intro z zm
      obtain ⟨y, ym, yW⟩ := Nhead z zm
      exact ⟨y, mem_outN.mpr ⟨inW z (mem_union_right _ zm) y ym yW, (mem_outN.mp ym).2⟩⟩


/-! ## Law S, part 1: one wide layer of excess one (claude, 30 Nov)

Setting `WideH`: flat `L 1 … L (k-2)` (width `r`), `|L (k-1)| = r + 1`, `|L k| ≤ r`, out-degree
`≥ r` on `L 1 … L k`, heads of `L i` in `L 0 … L (i+1)`, BFS depth walks and predecessors on
`L (k-1)`, `L k`, `3 ≤ r`, `r + 1 ≤ q`, `3 ≤ k ≤ r`. -/

/-- Ranked walks climb. -/
theorem walk_rank {D : CH.Digraph} {X : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) :
    ∀ {x y n : ℕ}, Walk D X x y n → x ∈ X → (above h X y).card + n ≤ (above h X x).card := by
  classical
  intro x y n w
  induction w with
  | refl a => intro _; simp
  | @step a b c k hb hab _ ih =>
    intro ha
    have h1 := ih hb
    have lt0 := hr a ha b hb hab
    have sub : above h X b ⊆ (above h X a).erase b := by
      intro z zm
      obtain ⟨zX, lt⟩ := mem_filter.mp zm
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨zX, lt0.trans lt⟩⟩
      rintro rfl; omega
    have bm : b ∈ above h X a := mem_filter.mpr ⟨hb, lt0⟩
    have := card_le_card sub
    rw [card_erase_of_mem bm] at this
    have := card_pos.mpr ⟨b, bm⟩
    omega

/-- Vertices of `P` reached from `w` by a walk inside `P`. -/
noncomputable def Rch (D : CH.Digraph) (P : Finset ℕ) (w : ℕ) : Finset ℕ := by
  classical exact P.filter (fun v => ∃ n, Walk D P w v n)

section RchSec
variable {D : CH.Digraph} {P : Finset ℕ} {w : ℕ}

theorem mem_Rch {v : ℕ} : v ∈ Rch D P w ↔ v ∈ P ∧ ∃ n, Walk D P w v n := by
  classical
  unfold Rch
  exact mem_filter

theorem Rch_sub : Rch D P w ⊆ P := fun _ hv => (mem_Rch.mp hv).1

theorem Rch_closed {v x : ℕ} (hv : v ∈ Rch D P w) (xP : x ∈ P) (arc : D v x = true) :
    x ∈ Rch D P w := by
  obtain ⟨-, n, wk⟩ := mem_Rch.mp hv
  exact mem_Rch.mpr ⟨xP, n+1, wk.snoc xP arc⟩

theorem Rch_self (wP : w ∈ P) : w ∈ Rch D P w := mem_Rch.mpr ⟨wP, 0, .refl w⟩

theorem Rch_short {h : ℕ → ℕ} (hr : ∀ x ∈ P, ∀ y ∈ P, D x y = true → h x < h y) (wP : w ∈ P)
    {v : ℕ} (hv : v ∈ Rch D P w) : ∃ n, n + 1 ≤ P.card ∧ Walk D P w v n := by
  obtain ⟨-, n, wk⟩ := mem_Rch.mp hv
  have := walk_rank hr wk wP
  have := above_card_lt (h := h) wP
  exact ⟨n, by omega, wk⟩

theorem Rch_sink {V : Finset ℕ} {h : ℕ → ℕ} (PV : P ⊆ V)
    (hr : ∀ x ∈ P, ∀ y ∈ P, D x y = true → h x < h y) (wP : w ∈ P) :
    ∃ s ∈ Rch D P w, Near D V w ((Rch D P w).card - 1) s ∧ ∀ x ∈ P, ¬ D s x = true := by
  have RV : Rch D P w ⊆ V := Rch_sub.trans PV
  have hrR : ∀ x ∈ Rch D P w, ∀ y ∈ Rch D P w, D x y = true → h x < h y :=
    fun x xm y ym arc => hr x (Rch_sub xm) y (Rch_sub ym) arc
  have wR := Rch_self (D := D) wP
  have := above_card_lt (h := h) wR
  obtain ⟨s, sm, ns, sk⟩ := descend_sink RV hrR ((Rch D P w).card - 1) w wR 0
    ⟨0, le_rfl, .refl w⟩ (by omega)
  exact ⟨s, sm, by simpa using ns, fun x xP arc => sk x (Rch_closed sm xP arc) arc⟩

end RchSec

structure WideH (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r + 1 ≤ q
  k3 : 3 ≤ k
  kr : k ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r
  wide : (L (k-1)).card = r + 1
  narrow : (L k).card ≤ r
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  predW : ∀ c ∈ L (k-1), ∃ v ∈ L (k-2), D v c = true
  predN : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true
  disj : Disjoint (L (k-1)) (L k)

namespace WideH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem noRoot (H : WideH D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kr; have := H.rq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- **The flat prefix is forward-closed** (slack `≥ 1`): a lowest tail `v ∈ L i` with back head
`y ∈ L j` is reached from `y` within `r` (`far_low`), closing a walk of length `≤ r + 1`. -/
theorem keep (H : WideH D V L q r k u) :
    ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro i1 ik v vm y ym
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  obtain ⟨j, jle, yj⟩ := H.step i i1 (by omega) v vm y ym
  by_cases hj : j = i ∨ j = i + 1
  · rcases hj with e | e
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  exfalso
  have j0 : j ≠ 0 := by
    intro e; rw [e] at yj; exact H.noRoot i1 (by omega) vm ym yj
  have ji : j < i := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (i+1-2)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i+1-2) (by omega) (by omega)]; omega)
  have vm' : v ∈ L (i + 1 - 1) := by rwa [show i + 1 - 1 = i by omega]
  obtain ⟨w, wm, nw, lw⟩ := far_low (k := i+1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i' a b => H.size i' (by omega) (by omega))
    (fun i' a b => H.quota i' (by omega) (by omega))
    (fun i' a b => IH i' (by omega) (by omega) (by omega))
    h0 hr yj vm' (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free v (n+1) (by omega) (by omega) (.step (H.sub j yj) (mem_outN.mp ym).2 wk))
  have hY : ∀ x ∈ L (i+1-2), outN D V x ⊆ L (i+1-2) ∪ L i := by
    intro x xm
    have := IH (i+1-2) (by omega) (by omega) (by omega) x xm
    rwa [show i + 1 - 2 + 1 = i by omega] at this
  have z0 : (outN D V w ∩ L (i+1-2)).card = 0 := by
    have := Y_in_le hr (V := V) wm; omega
  exact nw (Y_fan0 hY (H.quota _ (by omega) (by omega)) (H.size i i1 (by omega)) wm z0 v vm)

/-- **Reach into the wide layer.** `y ∈ L j` (`j ≤ k - 2`), `E` containing a vertex `p'` of
`L (k-1)` with a predecessor in `L (k-2)`, and no vertex of `L (k-2)` reached from `y` within
`r - 1` points into `E`. Then `|L (k-1) \ E| ≥ r` and `y` reaches all of `L (k-1) \ E` within
`r - 1`. -/
theorem rw_reach (H : WideH D V L q r k u) {y j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 2)
    (ym : y ∈ L j) (E : Finset ℕ) {v' p' : ℕ} (v'm : v' ∈ L (k - 2)) (p'E : p' ∈ E)
    (p'W : p' ∈ L (k - 1)) (arc : D v' p' = true)
    (nop : ∀ v ∈ L (k - 2), ∀ n, n ≤ r - 1 → Walk D V y v n → ∀ e ∈ E, ¬ D v e = true) :
    r ≤ (L (k-1) \ E).card ∧ ∀ x ∈ L (k-1), x ∉ E → Near D V y (r-1) x := by
  classical
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  have hP := H.size (k-2) (by omega) le_rfl
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  have v'far : ∀ n, n ≤ r - 1 → ¬ Walk D V y v' n :=
    fun n hn wk => nop v' v'm n hn wk p' p'E arc
  obtain ⟨s, sm, ns, sk⟩ : ∃ s ∈ L (k-2), Near D V y (r-2) s ∧
      ∀ x ∈ L (k-2), ¬ D s x = true := by
    rcases eq_or_lt_of_le jk with e | lt
    · rw [e] at ym
      have v'R : v' ∉ Rch D (L (k-2)) y := by
        intro hv
        obtain ⟨n, hn, wk⟩ := Rch_short hr ym hv
        exact v'far n (by omega) (wk.mono (H.sub _))
      have Rc : (Rch D (L (k-2)) y).card + 1 ≤ r := by
        have : Rch D (L (k-2)) y ⊆ (L (k-2)).erase v' := fun x xm =>
          mem_erase.mpr ⟨fun ex => v'R (ex ▸ xm), Rch_sub xm⟩
        have := card_le_card this
        rw [card_erase_of_mem v'm, hP] at this
        have := card_pos.mpr ⟨y, Rch_self (D := D) ym⟩
        omega
      obtain ⟨s, sm, ns, sk⟩ := Rch_sink (H.sub (k-2)) hr ym
      exact ⟨s, Rch_sub sm, ns.mono (by omega), sk⟩
    · have e1 : k - 1 - 1 = k - 2 := by omega
      have rr := rigid_reach (k := k-1) (j := j) L H.free H.sub (by omega) (by omega) (by omega)
        (by omega) (fun i a b => H.size i (by omega) (by omega))
        (fun i a b => H.quota i (by omega) (by omega))
        (fun i a b => H.keep i (by omega) (by omega)) ym (by rw [e1]; exact v'm)
        (fun ⟨n, hn, wk⟩ => v'far n hn wk)
      rw [e1] at rr
      have Ene : ((L (k-2)).erase v').Nonempty := by
        rw [← card_pos, card_erase_of_mem v'm, hP]; omega
      obtain ⟨s, sm, sk⟩ := top_sink (D := D) (h := h)
        (fun x xm y ym arc => hr x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) arc) Ene
      obtain ⟨n, hn, wk⟩ := rr s (mem_of_mem_erase sm) (ne_of_mem_erase sm)
      refine ⟨s, mem_of_mem_erase sm, ⟨n, by omega, wk⟩, fun x xm arc => ?_⟩
      by_cases ex : x = v'
      · rw [ex] at arc
        exact v'far (n+1) (by omega) (wk.snoc (H.sub _ v'm) arc)
      · exact sk x (mem_erase.mpr ⟨ex, xm⟩) arc
  obtain ⟨n0, hn0, wk0⟩ := ns
  have keepS : outN D V s ⊆ L (k-1) \ E := by
    intro x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact mem_sdiff.mpr ⟨h1, fun xE => nop s sm n0 (by omega) wk0 x xE (mem_outN.mp xm).2⟩
  have qs := H.quota (k-2) (by omega) (by omega) s sm
  have small : (L (k-1) \ E).card ≤ r := by
    have : L (k-1) \ E ⊆ (L (k-1)).erase p' := fun x xm =>
      mem_erase.mpr ⟨fun ex => (mem_sdiff.mp xm).2 (ex ▸ p'E), (mem_sdiff.mp xm).1⟩
    have := card_le_card this
    rw [card_erase_of_mem p'W, H.wide] at this
    omega
  have eq := eq_of_subset_of_card_le keepS (small.trans qs)
  refine ⟨qs.trans (card_le_card keepS), fun x xm xE => ?_⟩
  have : x ∈ outN D V s := by rw [eq]; exact mem_sdiff.mpr ⟨xm, xE⟩
  exact ⟨n0 + 1, by omega, wk0.snoc (mem_outN.mp this).1 (mem_outN.mp this).2⟩

/-- A tail of `L (k-1)` has a back head in `L 1 … L (k-2)`. -/
theorem tail_head (H : WideH D V L q r k u) {c : ℕ} (cm : c ∈ L (k - 1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ k - 2 ∧ w ∈ L j := by
  have k3 := H.k3
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step (k-1) (by omega) (by omega) c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.noRoot (i := k-1) (by omega) (by omega) cm wo)
    · exact e
  · by_contra hc
    rcases (show j = k - 1 ∨ j = k by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- **F1 (slack `≥ 2`)**: no arc from `L (k-1) ∪ L k` into a tail of `L (k-1)`. -/
theorem noIntoTail (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c x : ℕ} (cm : c ∈ L (k - 1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) (xm : x ∈ L (k - 1) ∪ L k) (arc : D x c = true) :
    False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have cV := H.sub _ cm
  have cw := (mem_outN.mp wo).2
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  obtain ⟨-, reach⟩ := H.rw_reach j1 jk wj {c} v'm (mem_singleton_self c) cm v'c (by
    intro v vm n hn wk e eE ve
    rw [mem_singleton.mp eE] at ve
    exact H.free c (n+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV ve)))
  rcases mem_union.mp xm with xW | xN
  · have xc : x ≠ c := by
      rintro rfl; exact H.free x 1 le_rfl (by omega) (.step cV arc (.refl x))
    obtain ⟨m, hm, wk⟩ := reach x xW (by simpa using xc)
    exact H.free c (m+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV arc))
  · obtain ⟨x', x'W, x'x⟩ := H.predN x xN
    have xV := H.sub _ xN
    have x'c : x' ≠ c := by
      rintro rfl
      exact H.free x' 2 (by omega) (by omega) (.step xV x'x (.step cV arc (.refl x')))
    obtain ⟨m, hm, wk⟩ := reach x' x'W (by simpa using x'c)
    exact H.free c (m+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 cw ((wk.snoc xV x'x).snoc cV arc))

/-- **Back heads one layer down (slack `≥ 2`)**: every back head of a vertex of `L (k-1)` lies in
`L (k-2)` (`far_low` with `N = r` reaches every vertex of `L (k-2)`, the predecessor included). -/
theorem tail_back (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c w j : ℕ} (cm : c ∈ L (k - 1))
    (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (wj : w ∈ L j) : j = k - 2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra hj
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  have e1 : k - 1 - 1 = k - 2 := by omega
  have e2 : k - 1 - 2 = k - 3 := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (k-1-2)) (H.free.mono_set (H.sub _))
    (by rw [e2, H.size (k-3) (by omega) (by omega)]; omega)
  obtain ⟨x, xm, nx, lx⟩ := far_low (k := k-1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i a b => H.size i (by omega) (by omega))
    (fun i a b => H.quota i (by omega) (by omega))
    (fun i a b => H.keep i (by omega) (by omega))
    h0 hr wj (by rw [e1]; exact v'm) (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free c (n+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) v'c)))
  have hY : ∀ y ∈ L (k-1-2), outN D V y ⊆ L (k-1-2) ∪ L (k-2) := by
    intro y ym
    rw [e2] at ym ⊢
    have := H.keep (k-3) (by omega) (by omega) y ym
    rwa [show k - 3 + 1 = k - 2 by omega] at this
  have z0 : (outN D V x ∩ L (k-1-2)).card = 0 := by
    have := Y_in_le hr (V := V) xm; omega
  exact nx (Y_fan0 hY (fun y ym => H.quota (k-1-2) (by omega) (by omega) y ym)
    (H.size (k-2) (by omega) le_rfl) xm z0 v' v'm)

/-- A tail's back head lies in `L (k-2)` (slack `≥ 2`). -/
theorem tail_headP (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c : ℕ} (cm : c ∈ L (k - 1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) : ∃ w ∈ outN D V c, w ∈ L (k-2) := by
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have := H.tail_back q2 cm wo j1 jk wj
  rw [this] at wj
  exact ⟨w, wo, wj⟩

/-- **At most one tail (slack `≥ 2`).** The in-layer reach sets of the two back heads are
disjoint (a common sink would miss both tails), so the two sinks are reached within `r - 2`
together, and each points to the other tail: a closed walk of length `≤ r + 2`. -/
theorem tail_unique (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {c1 c2 : ℕ}
    (c1m : c1 ∈ L (k - 1)) (c2m : c2 ∈ L (k - 1))
    (t1 : ¬ outN D V c1 ⊆ L (k-1) ∪ L k) (t2 : ¬ outN D V c2 ⊆ L (k-1) ∪ L k) : c1 = c2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra ne
  obtain ⟨w1, w1o, w1P⟩ := H.tail_headP q2 c1m t1
  obtain ⟨w2, w2o, w2P⟩ := H.tail_headP q2 c2m t2
  have hP := H.size (k-2) (by omega) le_rfl
  have PV := H.sub (k-2)
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set PV) (by omega)
  have miss : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∀ v ∈ Rch D (L (k-2)) w, ¬ D v c = true := by
    intro c w cm wo wP v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wP vm
    exact H.free c (n+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono PV).snoc (H.sub _ cm) vc))
  have headW : ∀ s ∈ L (k-2), (∀ x ∈ L (k-2), ¬ D s x = true) → outN D V s ⊆ L (k-1) := by
    intro s sm sk x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact h1
  have disjR : Disjoint (Rch D (L (k-2)) w1) (Rch D (L (k-2)) w2) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y
        (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σP := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L (k-1)).erase c1).erase c2 := by
      intro x xm
      have xW := headW σ σP (fun x xP arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xP arc, Rch_closed σ2 xP arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact miss c2m w2o w2P σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact miss c1m w1o w1P σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m,
      H.wide] at this
    have := H.quota (k-2) (by omega) (by omega) σ σP
    omega
  have sumR : (Rch D (L (k-2)) w1).card + (Rch D (L (k-2)) w2).card ≤ r := by
    rw [← card_union_of_disjoint disjR, ← hP]
    exact card_le_card (union_subset Rch_sub Rch_sub)
  have pos1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1P⟩
  have pos2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2P⟩
  have fanS : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∃ s ∈ L (k-2), Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧
        ∀ x ∈ L (k-1), x ≠ c → D s x = true := by
    intro c w cm wo wP
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink PV hr wP
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L (k-1)).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s (Rch_sub sm) sk xm⟩
      rintro rfl; exact miss cm wo wP s sm (mem_outN.mp xm).2
    have qs := H.quota (k-2) (by omega) (by omega) s (Rch_sub sm)
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wide]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  obtain ⟨s1, -, ⟨m1, hm1, wk1⟩, f1⟩ := fanS c1m w1o w1P
  obtain ⟨s2, -, ⟨m2, hm2, wk2⟩, f2⟩ := fanS c2m w2o w2P
  have a12 := f1 c2 c2m (Ne.symm ne)
  have a21 := f2 c1 c1m ne
  have W12 : Walk D V w1 w2 (m1 + 1 + 1) :=
    (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
  have W21 : Walk D V w2 c1 (m2 + 1) := wk2.snoc (H.sub _ c1m) a21
  exact H.free c1 (m1 + 1 + 1 + (m2 + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))

/-- **F2 (slack `≥ 2`)**: no vertex of `L k` has a head in `L 1 … L (k-2)`. -/
theorem noDeepN (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) {z y j : ℕ} (zm : z ∈ L k)
    (yo : y ∈ outN D V z) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (yj : y ∈ L j) : False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  have zy := (mem_outN.mp yo).2
  have yV := (mem_outN.mp yo).1
  have zV := H.sub _ zm
  obtain ⟨p', p'W, p'z⟩ := H.predN z zm
  have p'E : p' ∈ (L (k-1)).filter (fun e => D e z = true) := mem_filter.mpr ⟨p'W, p'z⟩
  obtain ⟨v', v'm, v'p⟩ := H.predW p' p'W
  have closeE : ∀ x n, Walk D V y x n → n ≤ r - 1 →
      ∀ e ∈ (L (k-1)).filter (fun e => D e z = true), ¬ D x e = true := by
    intro x n wk hn e eE xe
    have ez := (mem_filter.mp eE).2
    exact H.free z (n+1+1+1) (by omega) (by omega)
      (.step yV zy ((wk.snoc (H.sub _ (mem_filter.mp eE).1) xe).snoc zV ez))
  obtain ⟨big, reach⟩ := H.rw_reach j1 jk yj _ v'm p'E p'W v'p
    (fun v _ n hn wk e eE ve => closeE v n wk hn e eE ve)
  set E := (L (k-1)).filter (fun e => D e z = true) with hE
  set A := (L (k-1) \ E).filter (fun x => outN D V x ⊆ L (k-1) ∪ L k) with hA
  have Ane : A.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have : (L (k-1) \ E).card ≤ 1 := by
      rw [card_le_one]
      intro a am b bm
      have ta : ¬ outN D V a ⊆ L (k-1) ∪ L k := fun hh => by
        have : a ∈ A := mem_filter.mpr ⟨am, hh⟩
        rw [hne] at this; simp at this
      have tb : ¬ outN D V b ⊆ L (k-1) ∪ L k := fun hh => by
        have : b ∈ A := mem_filter.mpr ⟨bm, hh⟩
        rw [hne] at this; simp at this
      exact H.tail_unique q2 (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1 ta tb
    omega
  have AW : A ⊆ L (k-1) := fun x xm => (mem_sdiff.mp (mem_filter.mp xm).1).1
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-1)) (H.free.mono_set (H.sub _))
    (by rw [H.wide]; have := H.rq; omega)
  obtain ⟨t, tm, tk⟩ := top_sink (D := D) (h := h)
    (fun x xm y ym arc => hr x (AW xm) y (AW ym) arc) Ane
  obtain ⟨tWE, tkeep⟩ := mem_filter.mp tm
  obtain ⟨tW, tE⟩ := mem_sdiff.mp tWE
  obtain ⟨m, hm, wk⟩ := reach t tW tE
  have heads : outN D V t ⊆ (L k).erase z := by
    intro x xm
    have tx := (mem_outN.mp xm).2
    rcases mem_union.mp (tkeep xm) with xW | xN
    · exfalso
      by_cases xE : x ∈ E
      · exact closeE t m wk hm x xE tx
      · by_cases xt : outN D V x ⊆ L (k-1) ∪ L k
        · exact tk x (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xW, xE⟩, xt⟩) tx
        · exact H.noIntoTail q2 xW xt (mem_union_left _ tW) tx
    · refine mem_erase.mpr ⟨?_, xN⟩
      rintro rfl; exact tE (mem_filter.mpr ⟨tW, tx⟩)
  have := card_le_card heads
  rw [card_erase_of_mem zm] at this
  have := H.quota (k-1) (by omega) (by omega) t tW
  have := H.narrow
  omega

end WideH

/-- **Law S, first case (one wide layer of excess one, slack `≥ 2`).** Flat `L 1 … L (k-2)`,
`|L (k-1)| = r + 1`, `|L k| ≤ r`, `r + 2 ≤ q`, `3 ≤ k ≤ r`, BFS hypotheses (`WideH`): some
`z ∈ L k` has all heads in `L (k+1)`, so `r ≤ |L (k+1)|`. -/
theorem lawS_one {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : WideH D V L q r k u) (q2 : r + 2 ≤ q) (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  obtain ⟨z, zm, hz⟩ := cv_inner_core (D := D) (V := V) (q := q) (r := r) (P := L (k-1))
    (N := L k) (T := (L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k))
    (Top := L (k+1)) H.disj H.free (H.sub _) (H.sub _) H.r3 (by rw [H.wide]; omega)
    (by rw [H.wide]; omega) H.narrow (filter_subset _ _)
    (fun p pm _ => H.quota (k-1) (by omega) (by omega) p pm)
    (fun p pm pT => by
      by_contra hc
      exact pT (mem_filter.mpr ⟨pm, hc⟩))
    (fun x xm s sT arc => H.noIntoTail q2 (mem_filter.mp sT).1 (mem_filter.mp sT).2 xm arc)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.step k (by omega) le_rfl z zm y yo
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e] at yj; exact absurd yj (H.noRoot (by omega) le_rfl zm yo)
      by_cases jk : j ≤ k - 2
      · exact (H.noDeepN q2 zm yo e jk yj).elim
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e' | e' | e'
      · rw [e'] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e'] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e'] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quota k (by omega) le_rfl z zm).trans (card_le_card hz)⟩


/-! ## Law S, part 2: the layered far bound (claude, 30 Nov)

Fix a target `x ∈ L k` and a start `y` with no walk `y ⇝ x` of length `≤ β`. Let `Y ⊆ L (k-1)`
be closed (heads in `Y ∪ L k`). A vertex of `Y` reached early has many `Y`-vertices above it
(`far_base`); so a vertex of `L (k-2)` reached early has few heads in `L (k-1)` and many in its
own layer; and recursively down the flat forward-closed prefix (`far_level`). Three steps of
in-layer descent from `y` then overflow the layer of `y` (`far_contra`). -/

/-- If every vertex of a nonempty `S ⊆ X` has at least `m` vertices of `X` above it,
then `|S| + m ≤ |X|`. -/
theorem above_count {h : ℕ → ℕ} {X S : Finset ℕ} {m : ℕ} (SX : S ⊆ X) (ne : S.Nonempty)
    (hS : ∀ w ∈ S, m ≤ (above h X w).card) : S.card + m ≤ X.card := by
  classical
  obtain ⟨w0, w0S, hw0⟩ := exists_max_image S h ne
  have dj : Disjoint S (above h X w0) := by
    rw [disjoint_left]
    intro w wS wa
    have h1 := (mem_filter.mp wa).2
    have h2 := hw0 w wS
    omega
  have sub : S ∪ above h X w0 ⊆ X := union_subset SX (filter_subset _ _)
  have c := card_le_card sub
  rw [card_union_of_disjoint dj] at c
  have := hS w0 w0S
  omega

/-- **Base of the far bound.** `Y` closed (heads in `Y ∪ N`), out-degree `≥ r` on `Y`,
`|N| ≤ r`, `x ∈ N` not reached from `y` within `β`: a vertex of `Y` reached within `m < β`
has at least `β - m` vertices of `Y` above it. -/
theorem far_base {D : CH.Digraph} {V Y N : Finset ℕ} {r β y x : ℕ} {hY : ℕ → ℕ}
    (hr : ∀ a ∈ Y, ∀ b ∈ Y, D a b = true → hY a < hY b)
    (Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ N) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hN : N.card ≤ r) (xN : x ∈ N) (far : ¬ Near D V y β x) :
    ∀ c, ∀ w ∈ Y, ∀ m, Near D V y m w → m + c + 1 = β → c + 1 ≤ (above hY Y w).card := by
  classical
  have pos : ∀ w ∈ Y, ∀ m, Near D V y m w → m + 1 ≤ β → (outN D V w ∩ Y).Nonempty := by
    intro w wY m nw hm
    have nx : x ∉ outN D V w := fun hx => far ((nw.next hx).mono hm)
    have sp : outN D V w ⊆ (outN D V w ∩ Y) ∪ N.erase x := by
      intro z zm
      rcases mem_union.mp (Ycl w wY zm) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => nx (e ▸ zm), h⟩)
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V w ∩ Y) (N.erase x)
    have c3 := card_erase_of_mem xN
    have := qY w wY
    have := card_pos.mpr ⟨x, xN⟩
    exact card_pos.mp (by omega)
  intro c
  induction c with
  | zero =>
    intro w wY m nw hm
    have := Y_in_le hr (V := V) wY
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega
  | succ c ih =>
    intro w wY m nw hm
    obtain ⟨w', w'Y, nw', -, le⟩ := Y_descend hr wY nw (pos w wY m nw (by omega))
    have := ih w' w'Y (m+1) nw' (by omega)
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega


namespace WideH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **F1 inside the wide layer (slack `≥ 1`)**: no arc from `L (k-1)` into a tail. -/
theorem noIntoTailW (H : WideH D V L q r k u) {c x : ℕ} (cm : c ∈ L (k - 1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) (xW : x ∈ L (k - 1)) (arc : D x c = true) :
    False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have rq := H.rq
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have cV := H.sub _ cm
  have cw := (mem_outN.mp wo).2
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  obtain ⟨-, reach⟩ := H.rw_reach j1 jk wj {c} v'm (mem_singleton_self c) cm v'c (by
    intro v vm n hn wk e eE ve
    rw [mem_singleton.mp eE] at ve
    exact H.free c (n+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV ve)))
  have xc : x ≠ c := by
    rintro rfl; exact H.free x 1 le_rfl (by omega) (.step cV arc (.refl x))
  obtain ⟨m, hm, wk⟩ := reach x xW (by simpa using xc)
  exact H.free c (m+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV arc))

end WideH



/-! ## New: Item F — Generalized far bound and triangular descent -/

/-- **Generalized layered far bound (Item F).** Same as `claude_LawS2.far_level`, relaxing
`β ≤ r` to `β ≤ r + a + 2` so that larger slack budgets `β = q - 1` (up to `r + a + 2`)
are admissible and the `+ a` in `q = r + a` cancels `- a`. -/
theorem far_level_gen {D : CH.Digraph} {V Y : Finset ℕ} {L : ℕ → Finset ℕ} {r k a β y x : ℕ}
    {hY : ℕ → ℕ} (h : ℕ → ℕ → ℕ)
    (hr : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ u ∈ L ℓ, ∀ w ∈ L ℓ, D u w = true → h ℓ u < h ℓ w)
    (hrY : ∀ u ∈ Y, ∀ w ∈ Y, D u w = true → hY u < hY w)
    (size : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → (L ℓ).card = r)
    (quota : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, r ≤ (outN D V v).card)
    (keep : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ + 1))
    (YW : Y ⊆ L (k - 1)) (hW : (L (k - 1)).card = r + a) (Ybig : β ≤ Y.card + 1)
    (Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ L k) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) (k3 : 3 ≤ k)
    (βhi : β ≤ r + a + 2) :
    ∀ i ℓ, ℓ + i = k - 2 → 1 ≤ ℓ → ∀ v ∈ L ℓ, ∀ n, Near D V y n v →
      β - n - i - 1 - a ≤ (outN D V v ∩ L ℓ).card := by
  classical
  have base := far_base hrY Ycl qY hN xN far
  intro i
  induction i with
  | zero =>
    intro ℓ hl l1 v vm n nv
    have hl' : ℓ = k - 2 := by omega
    subst hl'
    by_cases hb : n + 2 ≤ β
    swap
    · omega
    set S := outN D V v ∩ Y with hS
    have Sbig : S.card + (β - n - 1) ≤ Y.card := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]; omega
      · refine above_count (h := hY) inter_subset_right ne ?_
        intro w wm
        have := base (β - n - 2) w (mem_inter.mp wm).2 (n+1) (nv.next (mem_inter.mp wm).1)
          (by omega)
        omega
    set F := (L (k-1)).filter (fun c => c ∉ Y) with hF
    have sp : outN D V v ⊆ (outN D V v ∩ L (k-2)) ∪ (S ∪ F) := by
      intro z zm
      have := keep (k-2) (by omega) le_rfl v vm zm
      rw [show k - 2 + 1 = k - 1 by omega] at this
      rcases mem_union.mp this with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · by_cases zY : z ∈ Y
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨zm, zY⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h1, zY⟩))
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ L (k-2)) (S ∪ F)
    have c3 := card_union_le S F
    have split : ((L (k-1)).filter (fun c => c ∈ Y)).card + F.card = (L (k-1)).card :=
      card_filter_add_card_filter_not _
    have fY : (L (k-1)).filter (fun c => c ∈ Y) = Y := by
      ext c; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨YW h, h⟩⟩
    rw [fY] at split
    have := quota (k-2) (by omega) le_rfl v vm
    omega
  | succ i ih =>
    intro ℓ hl l1 v vm n nv
    have hℓ1 : ℓ + 1 + i = k - 2 := by omega
    set S := outN D V v ∩ L (ℓ+1) with hS
    have hs1 := size (ℓ+1) (by omega) (by omega)
    have Sbig : S.card + (β - n - i - 2 - a) ≤ r := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]; omega
      · rw [← hs1]
        refine above_count (h := h (ℓ+1)) inter_subset_right ne ?_
        intro w wm
        have b := ih (ℓ+1) hℓ1 (by omega) w (mem_inter.mp wm).2 (n+1)
          (nv.next (mem_inter.mp wm).1)
        have := Y_in_le (hr (ℓ+1) (by omega) (by omega)) (V := V) (mem_inter.mp wm).2
        omega
    have sp : outN D V v ⊆ (outN D V v ∩ L ℓ) ∪ S := by
      intro z zm
      rcases mem_union.mp (keep ℓ l1 (by omega) v vm zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨zm, h1⟩)
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ L ℓ) S
    have := quota ℓ l1 (by omega) v vm
    omega

/-- **Triangular in-layer descent (Item F).** If every vertex `v ∈ X` reached from `y` within
`n` steps has at least `C - n` heads inside `X`, then climbing `t = C - m` steps along max-rank
in-layer heads consumes `t * (t + 1) / 2` vertices above `v`. -/
theorem tri_descent {D : CH.Digraph} {V X : Finset ℕ} {h : ℕ → ℕ} {y C : ℕ}
    (hr : ∀ a ∈ X, ∀ b ∈ X, D a b = true → h a < h b)
    (lv : ∀ v ∈ X, ∀ n, Near D V y n v → C - n ≤ (outN D V v ∩ X).card) :
    ∀ t m, m + t = C → ∀ v ∈ X, Near D V y m v → t * (t + 1) ≤ 2 * (above h X v).card := by
  intro t
  induction t with
  | zero => intros; simp
  | succ t ih =>
    intro m hm v vm nv
    have hv := lv v vm m nv
    have hpos : (outN D V v ∩ X).Nonempty := card_pos.mp (by omega)
    obtain ⟨v', v'm, nv', -, le⟩ := Y_descend hr vm nv hpos
    have ih' := ih (m + 1) (by omega) v' v'm nv'
    have hstep : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by ring
    omega

/-- **Far contradiction via triangular descent (Item F).** Replaces `r + 3 ≤ 3 * C` in
`claude_LawS2.far_contra` by `2 * r ≤ C * (C + 1)`, where `C = β - (k - 2 - j) - 1 - a`. -/
theorem far_contra_tri {D : CH.Digraph} {V Y : Finset ℕ} {L : ℕ → Finset ℕ} {r k a β y x j : ℕ}
    {hY : ℕ → ℕ} (h : ℕ → ℕ → ℕ)
    (hr : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ u ∈ L ℓ, ∀ w ∈ L ℓ, D u w = true → h ℓ u < h ℓ w)
    (hrY : ∀ u ∈ Y, ∀ w ∈ Y, D u w = true → hY u < hY w)
    (size : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → (L ℓ).card = r)
    (quota : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, r ≤ (outN D V v).card)
    (keep : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ + 1))
    (YW : Y ⊆ L (k - 1)) (hW : (L (k - 1)).card = r + a) (Ybig : β ≤ Y.card + 1)
    (Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ L k) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) (k3 : 3 ≤ k)
    (βhi : β ≤ r + a + 2) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (yj : y ∈ L j)
    (big : 2 * r ≤ (β - (k - 2 - j) - 1 - a) * (β - (k - 2 - j) - 1 - a + 1)) : False := by
  classical
  have lv := far_level_gen h hr hrY size quota keep YW hW Ybig Ycl qY hN xN far k3 βhi
    (k - 2 - j) j (by omega) j1
  have td := tri_descent (C := β - (k - 2 - j) - 1 - a) (hr j j1 jk) (fun v vm n nv => by
    have := lv v vm n nv
    omega) (β - (k - 2 - j) - 1 - a) 0 (by omega) y yj ⟨0, le_rfl, .refl y⟩
  have top := above_card_lt (h := h j) yj
  rw [size j j1 jk] at top
  omega

/-! ## New: Item B4 — At most two tails at `q ≥ r + 1` and full `(r^g, r+1, ≤ r)` Law S -/

namespace WideH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **At most two tails at `q ≥ r + 1` (Item B4).** Under `WideH` (`|L 1| = … = |L (k-2)| = r`,
`|L (k-1)| = r + 1`, `|L k| ≤ r`, `3 ≤ r`, `r + 1 ≤ q`, `3 ≤ k ≤ r`) with `2 * k ≤ q + 2` and
`k + r / 2 ≤ q`, at most two vertices of `L (k - 1)` have a head below `L (k - 1)`. -/
theorem tails_le_two (H : WideH D V L q r k u) (h2k : 2 * k ≤ q + 2) (hkr : k + r / 2 ≤ q) :
    ((L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k)).card ≤ 2 := by
  classical
  have r3 := H.r3; have rq := H.rq; have k3 := H.k3; have kr := H.kr
  have hP := H.size (k-2) (by omega) le_rfl
  have PV := H.sub (k-2)
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set PV) (by omega)
  have headW : ∀ s ∈ L (k-2), (∀ x ∈ L (k-2), ¬ D s x = true) → outN D V s ⊆ L (k-1) := by
    intro s sm sk x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact h1
  -- Closing a cycle from two distinct tails with fan sinks `s1, s2`
  have close_pair : ∀ {c1 c2 w1 w2 s1 s2 m1 m2 : ℕ},
      c1 ∈ L (k-1) → c2 ∈ L (k-1) → c1 ≠ c2 →
      w1 ∈ outN D V c1 → w2 ∈ outN D V c2 →
      Near D V w1 m1 s1 → Near D V w2 m2 s2 →
      D s1 c2 = true → D s2 c1 = true →
      m1 + m2 + 4 ≤ q → False := by
    intro c1 c2 w1 w2 s1 s2 m1 m2 c1m c2m ne w1o w2o ⟨n1, hn1, wk1⟩ ⟨n2, hn2, wk2⟩ a12 a21 hlen
    have W12 : Walk D V w1 w2 (n1 + 1 + 1) :=
      (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
    have W21 : Walk D V w2 c1 (n2 + 1) := wk2.snoc (H.sub _ c1m) a21
    exact H.free c1 (n1 + 1 + 1 + (n2 + 1) + 1) (by omega) (by omega)
      (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))
  -- Shallow tail (`w ∈ L (k-2)`): no vertex of `Rch(w)` points to `c`, and its sink fans to `L (k-1) \ {c}`
  have missS : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∀ v ∈ Rch D (L (k-2)) w, ¬ D v c = true := by
    intro c w cm wo wP v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wP vm
    exact H.free c (n + 1 + 1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono PV).snoc (H.sub _ cm) vc))
  have fanS : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∃ s ∈ L (k-2), Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧
        ∀ x ∈ L (k-1), x ≠ c → D s x = true := by
    intro c w cm wo wP
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink PV hr wP
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L (k-1)).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s (Rch_sub sm) sk xm⟩
      rintro rfl; exact missS cm wo wP s sm (mem_outN.mp xm).2
    have qs := H.quota (k-2) (by omega) (by omega) s (Rch_sub sm)
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wide]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  -- Two distinct shallow tails have disjoint `Rch` sets in `L (k-2)`
  have disjS : ∀ {c1 c2 w1 w2 : ℕ}, c1 ∈ L (k-1) → c2 ∈ L (k-1) → c1 ≠ c2 →
      w1 ∈ outN D V c1 → w1 ∈ L (k-2) → w2 ∈ outN D V c2 → w2 ∈ L (k-2) →
      Disjoint (Rch D (L (k-2)) w1) (Rch D (L (k-2)) w2) := by
    intro c1 c2 w1 w2 c1m c2m ne w1o w1P w2o w2P
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y
        (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σP := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L (k-1)).erase c1).erase c2 := by
      intro x xm
      have xW := headW σ σP (fun x xP arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xP arc, Rch_closed σ2 xP arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact missS c2m w2o w2P σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact missS c1m w1o w1P σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m, H.wide] at this
    have := H.quota (k-2) (by omega) (by omega) σ σP
    omega
  -- Deep tail (`w ∈ L j`, `1 ≤ j ≤ k - 3`): `rigid_reach` gives a full-fan sink within `k - 3` steps
  have fanD : ∀ {c w j : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → 1 ≤ j → j ≤ k - 3 → w ∈ L j →
      ∃ s ∈ L (k-2), Near D V w (k - 3) s ∧ ∀ x ∈ L (k-1), x ≠ c → D s x = true := by
    intro c w j cm wo j1 jk wj
    obtain ⟨v', v'm, v'c⟩ := H.predW c cm
    have v'far : ∀ n, n ≤ r - 1 → ¬ Walk D V w v' n := by
      intro n hn wk
      exact H.free c (n + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) v'c))
    have e1 : k - 1 - 1 = k - 2 := by omega
    have rr := rigid_reach (k := k-1) (j := j) L H.free H.sub (by omega) (by omega) (by omega)
      (by omega) (fun i a b => H.size i (by omega) (by omega))
      (fun i a b => H.quota i (by omega) (by omega))
      (fun i a b => H.keep i (by omega) (by omega)) wj (by rw [e1]; exact v'm)
      (fun ⟨n, hn, wk⟩ => v'far n hn wk)
    rw [e1] at rr
    have Ene : ((L (k-2)).erase v').Nonempty := by
      rw [← card_pos, card_erase_of_mem v'm, hP]; omega
    obtain ⟨s, sm, sk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) arc) Ene
    have sP : s ∈ L (k-2) := mem_of_mem_erase sm
    obtain ⟨n, hn, wk⟩ := rr s sP (ne_of_mem_erase sm)
    have sSink : ∀ x ∈ L (k-2), ¬ D s x = true := by
      intro x xm arc
      by_cases ex : x = v'
      · rw [ex] at arc; exact v'far (n + 1) (by omega) (wk.snoc (H.sub _ v'm) arc)
      · exact sk x (mem_erase.mpr ⟨ex, xm⟩) arc
    have s1 : outN D V s ⊆ (L (k-1)).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s sP sSink xm⟩
      rintro rfl
      exact H.free x (n + 1 + 1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) (mem_outN.mp xm).2))
    have qs := H.quota (k-2) (by omega) (by omega) s sP
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wide]; omega)
    refine ⟨s, sP, ⟨n, by omega, wk⟩, fun x xm xc => ?_⟩
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  -- Helper: two deep tails contradict `2 * k ≤ q + 2`
  have two_deep : ∀ {ca cb wa wb ja jb : ℕ},
      ca ∈ L (k-1) → cb ∈ L (k-1) → ca ≠ cb →
      wa ∈ outN D V ca → 1 ≤ ja → ja ≤ k - 3 → wa ∈ L ja →
      wb ∈ outN D V cb → 1 ≤ jb → jb ≤ k - 3 → wb ∈ L jb → False := by
    intro ca cb wa wb ja jb cam cbm ne wao ja1 jak waj wbo jb1 jbk wbj
    obtain ⟨sa, -, nsa, fa⟩ := fanD cam wao ja1 jak waj
    obtain ⟨sb, -, nsb, fb⟩ := fanD cbm wbo jb1 jbk wbj
    exact close_pair cam cbm ne wao wbo nsa nsb (fa cb cbm ne.symm) (fb ca cam ne) (by omega)
  -- Helper: one deep tail and two shallow tails contradict `k + r / 2 ≤ q`
  have one_deep_two_shallow : ∀ {ca cb cc wa wb wc ja : ℕ},
      ca ∈ L (k-1) → cb ∈ L (k-1) → cc ∈ L (k-1) → ca ≠ cb → ca ≠ cc → cb ≠ cc →
      wa ∈ outN D V ca → 1 ≤ ja → ja ≤ k - 3 → wa ∈ L ja →
      wb ∈ outN D V cb → wb ∈ L (k-2) →
      wc ∈ outN D V cc → wc ∈ L (k-2) → False := by
    intro ca cb cc wa wb wc ja cam cbm ccm nab nac nbc wao ja1 jak waj wbo wbP wco wcP
    obtain ⟨sa, -, nsa, fa⟩ := fanD cam wao ja1 jak waj
    have dj := disjS cbm ccm nbc wbo wbP wco wcP
    have sumR : (Rch D (L (k-2)) wb).card + (Rch D (L (k-2)) wc).card ≤ r := by
      rw [← card_union_of_disjoint dj, ← hP]
      exact card_le_card (union_subset Rch_sub Rch_sub)
    have pb := card_pos.mpr ⟨wb, Rch_self (D := D) wbP⟩
    have pc := card_pos.mpr ⟨wc, Rch_self (D := D) wcP⟩
    by_cases hle : (Rch D (L (k-2)) wb).card ≤ r / 2
    · obtain ⟨sb, -, nsb, fb⟩ := fanS cbm wbo wbP
      exact close_pair cam cbm nab wao wbo nsa nsb (fa cb cbm nab.symm) (fb ca cam nab) (by omega)
    · obtain ⟨sc, -, nsc, fc⟩ := fanS ccm wco wcP
      exact close_pair cam ccm nac wao wco nsa nsc (fa cc ccm nac.symm) (fc ca cam nac) (by omega)
  -- Now assume > 2 tails and derive contradiction
  by_contra hgt
  push Not at hgt
  obtain ⟨c1, m1, c2, m2, c3, m3, n12, n13, n23⟩ := two_lt_card.mp hgt
  obtain ⟨c1m, t1⟩ := mem_filter.mp m1
  obtain ⟨c2m, t2⟩ := mem_filter.mp m2
  obtain ⟨c3m, t3⟩ := mem_filter.mp m3
  obtain ⟨w1, w1o, j1, j1a, j1b, w1j⟩ := H.tail_head c1m t1
  obtain ⟨w2, w2o, j2, j2a, j2b, w2j⟩ := H.tail_head c2m t2
  obtain ⟨w3, w3o, j3, j3a, j3b, w3j⟩ := H.tail_head c3m t3
  by_cases d1 : j1 ≤ k - 3
  · by_cases d2 : j2 ≤ k - 3
    · exact two_deep c1m c2m n12 w1o j1a d1 w1j w2o j2a d2 w2j
    · by_cases d3 : j3 ≤ k - 3
      · exact two_deep c1m c3m n13 w1o j1a d1 w1j w3o j3a d3 w3j
      · have e2 : j2 = k - 2 := by omega
        have e3 : j3 = k - 2 := by omega
        rw [e2] at w2j; rw [e3] at w3j
        exact one_deep_two_shallow c1m c2m c3m n12 n13 n23 w1o j1a d1 w1j w2o w2j w3o w3j
  · have e1 : j1 = k - 2 := by omega
    rw [e1] at w1j
    by_cases d2 : j2 ≤ k - 3
    · by_cases d3 : j3 ≤ k - 3
      · exact two_deep c2m c3m n23 w2o j2a d2 w2j w3o j3a d3 w3j
      · have e3 : j3 = k - 2 := by omega
        rw [e3] at w3j
        exact one_deep_two_shallow c2m c1m c3m n12.symm n23 n13 w2o j2a d2 w2j w1o w1j w3o w3j
    · have e2 : j2 = k - 2 := by omega
      rw [e2] at w2j
      by_cases d3 : j3 ≤ k - 3
      · exact one_deep_two_shallow c3m c1m c2m n13.symm n23.symm n12 w3o j3a d3 w3j w1o w1j w2o w2j
      · have e3 : j3 = k - 2 := by omega
        rw [e3] at w3j
        -- All three shallow: pairwise disjoint `Rch` sets in `L (k-2)`
        have d12 := disjS c1m c2m n12 w1o w1j w2o w2j
        have d13 := disjS c1m c3m n13 w1o w1j w3o w3j
        have d23 := disjS c2m c3m n23 w2o w2j w3o w3j
        have sum3 : (Rch D (L (k-2)) w1).card + (Rch D (L (k-2)) w2).card +
            (Rch D (L (k-2)) w3).card ≤ r := by
          rw [← card_union_of_disjoint d12,
            ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩), ← hP]
          exact card_le_card (union_subset (union_subset Rch_sub Rch_sub) Rch_sub)
        have p1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1j⟩
        have p2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2j⟩
        have p3 := card_pos.mpr ⟨w3, Rch_self (D := D) w3j⟩
        obtain ⟨s1, -, ns1, f1⟩ := fanS c1m w1o w1j
        obtain ⟨s2, -, ns2, f2⟩ := fanS c2m w2o w2j
        exact close_pair c1m c2m n12 w1o w2o ns1 ns2 (f1 c2 c2m n12.symm) (f2 c1 c1m n12)
          (by omega)

end WideH

/-- **Law S at `(r^g, r + 1, ≤ r)` with triangular descent and NO tail-count hypothesis (Item B4 + F).**
Under `WideH` (`3 ≤ r`, `r + 1 ≤ q`, `3 ≤ k ≤ r`), `2 * k ≤ q + 2`, `k + r / 2 ≤ q`, and
`2 * r ≤ (r - k) * (r - k + 1)`: some `z ∈ L k` is clean (`outN D V z ⊆ L (k + 1)`), so
`r ≤ (L (k + 1)).card`. -/
theorem lawS_a1_tri {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : WideH D V L q r k u) (h2k : 2 * k ≤ q + 2) (hkr : k + r / 2 ≤ q)
    (htri : 2 * r ≤ (r - k) * (r - k + 1)) (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have rq := H.rq
  have tails := H.tails_le_two h2k hkr
  set Y := (L (k-1)).filter (fun c => outN D V c ⊆ L (k-1) ∪ L k) with hYdef
  have split : Y.card + ((L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k)).card
      = (L (k-1)).card := card_filter_add_card_filter_not _
  rw [H.wide] at split
  have YW : Y ⊆ L (k-1) := filter_subset _ _
  have Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ L k := by
    intro v vY z zm
    obtain ⟨vW, vk⟩ := mem_filter.mp vY
    rcases mem_union.mp (vk zm) with h1 | h1
    · refine mem_union_left _ (mem_filter.mpr ⟨h1, ?_⟩)
      by_contra hc
      exact H.noIntoTailW h1 hc vW (mem_outN.mp zm).2
    · exact mem_union_right _ h1
  have qY : ∀ v ∈ Y, r ≤ (outN D V v).card :=
    fun v vY => H.quota (k-1) (by omega) (by omega) v (YW vY)
  obtain ⟨hY, hrY⟩ := exists_rank (D := D) Y (H.free.mono_set (YW.trans (H.sub _)))
    (by have := card_le_card YW; rw [H.wide] at this; omega)
  have ranks : ∀ ℓ, ∃ g : ℕ → ℕ, 1 ≤ ℓ → ℓ ≤ k - 2 →
      ∀ a ∈ L ℓ, ∀ b ∈ L ℓ, D a b = true → g a < g b := by
    intro ℓ
    by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ k - 2
    · obtain ⟨g, hg⟩ := exists_rank (D := D) (L ℓ) (H.free.mono_set (H.sub _))
        (by rw [H.size ℓ hl.1 hl.2]; omega)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨id, fun a b => absurd ⟨a, b⟩ hl⟩
  choose h hh using ranks
  have size : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → (L ℓ).card = r := H.size
  have quota : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → ∀ v ∈ L ℓ, r ≤ (outN D V v).card :=
    fun ℓ a b => H.quota ℓ a (by omega)
  have keep := H.keep
  have hN := H.narrow
  have tri_mono : ∀ c, r - k ≤ c → 2 * r ≤ c * (c + 1) := by
    intro c hc
    have h1 : (r - k) * (r - k + 1) ≤ c * (c + 1) :=
      Nat.mul_le_mul hc (by omega)
    omega
  -- F2: no deep head from L k
  have F2 : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j ≤ k - 2 → y ∈ L j → False := by
    intro z zm y yo j j1 jk yj
    have far : ¬ Near D V y r z := by
      rintro ⟨m, hm, wk⟩
      exact H.free z (m+1) (by omega) (by omega)
        (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk)
    exact far_contra_tri (a := 1) (β := r) h hh hrY size quota keep YW H.wide (by omega) Ycl qY hN
      zm far k3 (by omega) j1 jk yj (tri_mono _ (by omega))
  -- F1 for vertices of L k
  have F1N : ∀ x ∈ L k, ∀ c ∈ L (k-1), ¬ outN D V c ⊆ L (k-1) ∪ L k → D x c = true → False := by
    intro x xm c cm ct arc
    obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
    have far : ¬ Near D V w (r-1) x := by
      rintro ⟨m, hm, wk⟩
      exact H.free c (m+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) arc))
    exact far_contra_tri (a := 1) (β := r - 1) h hh hrY size quota keep YW H.wide (by omega) Ycl qY
      hN xm far k3 (by omega) j1 jk wj (tri_mono _ (by omega))
  obtain ⟨z, zm, hz⟩ := cv_inner_core (D := D) (V := V) (q := q) (r := r) (P := L (k-1))
    (N := L k) (T := (L (k-1)).filter (fun c => ¬ outN D V c ⊆ L (k-1) ∪ L k))
    (Top := L (k+1)) H.disj H.free (H.sub _) (H.sub _) H.r3 (by rw [H.wide]; omega)
    (by rw [H.wide]; omega) H.narrow (filter_subset _ _)
    (fun p pm _ => H.quota (k-1) (by omega) (by omega) p pm)
    (fun p pm pT => by
      by_contra hc
      exact pT (mem_filter.mpr ⟨pm, hc⟩))
    (fun x xm s sT arc => by
      rcases mem_union.mp xm with xW | xN
      · exact H.noIntoTailW (mem_filter.mp sT).1 (mem_filter.mp sT).2 xW arc
      · exact F1N x xN s (mem_filter.mp sT).1 (mem_filter.mp sT).2 arc)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.step k (by omega) le_rfl z zm y yo
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e] at yj; exact absurd yj (H.noRoot (by omega) le_rfl zm yo)
      by_cases jk : j ≤ k - 2
      · exact (F2 z zm y yo j e jk yj).elim
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e' | e' | e'
      · rw [e'] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e'] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e'] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quota k (by omega) le_rfl z zm).trans (card_le_card hz)⟩

/-- **Complete Item B4 closure:** For ALL `3 ≤ r`, ALL `r + 1 ≤ q`, and ALL `3 ≤ k` in the full
H3 depth range `k + 1 ≤ q - q / 2`, the profile `(r^g, r + 1, ≤ r)` has a clean vertex
`z ∈ L k` (`outN D V z ⊆ L (k + 1)`), hence `r ≤ (L (k + 1)).card`.
Zero tail-count or extra range hypotheses! -/
theorem lawS_b4_complete {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : WideH D V L q r k u) (mid : k + 1 ≤ q - q / 2) (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) ∧ r ≤ (L (k+1)).card := by
  have r3 := H.r3; have rq := H.rq; have k3 := H.k3
  by_cases q2 : r + 2 ≤ q
  · exact lawS_one H q2 ne
  · have hq : q = r + 1 := by omega
    -- From `3 ≤ k` and `k + 1 ≤ (r+1) - (r+1)/2`, we get `6 ≤ r` and `2 * k ≤ r`,
    -- hence `2 * (r - k) ≥ r`, so `(r - k) * (r - k + 1) ≥ 2 * r`.
    have hr6 : 6 ≤ r := by omega
    have h2kr : 2 * k ≤ r := by omega
    have htri : 2 * r ≤ (r - k) * (r - k + 1) := by
      set c := r - k
      have hc : r ≤ 2 * c := by omega
      by_cases hc4 : 4 ≤ c
      · nlinarith
      · have hc3 : c = 3 := by omega
        have hr6' : r = 6 := by omega
        rw [hc3, hr6']
    exact lawS_a1_tri H (by omega) (by omega) htri ne

#print axioms far_level_gen
#print axioms tri_descent
#print axioms far_contra_tri
#print axioms WideH.tails_le_two
#print axioms lawS_a1_tri
#print axioms lawS_b4_complete

end LeanCH.BR.ExtLawSB4
