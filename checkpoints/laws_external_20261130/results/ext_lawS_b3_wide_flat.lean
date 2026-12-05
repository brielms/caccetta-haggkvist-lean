import checkpoints.shen_extension.EqualLayerTransit

/-!
# Law S for a Wide Layer Followed by Flat Layers `(r^g, r+1, r^h, ≤ r)` at `q ≥ r + 2`,
# Plus Non-Flat No-`keep` BFS Instances of `uniform_cv_step`
## (Brief 2, Deliverables C and §2c)

Generic in `q`, `r`, `m`, `k`, `D`, `V`, `L`. No fixed numeric cells, no `sorry`, no `native_decide`,
no `keep` hypothesis anywhere. Self-contained (imports only `checkpoints.shen_extension.EqualLayerTransit`).

## Main results

1. **Brief 2 §2c (`lawS_b4_via_uniform`):**
   A genuine **non-flat, no-`keep` BFS instance** of `uniform_cv_step`: given only raw BFS
   hypotheses `WideH` (`|L 1| = … = |L (k-2)| = r`, `|L (k-1)| = r + 1`, `|L k| ≤ r`, `r + 1 ≤ q`,
   `k + 1 ≤ q - q / 2`), constructs the tail-closure cores `Y ℓ` directly from BFS facts
   (`Y (k-1) = L (k-1) \ T_{k-1}`, nonzero `suffixExcess = 1`) and reproduces `lawS_b4_complete`
   directly through `uniform_cv_step`.

2. **Brief 2 Item C (`WideFlatH.flat_above_wide_notail`, `lawS_b3_via_uniform`, `b3_wide_flat_no_dip`):**
   - For `(r^g, r + 1, r^h, ≤ r)` at `q ≥ r + 2` (`m < k < q`, `m + 1 ≤ r`, `2 * r ≤ (r - k + 1) * (r - k + 2)`),
     proves **Core-Floor Preservation** for arbitrarily many flat layers `L (m+1) … L (k-1)` above
     the wide layer `L m`: every flat layer `L i` (`m < i < k`) is **completely tail-free**
     (`outN D V v ⊆ L i ∪ L (i + 1)`).
   - Proof combines our arbitrary-width `far_contra_arbitrary` (for deep heads) with a 10-line
     `Rch_sink` argument inside `Y (i - 1)` (`|Y (i - 1)| ≤ r + 1 ≤ q - 1`) for 1-step back arcs.
   - Discharges `uniform_cv_step` with non-flat core `Y m = L m \ T_m` (`suffixExcess = 1` below `m`,
     `0` at/above `m`), giving `∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card`
     (`lawS_b3_via_uniform`) and climb-ready `b3_wide_flat_no_dip` — directly killing the Brief 2 §1
     survivors `[10, 11, 10, 10, 10 | ≤ 9]` at `(14, 10)` and `[12, 13, 12, 12, 12 | ≤ 11]` at `(16, 12)`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ExtLawSB3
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


/-- Same as `cv_inner_core`, but `noT` is only needed for `x ∈ (P \ T) ∪ N` (so arcs inside `T`
are allowed — essential for `a ≥ 2`, where a wide-layer vertex can point to a tail). -/
theorem cv_inner_core_closed {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} {P N T Top : Finset ℕ}
    (disj : Disjoint P N) (free : QFree D V q) (PV : P ⊆ V) (NV : N ⊆ V) (r3 : 3 ≤ r)
    (hPr : r ≤ P.card) (hPq : P.card ≤ q) (hN : N.card ≤ r) (TP : T ⊆ P)
    (quotaP : ∀ p ∈ P, p ∉ T → r ≤ (outN D V p).card)
    (keepP : ∀ p ∈ P, p ∉ T → outN D V p ⊆ P ∪ N)
    (noT : ∀ x ∈ (P \ T) ∪ N, ∀ s ∈ T, ¬ D x s = true)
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
    have inW : ∀ x ∈ A ∪ N, ∀ y ∈ outN D V x, y ∈ P ∪ N → y ∈ A ∪ N := by
      intro x xm y ym yW
      rcases mem_union.mp yW with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun yT => noT x xm y yT (mem_outN.mp ym).2⟩)
      · exact mem_union_right _ h
    refine lc_short (q := q) (r := r) AN (free.mono_set AW) (by omega) (by omega)
      (hN.trans (hPr.trans hPq)) ?_ (by obtain ⟨z, zm⟩ := ne; exact ⟨z, mem_union_right _ zm⟩) ?_ ?_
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
      exact mem_outN.mpr ⟨inW a (mem_union_left _ am) y ym (keepP a aP aT ym),
        (mem_outN.mp ym).2⟩
    · intro z zm
      obtain ⟨y, ym, yW⟩ := Nhead z zm
      exact ⟨y, mem_outN.mpr ⟨inW z (mem_union_right _ zm) y ym yW, (mem_outN.mp ym).2⟩⟩



/-! ## Arbitrary-width suffix excess (in `ℤ`, allowing wide and narrow layers) -/

/-- Cumulative excess strictly between layer `ℓ` and layer `k`, i.e., `E_{k-1} - E_ℓ`.
Wide layers contribute positively; narrow layers (`|L m| < r`) contribute negatively and
*strengthen* the far-bound below them. -/
def suffixExcess (L : ℕ → Finset ℕ) (r ℓ k : ℕ) : ℤ :=
  ∑ m ∈ Icc (ℓ + 1) (k - 1), (((L m).card : ℤ) - (r : ℤ))

theorem suffixExcess_self (L : ℕ → Finset ℕ) (r k : ℕ) (_hk : 1 ≤ k) :
    suffixExcess L r (k - 1) k = 0 := by
  unfold suffixExcess
  have : Icc (k - 1 + 1) (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [this, Finset.sum_empty]

theorem suffixExcess_step (L : ℕ → Finset ℕ) (r ℓ k : ℕ) (hℓ : ℓ + 1 ≤ k - 1) :
    suffixExcess L r ℓ k = (((L (ℓ + 1)).card : ℤ) - (r : ℤ)) + suffixExcess L r (ℓ + 1) k := by
  unfold suffixExcess
  have hmem : ℓ + 1 ∈ Icc (ℓ + 1) (k - 1) := mem_Icc.mpr ⟨le_rfl, hℓ⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  have her : (Icc (ℓ + 1) (k - 1)).erase (ℓ + 1) = Icc (ℓ + 1 + 1) (k - 1) := by
    ext x
    simp only [mem_erase, mem_Icc]
    omega
  rw [her]

/-! ## Arbitrary-width layered far bound (Deliverable A, core engine) -/

/-- **Arbitrary-width layered far bound (`far_level_arbitrary`).**
No flatness assumption and no `keep` assumption on the prefix! Each layer `L ℓ` (`j ≤ ℓ ≤ k - 1`)
only supplies an acyclic closed core `Y ℓ ⊆ L ℓ` (`outN(v) ⊆ Y ℓ ∪ L (ℓ+1)`, out-degree `≥ r`
on `Y ℓ`) satisfying the Core-Floor condition. The tail complements `L m \ Y m` cancel identically
at every layer, leaving only `suffixExcess L r ℓ k = E_{k-1} - E_ℓ`. -/
theorem far_level_arbitrary {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ}
    {r k β y x j : ℕ} (h : ℕ → ℕ → ℕ)
    (jk : j + 1 ≤ k)
    (hr : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ u ∈ Y ℓ, ∀ w ∈ Y ℓ, D u w = true → h ℓ u < h ℓ w)
    (YL : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ)
    (Ycl : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1))
    (qY : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, r ≤ (outN D V v).card)
    (coreFloor : ∀ m, j < m → m ≤ k - 1 →
      (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Y m).card : ℤ))
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) :
    ∀ i ℓ, ℓ + i = k - 1 → j ≤ ℓ → ∀ v ∈ Y ℓ, ∀ n, Near D V y n v →
      ((β : ℤ) - (n : ℤ) - (i : ℤ) - suffixExcess L r ℓ k ≤ ((above (h ℓ) (Y ℓ) v).card : ℤ)) ∧
      (1 ≤ i → (β : ℤ) - (n : ℤ) - (i : ℤ) - suffixExcess L r ℓ k ≤ ((outN D V v ∩ Y ℓ).card : ℤ)) := by
  classical
  have k1 : 1 ≤ k := by omega
  have base := far_base (hr (k - 1) (by omega) le_rfl)
    (by
      intro v hv
      have := Ycl (k - 1) (by omega) le_rfl v hv
      rwa [show k - 1 + 1 = k by omega] at this)
    (qY (k - 1) (by omega) le_rfl) hN xN far
  intro i
  induction i with
  | zero =>
    intro ℓ hℓ hj v vm n nv
    have eℓ : ℓ = k - 1 := by omega
    subst eℓ
    refine ⟨?_, fun h1 => by omega⟩
    rw [suffixExcess_self L r k k1]
    by_cases hn : n + 1 ≤ β
    · have hb := base (β - n - 1) v vm n nv (by omega)
      omega
    · omega
  | succ i ih =>
    intro ℓ hℓ hj v vm n nv
    have hℓ1 : ℓ + 1 + i = k - 1 := by omega
    have hℓlt : ℓ + 1 ≤ k - 1 := by omega
    have hse := suffixExcess_step L r ℓ k hℓlt
    set S := outN D V v ∩ Y (ℓ + 1) with hS
    set F := L (ℓ + 1) \ Y (ℓ + 1) with hF
    -- Bound on `S` from IH at `ℓ + 1` (using `above_count` if `S` nonempty, `coreFloor` if empty)
    have Sbig : (S.card : ℤ) + ((β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k) ≤
        ((Y (ℓ + 1)).card : ℤ) := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]
        have hcf := coreFloor (ℓ + 1) (by omega) hℓlt
        have hkm : (k - (ℓ + 1) : ℕ) = i + 1 := by omega
        rw [hkm] at hcf
        omega
      · by_cases hpos : 0 ≤ (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k
        · set M : ℕ := ((β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k).toNat
          have hMz : (M : ℤ) = (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k :=
            Int.toNat_of_nonneg hpos
          have hac : S.card + M ≤ (Y (ℓ + 1)).card := by
            refine above_count (h := h (ℓ + 1)) inter_subset_right ne ?_
            intro w wm
            have hw := (ih (ℓ + 1) hℓ1 (by omega) w (mem_inter.mp wm).2 (n + 1)
              (nv.next (mem_inter.mp wm).1)).1
            omega
          omega
        · have hle : S.card ≤ (Y (ℓ + 1)).card := card_le_card (inter_subset_right : S ⊆ Y (ℓ + 1))
          omega
    -- Partition `outN D V v ⊆ (outN D V v ∩ Y ℓ) ∪ (S ∪ F)`; note `|Y (ℓ+1)| + |F| = |L (ℓ+1)|`
    have sp : outN D V v ⊆ (outN D V v ∩ Y ℓ) ∪ (S ∪ F) := by
      intro z zm
      rcases mem_union.mp (Ycl ℓ hj (by omega) v vm zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · by_cases zY : z ∈ Y (ℓ + 1)
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨zm, zY⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h1, zY⟩))
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ Y ℓ) (S ∪ F)
    have c3 := card_union_le S F
    have hsplit : F.card + (Y (ℓ + 1)).card = (L (ℓ + 1)).card :=
      card_sdiff_add_card_eq_card (YL (ℓ + 1) (by omega) hℓlt)
    have hq := qY ℓ hj (by omega) v vm
    have hin : (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r ℓ k ≤
        ((outN D V v ∩ Y ℓ).card : ℤ) := by
      omega
    have hab := Y_in_le (hr ℓ hj (by omega)) (V := V) vm
    exact ⟨by omega, fun _ => hin⟩

/-- **Arbitrary-width far contradiction via triangular descent (`far_contra_arbitrary`).**
If `y ∈ Y j` (`j ≤ k - 2`) cannot reach `x ∈ L k` within `β` steps, and
`C ≤ β - (k - 1 - j) - suffixExcess L r j k` satisfies `2 * |Y j| ≤ C * (C + 1)`, contradiction! -/
theorem far_contra_arbitrary {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ}
    {r k β y x j C : ℕ} (h : ℕ → ℕ → ℕ)
    (jk : j + 2 ≤ k)
    (hr : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ u ∈ Y ℓ, ∀ w ∈ Y ℓ, D u w = true → h ℓ u < h ℓ w)
    (YL : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ)
    (Ycl : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1))
    (qY : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, r ≤ (outN D V v).card)
    (coreFloor : ∀ m, j < m → m ≤ k - 1 →
      (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Y m).card : ℤ))
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) (yj : y ∈ Y j)
    (hC : (C : ℤ) ≤ (β : ℤ) - ((k - 1 - j : ℕ) : ℤ) - suffixExcess L r j k)
    (big : 2 * (Y j).card ≤ C * (C + 1)) : False := by
  classical
  have lv := far_level_arbitrary h (by omega) hr YL Ycl qY coreFloor hN xN far
    (k - 1 - j) j (by omega) le_rfl
  have td := tri_descent (C := C) (hr j le_rfl (by omega)) (fun v vm n nv => by
    have hlv := (lv v vm n nv).2 (by omega)
    omega) C 0 (by omega) y yj ⟨0, le_rfl, .refl y⟩
  have top := above_card_lt (h := h j) yj
  omega

/-! ## Packaged Uniform Inductive Step (`ClosedCorePrefix` + `uniform_cv_step`) -/

/-- **Closed-core prefix invariant (Deliverable A):** captures the exact structural invariant on
layers `L 1 … L (k-1)` needed to fire `far_contra_arbitrary` and `cv_inner_core_closed` at `L k`. -/
structure ClosedCorePrefix (D : CH.Digraph) (V : Finset ℕ) (L Y : ℕ → Finset ℕ)
    (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r ≤ q
  k2 : 2 ≤ k
  kq : k < q
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  topPrevLo : r ≤ (L (k - 1)).card
  topPrevHi : (L (k - 1)).card ≤ q
  narrow : (L k).card ≤ r
  disj : Disjoint (L (k - 1)) (L k)
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  YL : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ
  Ysmall : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (Y ℓ).card ≤ q
  Ycl : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1)

/-- **Uniform Clean-Vertex Inductive Step (Deliverable A).**
Given ANY arbitrary-width `ClosedCorePrefix` `L 1 … L k` (wide, flat, or narrow layers!) such that:
- `escapeDeep`: every deep head `y ∈ L j` (`1 ≤ j ≤ k - 2`) of `z ∈ L k` escapes in `d` steps to
  some `y' ∈ Y j'` (`1 ≤ j' ≤ k - 2`) with budget `β = q - 1 - d` satisfying Core-Floor and
  triangular descent `2 * |Y j'| ≤ C * (C + 1)`, and
- `escapeTail`: every vertex `s ∈ L (k-1) \ Y (k-1)` hit from `x ∈ L k` escapes in `d` steps to
  some `y' ∈ Y j'` (`1 ≤ j' ≤ k - 2`) with budget `β = q - 1 - d` satisfying Core-Floor and
  triangular descent `2 * |Y j'| ≤ C * (C + 1)`,
then **`L k` has a clean vertex `z ∈ L k` with `outN D V z ⊆ L (k + 1)` and `r ≤ |L (k + 1)|`**! -/
theorem uniform_cv_step {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : ClosedCorePrefix D V L Y q r k u) (ne : (L k).Nonempty)
    (escapeDeep : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j ≤ k - 2 → y ∈ L j →
      ∃ (j' y' d β C : ℕ), 1 ≤ j' ∧ j' ≤ k - 2 ∧ y' ∈ Y j' ∧ Walk D V z y' d ∧ 1 ≤ d ∧ d + β ≤ q ∧
        (∀ m, j' < m → m ≤ k - 1 →
          (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Y m).card : ℤ)) ∧
        (C : ℤ) ≤ (β : ℤ) - ((k - 1 - j' : ℕ) : ℤ) - suffixExcess L r j' k ∧
        2 * (Y j').card ≤ C * (C + 1))
    (escapeTail : ∀ x ∈ L k, ∀ s ∈ L (k - 1) \ Y (k - 1), D x s = true →
      ∃ (j' y' d β C : ℕ), 1 ≤ j' ∧ j' ≤ k - 2 ∧ y' ∈ Y j' ∧ Walk D V x y' d ∧ 1 ≤ d ∧ d + β ≤ q ∧
        (∀ m, j' < m → m ≤ k - 1 →
          (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Y m).card : ℤ)) ∧
        (C : ℤ) ≤ (β : ℤ) - ((k - 1 - j' : ℕ) : ℤ) - suffixExcess L r j' k ∧
        2 * (Y j').card ≤ C * (C + 1)) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have k2 := H.k2; have kq := H.kq
  -- Acyclic ranks on every core `Y ℓ`
  have ranks : ∀ ℓ, ∃ g : ℕ → ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ a ∈ Y ℓ, ∀ b ∈ Y ℓ, D a b = true → g a < g b := by
    intro ℓ
    by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ k - 1
    · obtain ⟨g, hg⟩ := exists_rank (D := D) (Y ℓ)
        (H.free.mono_set ((H.YL ℓ hl.1 hl.2).trans (H.sub ℓ))) (H.Ysmall ℓ hl.1 hl.2)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨id, fun a b => absurd ⟨a, b⟩ hl⟩
  choose h hh using ranks
  have noRoot : ∀ z ∈ L k, ∀ y ∈ outN D V z, y ∉ L 0 := by
    intro z zm y yo y0
    have e := walk_zero (H.depth 0 (by omega) y y0)
    have wk := H.depth k le_rfl z zm
    rw [e] at wk
    exact H.free y (k + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)
  have kill_escape : ∀ x ∈ L k, ∀ (j' y' d β C : ℕ), 1 ≤ j' → j' ≤ k - 2 → y' ∈ Y j' →
      Walk D V x y' d → 1 ≤ d → d + β ≤ q →
      (∀ m, j' < m → m ≤ k - 1 →
        (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Y m).card : ℤ)) →
      (C : ℤ) ≤ (β : ℤ) - ((k - 1 - j' : ℕ) : ℤ) - suffixExcess L r j' k →
      2 * (Y j').card ≤ C * (C + 1) → False := by
    intro x xm j' y' d β C j1 jk y'm wk d1 dq hcf hC hbig
    have far : ¬ Near D V y' β x := by
      rintro ⟨m, hm, wk2⟩
      exact H.free x (d + m) (by omega) (by omega) (wk.append wk2)
    exact far_contra_arbitrary h (by omega)
      (fun ℓ a b => hh ℓ (by omega) b)
      (fun ℓ a b => H.YL ℓ (by omega) b)
      (fun ℓ a b => H.Ycl ℓ (by omega) b)
      (fun ℓ a b v hv => H.quota ℓ (by omega) (by omega) v (H.YL ℓ (by omega) b hv))
      hcf H.narrow xm far y'm hC hbig
  set Tset := L (k - 1) \ Y (k - 1) with hTdef
  have TW : Tset ⊆ L (k - 1) := sdiff_subset
  have hYeq : L (k - 1) \ Tset = Y (k - 1) :=
    Finset.sdiff_sdiff_eq_self (H.YL (k - 1) (by omega) le_rfl)
  obtain ⟨z, zm, hz⟩ := cv_inner_core_closed (D := D) (V := V) (q := q) (r := r)
    (P := L (k - 1)) (N := L k) (T := Tset) (Top := L (k + 1))
    H.disj H.free (H.sub _) (H.sub _) H.r3 H.topPrevLo H.topPrevHi H.narrow TW
    (fun p pm _ => H.quota (k - 1) (by omega) (by omega) p pm)
    (fun p pm pT => by
      have pY : p ∈ Y (k - 1) := by
        rw [← hYeq]; exact mem_sdiff.mpr ⟨pm, pT⟩
      have hcl := H.Ycl (k - 1) (by omega) le_rfl p pY
      rw [show k - 1 + 1 = k by omega] at hcl
      exact hcl.trans (Finset.union_subset_union_left (H.YL (k - 1) (by omega) le_rfl)))
    (fun x xm s sT arc => by
      rcases mem_union.mp xm with xY | xN
      · rw [hYeq] at xY
        have hcl := H.Ycl (k - 1) (by omega) le_rfl x xY
          (mem_outN.mpr ⟨H.sub (k - 1) (TW sT), arc⟩)
        rw [show k - 1 + 1 = k by omega] at hcl
        rcases mem_union.mp hcl with sY | sN
        · exact (mem_sdiff.mp sT).2 sY
        · exact (disjoint_left.mp H.disj (TW sT)) sN
      · obtain ⟨j', y', d, β, C, j1, jk, y'm, wk, d1, dq, hcf, hC, hbig⟩ := escapeTail x xN s sT arc
        exact kill_escape x xN j' y' d β C j1 jk y'm wk d1 dq hcf hC hbig)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.step k (by omega) le_rfl z zm y yo
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · exact absurd yj (noRoot z zm y yo)
      by_cases jk : j ≤ k - 2
      · obtain ⟨j', y', d, β, C, j1, jk', y'm, wk, d1, dq, hcf, hC, hbig⟩ :=
          escapeDeep z zm y yo j jpos jk yj
        exact (kill_escape z zm j' y' d β C j1 jk' y'm wk d1 dq hcf hC hbig).elim
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with e | e | e
      · rw [e] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quota k (by omega) le_rfl z zm).trans (card_le_card hz)⟩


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



/-! ## Deliverable §2c: Non-flat, no-`keep` BFS instance of `uniform_cv_step` reproducing `lawS_b4_complete` -/

/-- **Non-flat, no-`keep` BFS instance of `uniform_cv_step` (Brief 2 §2c).**
Builds the tail-closure cores `Y ℓ` purely from the raw BFS hypotheses `WideH` (no `keep`!),
with `Y (k - 1) ⊊ L (k - 1)` when tails exist and nonzero `suffixExcess = 1`, and reproduces
`lawS_b4_complete` through `uniform_cv_step`. -/
theorem lawS_b4_via_uniform {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : WideH D V L q r k u) (mid : k + 1 ≤ q - q / 2) (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have r3 := H.r3; have rq := H.rq; have k3 := H.k3; have kr := H.kr
  by_cases q2 : r + 2 ≤ q
  · exact lawS_one H q2 ne
  · have hq : q = r + 1 := by omega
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
    have htails := H.tails_le_two (by omega) (by omega)
    set Tset := (L (k - 1)).filter (fun c => ¬ outN D V c ⊆ L (k - 1) ∪ L k) with hTdef
    set Ytop := (L (k - 1)).filter (fun c => outN D V c ⊆ L (k - 1) ∪ L k) with hYtopdef
    have hsplit : Ytop.card + Tset.card = r + 1 := by
      rw [hYtopdef, hTdef, card_filter_add_card_filter_not, H.wide]
    have hYtop_ge : r - 1 ≤ Ytop.card := by omega
    let Y : ℕ → Finset ℕ := fun ℓ => if ℓ = k - 1 then Ytop else L ℓ
    have hYtop_cl : ∀ v ∈ Ytop, outN D V v ⊆ Ytop ∪ L k := by
      intro v vY z zm
      obtain ⟨vW, vk⟩ := mem_filter.mp vY
      rcases mem_union.mp (vk zm) with h1 | h1
      · refine mem_union_left _ (mem_filter.mpr ⟨h1, ?_⟩)
        by_contra hc
        exact H.noIntoTailW h1 hc vW (mem_outN.mp zm).2
      · exact mem_union_right _ h1
    have hCC : ClosedCorePrefix D V L Y q r k u := by
      refine ⟨H.free, H.sub, H.r3, by omega, by omega, by omega, H.depth,
        by rw [H.wide]; omega, by rw [H.wide]; omega, H.narrow, H.disj, H.quota, H.step,
        ?_, ?_, ?_⟩
      · intro ℓ _ hℓ
        dsimp only [Y]; split_ifs with e
        · subst e; rw [hYtopdef]; exact filter_subset _ _
        · exact subset_refl _
      · intro ℓ h1 hℓ
        dsimp only [Y]; split_ifs with e
        · rw [hYtopdef]; exact (card_le_card (filter_subset _ _)).trans (by rw [H.wide]; omega)
        · rw [H.size ℓ h1 (by omega)]; omega
      · intro ℓ h1 hℓ v hv
        dsimp only [Y] at hv ⊢
        split_ifs at hv ⊢ with e
        · subst e
          have := hYtop_cl v hv
          rwa [show k - 1 + 1 = k by omega]
        · exact H.keep ℓ h1 (by omega) v hv
    have hse_top : suffixExcess L r (k - 1) k = 0 := suffixExcess_self L r k (by omega)
    have hse_below : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 2 → suffixExcess L r ℓ k = 1 := by
      intro ℓ h1 hℓ
      unfold suffixExcess
      have hmem : k - 1 ∈ Icc (ℓ + 1) (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem, H.wide]
      have hrest : ∑ m ∈ (Icc (ℓ + 1) (k - 1)).erase (k - 1), (((L m).card : ℤ) - (r : ℤ)) = 0 :=
        Finset.sum_eq_zero (fun m hm => by
          obtain ⟨hne, hm'⟩ := mem_erase.mp hm
          obtain ⟨ha, hb⟩ := mem_Icc.mp hm'
          rw [H.size m (by omega) (by omega)]; simp)
      rw [hrest]; omega
    have hTdiff : L (k - 1) \ Y (k - 1) = Tset := by
      ext c
      simp only [Y, ↓reduceIte, mem_sdiff, hYtopdef, hTdef, mem_filter]
      tauto
    have tri_mono : ∀ c, r - k ≤ c → 2 * r ≤ c * (c + 1) := fun c hc =>
      htri.trans (Nat.mul_le_mul hc (by omega))
    refine uniform_cv_step hCC ne ?_ ?_
    · -- escapeDeep: `z ∈ L k → y ∈ L j` (`1 ≤ j ≤ k - 2`), `d = 1`, `β = r`
      intro z zm y yo j j1 jk yj
      refine ⟨j, y, 1, r, r - k + 1, j1, jk, by simp [Y, show j ≠ k - 1 by omega, yj],
        .step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.refl y), le_rfl, by omega, ?_, ?_, ?_⟩
      · intro m jm mk
        by_cases em : m = k - 1
        · subst em; rw [hse_top]; simp only [Y, ↓reduceIte]; omega
        · rw [hse_below m (by omega) (by omega)]
          simp only [Y, em, ↓reduceIte, H.size m (by omega) (by omega)]; omega
      · rw [hse_below j j1 jk]; omega
      · simp only [Y, show j ≠ k - 1 by omega, ↓reduceIte, H.size j j1 jk]
        exact tri_mono _ (by omega)
    · -- escapeTail: `x ∈ L k → s ∈ Tset → w ∈ L j` (`1 ≤ j ≤ k - 2`), `d = 2`, `β = r - 1`
      intro x xm s sT arc
      rw [hTdiff] at sT
      obtain ⟨sW, st⟩ := mem_filter.mp sT
      obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head sW st
      refine ⟨j, w, 2, r - 1, r - k, j1, jk, by simp [Y, show j ≠ k - 1 by omega, wj],
        .step (H.sub (k - 1) sW) arc (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)),
        by omega, by omega, ?_, ?_, ?_⟩
      · intro m jm mk
        by_cases em : m = k - 1
        · subst em; rw [hse_top]; simp only [Y, ↓reduceIte]; omega
        · rw [hse_below m (by omega) (by omega)]
          simp only [Y, em, ↓reduceIte, H.size m (by omega) (by omega)]; omega
      · rw [hse_below j j1 jk]; omega
      · simp only [Y, show j ≠ k - 1 by omega, ↓reduceIte, H.size j j1 jk]
        exact htri

/-! ## Deliverable C: Wide layer followed by flat layers `(r^g, r+1, r^h, ≤ r)` at `q ≥ r + 2` -/

/-- Setting `WideFlatH`: BFS layers `L 1 … L k` with widths `r` on `1 … m - 1`, `r + 1` at `m`,
`r` on `m + 1 … k - 1`, and `≤ r` at `k`, with `r + 2 ≤ q`, `2 ≤ m < k < q`, `m + 1 ≤ r`,
NO `keep` hypothesis. -/
structure WideFlatH (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r m k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r + 2 ≤ q
  m2 : 2 ≤ m
  mltk : m < k
  kq : k < q
  mr : m + 1 ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  sizeBelow : ∀ i, 1 ≤ i → i < m → (L i).card = r
  wideM : (L m).card = r + 1
  sizeAbove : ∀ i, m < i → i < k → (L i).card = r
  narrow : (L k).card ≤ r
  disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  pred : ∀ i, m ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true

namespace WideFlatH
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m k u : ℕ}

/-- Restriction to `L 1 … L (m + 1)` forms a `WideH` at depth `m + 1`. -/
theorem toWideH (H : WideFlatH D V L q r m k u) : WideH D V L q r (m + 1) u := by
  have mk := H.mltk; have m2 := H.m2; have rq := H.rq
  refine ⟨H.free, H.sub, H.r3, by omega, by omega, H.mr,
    fun i hi => H.depth i (by omega),
    fun i a b => H.sizeBelow i a (by omega),
    by simpa using H.wideM,
    ?_,
    fun i a b => H.quota i a (by omega),
    fun i a b => H.step i a (by omega),
    by simpa using H.pred m le_rfl (by omega),
    by simpa using H.pred (m + 1) (by omega) (by omega),
    H.disj _ _ (by omega)⟩
  by_cases hmk : m + 1 = k
  · rw [hmk]; exact H.narrow
  · rw [H.sizeAbove (m + 1) (by omega) (by omega)]

/-- The closed core `Ym` of the wide layer `L m`. -/
noncomputable def Ym (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (m : ℕ) : Finset ℕ := by
  classical exact (L m).filter (fun c => outN D V c ⊆ L m ∪ L (m + 1))

/-- The core sequence `Y ℓ`: `Ym` at `ℓ = m`, and `L ℓ` everywhere else. -/
noncomputable def coreY (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (m ℓ : ℕ) : Finset ℕ :=
  if ℓ = m then Ym D V L m else L ℓ

theorem noRoot (H : WideFlatH D V L q r m k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kq
  exact H.free y (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

theorem Ym_card_ge (H : WideFlatH D V L q r m k u) : r ≤ (Ym D V L m).card := by
  classical
  have Hm := H.toWideH
  set Tm := (L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m + 1)) with hTm
  have hTm1 : Tm.card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨am, ta⟩ := mem_filter.mp ha
    obtain ⟨bm, tb⟩ := mem_filter.mp hb
    exact Hm.tail_unique H.rq (by simpa using am) (by simpa using bm) (by simpa using ta) (by simpa using tb)
  have hsp : (Ym D V L m).card + Tm.card = (L m).card := by
    unfold Ym; rw [hTm]; exact card_filter_add_card_filter_not _
  rw [H.wideM] at hsp
  omega

theorem Ym_cl (H : WideFlatH D V L q r m k u) :
    ∀ v ∈ Ym D V L m, outN D V v ⊆ Ym D V L m ∪ L (m + 1) := by
  classical
  have Hm := H.toWideH
  intro v hv z zm
  obtain ⟨vW, vk⟩ := mem_filter.mp hv
  rcases mem_union.mp (vk zm) with h1 | h1
  · refine mem_union_left _ (mem_filter.mpr ⟨h1, ?_⟩)
    by_contra hc
    exact Hm.noIntoTail H.rq (by simpa using h1) (by simpa using hc)
      (mem_union_left _ (by simpa using vW)) (mem_outN.mp zm).2
  · exact mem_union_right _ h1

theorem se_ge_m (H : WideFlatH D V L q r m k u) {ℓ i : ℕ} (hℓ : m ≤ ℓ) (hi : i ≤ k) :
    suffixExcess L r ℓ i = 0 := by
  unfold suffixExcess
  exact Finset.sum_eq_zero (fun t ht => by
    obtain ⟨ha, hb⟩ := mem_Icc.mp ht
    rw [H.sizeAbove t (by omega) (by omega)]; simp)

theorem se_lt_m (H : WideFlatH D V L q r m k u) {ℓ i : ℕ} (hℓ : ℓ < m) (hi : m < i) (hik : i ≤ k) :
    suffixExcess L r ℓ i = 1 := by
  unfold suffixExcess
  have hmem : m ∈ Icc (ℓ + 1) (i - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ hmem, H.wideM]
  have hrest : ∑ t ∈ (Icc (ℓ + 1) (i - 1)).erase m, (((L t).card : ℤ) - (r : ℤ)) = 0 :=
    Finset.sum_eq_zero (fun t ht => by
      obtain ⟨hne, ht'⟩ := mem_erase.mp ht
      obtain ⟨ha, hb⟩ := mem_Icc.mp ht'
      by_cases htm : t < m
      · rw [H.sizeBelow t (by omega) htm]; simp
      · rw [H.sizeAbove t (by omega) (by omega)]; simp)
  rw [hrest]; omega

/-- **Core-Floor Preservation for B3 (Deliverable C):** Every flat layer `L i` (`m < i < k`)
above the wide layer `L m` at `q ≥ r + 2` is **completely tail-free** (`outN D V v ⊆ L i ∪ L (i+1)`). -/
theorem flat_above_wide_notail (H : WideFlatH D V L q r m k u) (kr : k ≤ r)
    (htri : 2 * r ≤ (r - k + 1) * (r - k + 2)) :
    ∀ i, m < i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1) := by
  classical
  have r3 := H.r3; have rq := H.rq; have m2 := H.m2; have mk := H.mltk; have kq := H.kq
  have Hm := H.toWideH
  have keepBelow : ∀ ℓ, 1 ≤ ℓ → ℓ < m → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ + 1) :=
    fun ℓ a b => Hm.keep ℓ a (by omega)
  have hYmGe := H.Ym_card_ge
  have hYmCl := H.Ym_cl
  have tri_mono : ∀ c, r - k + 1 ≤ c → 2 * r ≤ c * (c + 1) := fun c hc =>
    htri.trans (Nat.mul_le_mul hc (by omega))
  have htriM : 2 * (r + 1) ≤ (r - k + 3) * (r - k + 4) := by
    set c := r - k + 1
    have htrc : 2 * r ≤ c * (c + 1) := by
      have : c + 1 = r - k + 2 := by omega
      rw [this]; exact htri
    have h1 : (c + 2) * (c + 3) = c * (c + 1) + 4 * c + 6 := by ring
    have hc2 : r - k + 3 = c + 2 := by omega
    have hc3 : r - k + 4 = c + 3 := by omega
    rw [hc2, hc3, h1]; omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hmi hik v vm y yo
    obtain ⟨j, jle, yj⟩ := H.step i (by omega) (by omega) v vm y yo
    by_cases hfwd : j = i ∨ j = i + 1
    · rcases hfwd with rfl | rfl
      · exact mem_union_left _ yj
      · exact mem_union_right _ yj
    exfalso
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact H.noRoot (by omega) (by omega) vm yo yj
    have ji : j < i := by omega
    -- All layers `1 … i - 1` have acyclic closed cores `coreY D V L m ℓ` of size `≥ r`!
    have YL : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i - 1 → coreY D V L m ℓ ⊆ L ℓ := by
      intro ℓ _ _
      unfold coreY; split_ifs with e
      · subst e; unfold Ym; exact filter_subset _ _
      · exact subset_refl _
    have Ycl : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i - 1 →
        ∀ w ∈ coreY D V L m ℓ, outN D V w ⊆ coreY D V L m ℓ ∪ L (ℓ + 1) := by
      intro ℓ h1 hℓ w hw
      unfold coreY at hw ⊢
      split_ifs at hw ⊢ with e
      · subst e; exact hYmCl w hw
      · by_cases hlt : ℓ < m
        · exact keepBelow ℓ h1 hlt w hw
        · exact ih ℓ (by omega) (by omega) (by omega) w hw
    have Yge : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i - 1 → r ≤ (coreY D V L m ℓ).card := by
      intro ℓ h1 hℓ
      unfold coreY; split_ifs with e
      · exact hYmGe
      · by_cases hlt : ℓ < m
        · rw [H.sizeBelow ℓ h1 hlt]
        · rw [H.sizeAbove ℓ (by omega) (by omega)]
    have Yle : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i - 1 → (coreY D V L m ℓ).card ≤ r + 1 := by
      intro ℓ h1 hℓ
      refine (card_le_card (YL ℓ h1 hℓ)).trans ?_
      by_cases em : ℓ = m
      · rw [em, H.wideM]
      · by_cases hlt : ℓ < m
        · rw [H.sizeBelow ℓ h1 hlt]; omega
        · rw [H.sizeAbove ℓ (by omega) (by omega)]; omega
    have ranks : ∀ ℓ, ∃ g : ℕ → ℕ, 1 ≤ ℓ → ℓ ≤ i - 1 →
        ∀ a ∈ coreY D V L m ℓ, ∀ b ∈ coreY D V L m ℓ, D a b = true → g a < g b := by
      intro ℓ
      by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ i - 1
      · obtain ⟨g, hg⟩ := exists_rank (D := D) (coreY D V L m ℓ)
          (H.free.mono_set ((YL ℓ hl.1 hl.2).trans (H.sub ℓ)))
          ((Yle ℓ hl.1 hl.2).trans (by omega))
        exact ⟨g, fun _ _ => hg⟩
      · exact ⟨id, fun a b => absurd ⟨a, b⟩ hl⟩
    choose hr_fn hr_ok using ranks
    -- Split: 1-step back arc (`j = i - 1`) vs deep back arc (`j ≤ i - 2`)
    by_cases hj1 : j = i - 1
    · -- Case 1: `y ∈ L (i - 1)`. Show `y ∈ coreY (i - 1)`, then `Rch_sink` inside `coreY (i - 1)`!
      subst hj1
      have yCore : y ∈ coreY D V L m (i - 1) := by
        unfold coreY
        split_ifs with e
        · unfold Ym
          refine mem_filter.mpr ⟨by rw [← e]; exact yj, ?_⟩
          by_contra hc
          have ei : i = m + 1 := by omega
          exact Hm.noIntoTail H.rq (by simpa [e] using yj) (by simpa using hc)
            (mem_union_right _ (by simpa [ei] using vm)) (mem_outN.mp yo).2
        · exact yj
      have hYsubV : coreY D V L m (i - 1) ⊆ V := (YL (i - 1) (by omega) le_rfl).trans (H.sub _)
      obtain ⟨s, sm, ⟨n, hn, wk⟩, sk⟩ := Rch_sink hYsubV (hr_ok (i - 1) (by omega) le_rfl) yCore
      have sCore := Rch_sub sm
      have sL := YL (i - 1) (by omega) le_rfl sCore
      have hRc : (Rch D (coreY D V L m (i - 1)) y).card ≤ r + 1 :=
        (card_le_card Rch_sub).trans (Yle (i - 1) (by omega) le_rfl)
      have sOut : outN D V s ⊆ (L i).erase v := by
        intro x xm
        have hcl := Ycl (i - 1) (by omega) le_rfl s sCore xm
        rw [show i - 1 + 1 = i by omega] at hcl
        rcases mem_union.mp hcl with h1 | h1
        · exact absurd (mem_outN.mp xm).2 (sk x h1)
        · refine mem_erase.mpr ⟨?_, h1⟩
          rintro rfl
          exact H.free x (n + 1 + 1) (by omega) (by omega)
            (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (wk.snoc (H.sub i vm) (mem_outN.mp xm).2))
      have c := card_le_card sOut
      rw [card_erase_of_mem vm, H.sizeAbove i hmi hik] at c
      have := H.quota (i - 1) (by omega) (by omega) s sL
      omega
    · -- Case 2: `1 ≤ j ≤ i - 2`. Fire `far_contra_arbitrary` at top layer `L i`!
      have hjk : j + 2 ≤ i := by omega
      have hLi : (L i).card ≤ r := by rw [H.sizeAbove i hmi hik]
      by_cases hyCore : y ∈ coreY D V L m j
      · -- `y ∈ coreY j`: `β = r + 1` (`≤ q - 1`)
        have far : ¬ Near D V y (r + 1) v := by
          rintro ⟨n, hn, wk⟩
          exact H.free v (n + 1) (by omega) (by omega)
            (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk)
        by_cases hjm : j = m
        · subst hjm
          exact far_contra_arbitrary (L := L) (Y := coreY D V L j) (r := r) (k := i) (β := r + 1)
            (C := r - k + 3) hr_fn hjk
            (fun ℓ a b => hr_ok ℓ (by omega) b)
            (fun ℓ a b => YL ℓ (by omega) b)
            (fun ℓ a b => Ycl ℓ (by omega) b)
            (fun ℓ a b w hw => H.quota ℓ (by omega) (by omega) w (YL ℓ (by omega) b hw))
            (fun t jt ti => by
              rw [H.se_ge_m (by omega) (by omega)]
              have := Yge t (by omega) ti; omega)
            hLi vm far hyCore
            (by rw [H.se_ge_m le_rfl (by omega)]; omega)
            (by
              have := Yle j (by omega) (by omega)
              have : r - k + 3 + 1 = r - k + 4 := by omega
              rw [this]; omega)
        · have hYj : (coreY D V L m j).card = r := by
            unfold coreY; simp only [hjm, ↓reduceIte]
            by_cases hlt : j < m
            · exact H.sizeBelow j jpos hlt
            · exact H.sizeAbove j (by omega) (by omega)
          exact far_contra_arbitrary (L := L) (Y := coreY D V L m) (r := r) (k := i) (β := r + 1)
            (C := r - k + 2) hr_fn hjk
            (fun ℓ a b => hr_ok ℓ (by omega) b)
            (fun ℓ a b => YL ℓ (by omega) b)
            (fun ℓ a b => Ycl ℓ (by omega) b)
            (fun ℓ a b w hw => H.quota ℓ (by omega) (by omega) w (YL ℓ (by omega) b hw))
            (fun t jt ti => by
              have hse0 : 0 ≤ suffixExcess L r t i := by
                by_cases htm : m ≤ t
                · rw [H.se_ge_m htm (by omega)]
                · rw [H.se_lt_m (by omega) hmi (by omega)]; omega
              have := Yge t (by omega) ti; omega)
            hLi vm far hyCore
            (by
              have hse1 : suffixExcess L r j i ≤ 1 := by
                by_cases hjm' : m ≤ j
                · rw [H.se_ge_m hjm' (by omega)]; omega
                · rw [H.se_lt_m (by omega) hmi (by omega)]
              omega)
            (by rw [hYj]; exact tri_mono _ (by omega))
      · -- `y ∉ coreY j` -> must be `j = m` and `y` is a tail of `L m`, so `y → w ∈ L (m-1) = coreY (m-1)`!
        have hjm : j = m := by
          by_contra hne
          exact hyCore (by unfold coreY; simp only [hne, ↓reduceIte]; exact yj)
        subst hjm
        have yt : ¬ outN D V y ⊆ L j ∪ L (j + 1) := by
          intro hkeep
          exact hyCore (by unfold coreY Ym; simp only [↓reduceIte]; exact mem_filter.mpr ⟨yj, hkeep⟩)
        obtain ⟨w, wo, wP⟩ := Hm.tail_headP H.rq (by simpa using yj) (by simpa using yt)
        have wP' : w ∈ L (j - 1) := by simpa using wP
        have wCore : w ∈ coreY D V L j (j - 1) := by
          unfold coreY; simp only [show j - 1 ≠ j by omega, ↓reduceIte]; exact wP'
        have far : ¬ Near D V w r v := by
          rintro ⟨n, hn, wk⟩
          exact H.free v (n + 1 + 1) (by omega) (by omega)
            (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2
              (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 wk))
        exact far_contra_arbitrary (L := L) (Y := coreY D V L j) (r := r) (k := i) (β := r)
          (C := r - k + 1) hr_fn (by omega)
          (fun ℓ a b => hr_ok ℓ (by omega) b)
          (fun ℓ a b => YL ℓ (by omega) b)
          (fun ℓ a b => Ycl ℓ (by omega) b)
          (fun ℓ a b x hx => H.quota ℓ (by omega) (by omega) x (YL ℓ (by omega) b hx))
          (fun t jt ti => by
            have hse0 : 0 ≤ suffixExcess L r t i := by
              by_cases htm : j ≤ t
              · rw [H.se_ge_m htm (by omega)]
              · rw [H.se_lt_m (by omega) hmi (by omega)]; omega
            have := Yge t (by omega) ti; omega)
          hLi vm far wCore
          (by rw [H.se_lt_m (by omega) hmi (by omega)]; omega)
          (by
            have hYc : (coreY D V L j (j - 1)).card = r := by
              unfold coreY; simp only [show j - 1 ≠ j by omega, ↓reduceIte]
              exact H.sizeBelow (j - 1) (by omega) (by omega)
            rw [hYc]; exact htri)

end WideFlatH

/-- **Law S for `(r^g, r + 1, r^h, ≤ r)` at `q ≥ r + 2`, via `uniform_cv_step` (Deliverable C).**
Works for arbitrarily many flat layers `h ≥ 0` above the wide layer `L m`, completely removing
the `r + (k - m) + 2 ≤ q` restriction of `unit_payment`, and proving a clean vertex in `L k`
and `r ≤ (L (k + 1)).card` through `uniform_cv_step`. -/
theorem lawS_b3_via_uniform {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m k u : ℕ}
    (H : WideFlatH D V L q r m k u) (kr : k ≤ r)
    (htri : 2 * r ≤ (r - k + 1) * (r - k + 2)) (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have r3 := H.r3; have rq := H.rq; have m2 := H.m2; have mk := H.mltk; have kq := H.kq
  -- If `k = m + 1` (`h = 0`), `lawS_one` closes immediately
  by_cases h0 : k = m + 1
  · subst h0
    exact lawS_one H.toWideH rq ne
  -- Otherwise `m + 2 ≤ k` (`h ≥ 1`): `L (m+1) … L (k-1)` are completely tail-free!
  have hm2k : m + 2 ≤ k := by omega
  have Hm := H.toWideH
  have keepBelow : ∀ ℓ, 1 ≤ ℓ → ℓ < m → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ + 1) :=
    fun ℓ a b => Hm.keep ℓ a (by omega)
  have keepAbove := H.flat_above_wide_notail kr htri
  have hYmGe := H.Ym_card_ge
  have hYmCl := H.Ym_cl
  let Y := WideFlatH.coreY D V L m
  have YL : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ := by
    intro ℓ _ _
    dsimp only [Y, WideFlatH.coreY]; split_ifs with e
    · subst e; unfold WideFlatH.Ym; exact filter_subset _ _
    · exact subset_refl _
  have Yge : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → r ≤ (Y ℓ).card := by
    intro ℓ h1 hℓ
    dsimp only [Y, WideFlatH.coreY]; split_ifs with e
    · exact hYmGe
    · by_cases hlt : ℓ < m
      · rw [H.sizeBelow ℓ h1 hlt]
      · rw [H.sizeAbove ℓ (by omega) (by omega)]
  have Yle : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (Y ℓ).card ≤ r + 1 := by
    intro ℓ h1 hℓ
    refine (card_le_card (YL ℓ h1 hℓ)).trans ?_
    by_cases em : ℓ = m
    · rw [em, H.wideM]
    · by_cases hlt : ℓ < m
      · rw [H.sizeBelow ℓ h1 hlt]; omega
      · rw [H.sizeAbove ℓ (by omega) (by omega)]; omega
  have hCC : ClosedCorePrefix D V L Y q r k u := by
    refine ⟨H.free, H.sub, H.r3, by omega, by omega, H.kq, H.depth,
      by rw [H.sizeAbove (k - 1) (by omega) (by omega)],
      by rw [H.sizeAbove (k - 1) (by omega) (by omega)]; omega,
      H.narrow, H.disj _ _ (by omega), H.quota, H.step, YL,
      fun ℓ a b => (Yle ℓ a b).trans (by omega), ?_⟩
    intro ℓ h1 hℓ v hv
    dsimp only [Y, WideFlatH.coreY] at hv ⊢
    split_ifs at hv ⊢ with e
    · subst e; exact hYmCl v hv
    · by_cases hlt : ℓ < m
      · exact keepBelow ℓ h1 hlt v hv
      · exact keepAbove ℓ (by omega) (by omega) v hv
  have tri_mono : ∀ c, r - k + 1 ≤ c → 2 * r ≤ c * (c + 1) := fun c hc =>
    htri.trans (Nat.mul_le_mul hc (by omega))
  have htriM : 2 * (r + 1) ≤ (r - k + 3) * (r - k + 4) := by
    set c := r - k + 1
    have htrc : 2 * r ≤ c * (c + 1) := by
      have : c + 1 = r - k + 2 := by omega
      rw [this]; exact htri
    have h1 : (c + 2) * (c + 3) = c * (c + 1) + 4 * c + 6 := by ring
    have hc2 : r - k + 3 = c + 2 := by omega
    have hc3 : r - k + 4 = c + 3 := by omega
    rw [hc2, hc3, h1]; omega
  refine uniform_cv_step hCC ne ?_ ?_
  · -- escapeDeep: `z ∈ L k → y ∈ L j` (`1 ≤ j ≤ k - 2`)
    intro z zm y yo j j1 jk yj
    by_cases hyCore : y ∈ Y j
    · by_cases hjm : j = m
      · subst hjm
        refine ⟨j, y, 1, r + 1, r - k + 3, j1, jk, hyCore,
          .step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.refl y), le_rfl, by omega, ?_, ?_, ?_⟩
        · intro t jt tk
          rw [H.se_ge_m (by omega) le_rfl]
          have := Yge t (by omega) tk; omega
        · rw [H.se_ge_m le_rfl le_rfl]; omega
        · have := Yle j j1 (by omega)
          have : r - k + 3 + 1 = r - k + 4 := by omega
          rw [this]; omega
      · have hYj : (Y j).card = r := by
          dsimp only [Y, WideFlatH.coreY]; simp only [hjm, ↓reduceIte]
          by_cases hlt : j < m
          · exact H.sizeBelow j j1 hlt
          · exact H.sizeAbove j (by omega) (by omega)
        refine ⟨j, y, 1, r + 1, r - k + 2, j1, jk, hyCore,
          .step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.refl y), le_rfl, by omega, ?_, ?_, ?_⟩
        · intro t jt tk
          have hse0 : 0 ≤ suffixExcess L r t k := by
            by_cases htm : m ≤ t
            · rw [H.se_ge_m htm le_rfl]
            · rw [H.se_lt_m (by omega) mk le_rfl]; omega
          have := Yge t (by omega) tk; omega
        · have hse1 : suffixExcess L r j k ≤ 1 := by
            by_cases hjm' : m ≤ j
            · rw [H.se_ge_m hjm' le_rfl]; omega
            · rw [H.se_lt_m (by omega) mk le_rfl]
          omega
        · rw [hYj]; exact tri_mono _ (by omega)
    · -- `y ∉ Y j` -> `j = m` and `y` is a tail of `L m`, escape in 2 steps to `w ∈ L (m - 1) = Y (m - 1)`
      have hjm : j = m := by
        by_contra hne
        exact hyCore (by dsimp only [Y, WideFlatH.coreY]; simp only [hne, ↓reduceIte]; exact yj)
      subst hjm
      have yt : ¬ outN D V y ⊆ L j ∪ L (j + 1) := by
        intro hkeep
        exact hyCore (by
          dsimp only [Y, WideFlatH.coreY, WideFlatH.Ym]; simp only [↓reduceIte]
          exact mem_filter.mpr ⟨yj, hkeep⟩)
      obtain ⟨w, wo, wP⟩ := Hm.tail_headP H.rq (by simpa using yj) (by simpa using yt)
      have wP' : w ∈ L (j - 1) := by simpa using wP
      have wCore : w ∈ Y (j - 1) := by
        dsimp only [Y, WideFlatH.coreY]; simp only [show j - 1 ≠ j by omega, ↓reduceIte]; exact wP'
      refine ⟨j - 1, w, 2, r, r - k + 1, by omega, by omega, wCore,
        .step (mem_outN.mp yo).1 (mem_outN.mp yo).2
          (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)),
        by omega, by omega, ?_, ?_, ?_⟩
      · intro t jt tk
        have hse0 : 0 ≤ suffixExcess L r t k := by
          by_cases htm : j ≤ t
          · rw [H.se_ge_m htm le_rfl]
          · rw [H.se_lt_m (by omega) mk le_rfl]; omega
        have := Yge t (by omega) tk; omega
      · rw [H.se_lt_m (by omega) mk le_rfl]; omega
      · have hYc : (Y (j - 1)).card = r := by
          dsimp only [Y, WideFlatH.coreY]; simp only [show j - 1 ≠ j by omega, ↓reduceIte]
          exact H.sizeBelow (j - 1) (by omega) (by omega)
        rw [hYc]
        have : r - k + 1 + 1 = r - k + 2 := by omega
        rw [this]; exact htri
  · -- escapeTail: vacuous since `Y (k - 1) = L (k - 1)` (`k - 1 ≠ m`)
    intro x _ s sT _
    dsimp only [Y, WideFlatH.coreY] at sT
    simp only [show k - 1 ≠ m by omega, ↓reduceIte, sdiff_self] at sT
    exact (notMem_empty s sT).elim

/-- **Climb-ready profile form (Deliverable C):** kills `(r^g, r + 1, r^h, ≤ r - 1)` at `q ≥ r + 2`
for ALL `h ≥ 0` whenever `k ≤ r` and `2 * r ≤ (r - k + 1) * (r - k + 2)` — directly killing the
Brief 2 §1 survivors `[10, 11, 10, 10, 10 | ≤ 9]` at `(14, 10)` and
`[12, 13, 12, 12, 12 | ≤ 11]` at `(16, 12)`. -/
theorem b3_wide_flat_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m k u : ℕ}
    (H : WideFlatH D V L q r m k u) (kr : k ≤ r)
    (htri : 2 * r ≤ (r - k + 1) * (r - k + 2)) (ne : (L k).Nonempty)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  obtain ⟨_, _, _, hge⟩ := lawS_b3_via_uniform H kr htri ne
  omega

#print axioms lawS_b4_via_uniform
#print axioms WideFlatH.flat_above_wide_notail
#print axioms lawS_b3_via_uniform
#print axioms b3_wide_flat_no_dip

end LeanCH.BR.ExtLawSB3
