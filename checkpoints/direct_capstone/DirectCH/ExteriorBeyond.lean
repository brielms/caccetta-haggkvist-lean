import checkpoints.direct_capstone.DirectCH.BoundaryChains
import checkpoints.direct_capstone.DirectCH.CycleContacts

/-! # Distance layers beyond the boundary

A closed region of the exterior and its complementary reverse region
can be counted even when the whole exterior is larger than the cutoff.
Unless there is room for both, each exterior distance layer grows by
at least one vertex until the final return to the cycle.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} {q : ℕ}

/-- The small-region argument also bounds a region of arbitrary size.
When the region is large enough the count is immediate. -/
theorem region_count (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ B) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) : q + S.card ≤ a + 2 * B.card := by
  by_cases hb : B.card ≤ q
  · obtain ⟨U, sub, size, _⟩ := many_seeds hf sep f step wrap T off cover B hbt hb cl ha
      S hs hn hr
    have := card_le_card sub
    omega
  have := card_le_card hs
  omega

/-- Count both sides of a partition with no forward jump across it.
The reverse search may start at all exterior predecessors at once. -/
theorem split_count (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ B) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) (R : Finset V) (hrs : R ⊆ T \ B) (hrn : R.Nonempty)
    (hrr : ∀ u ∈ R, D u (f 0)) :
    2 * q + S.card + R.card ≤ a + 2 * T.card := by
  have forward := region_count hf sep f step wrap T off cover B hbt cl ha S hs hn hr
  let g := fun i => f (q + 1 - i)
  have gs (i : ℕ) (hi : i < q + 1) : revAdj D (g i) (g (i + 1)) := by
    change D (f (q + 1 - (i + 1))) (f (q + 1 - i))
    rw [show q + 1 - (i + 1) = q - i by omega, show q + 1 - i = q - i + 1 by omega]
    exact step _ (by omega)
  have g0 : g 0 = f 0 := wrap
  have gw : g (q + 1) = g 0 := by simp [g, wrap]
  have goff (i : ℕ) (hi : i ≤ q) : g i ∉ T := by
    by_cases e : i = 0
    · rw [e, g0]; exact off 0 (by omega)
    exact off _ (by omega)
  have gcover (x : V) (hx : x ∉ T) : ∃ j ≤ q, x = g (j + 1) := by
    obtain ⟨j, hj, rfl⟩ := cover x hx
    by_cases e : j = q
    · exact ⟨q, le_rfl, by rw [e, wrap, gw, g0]⟩
    exact ⟨q - (j + 1), by omega, congrArg f (by omega : j + 1 = q + 1 - (q - (j + 1) + 1))⟩
  have rev_cl (x : V) (hx : x ∈ T \ B) (y : V) (hy : y ∈ T)
      (e : jump (revAdj D) q g x y) : y ∈ T \ B := by
    refine mem_sdiff.mpr ⟨hy, fun h => (mem_sdiff.mp hx).2 (cl y h x (mem_sdiff.mp hx).1 ?_)⟩
    rcases e with e | ⟨j, hj, hxj, hjy⟩
    · exact Or.inl e
    right
    refine ⟨q - j, by omega, ?_, ?_⟩
    · rw [show q - j + 1 = q + 1 - j by omega]
      exact hjy
    · rw [show q - j = q + 1 - (j + 1) by omega]
      exact hxj
  have backward := region_count (isQFree_revAdj hf) rev g gs gw T goff gcover (T \ B)
    sdiff_subset rev_cl (Nat.zero_le q) R hrs hrn (by rw [g0]; exact hrr)
  have := card_sdiff_add_card_eq_card hbt
  omega

/-- Actual exterior vertices at distance at most i from the root. -/
def exteriorBall (D : V → V → Prop) (s : V) (T : Finset V) (i : ℕ) : Finset V := by
  classical
  exact T.filter fun u => ∃ d ≤ i, hasWalk D d s u

omit [DecidableEq V] in
lemma mem_exteriorBall {s u : V} {T : Finset V} {i : ℕ} :
    u ∈ exteriorBall D s T i ↔ u ∈ T ∧ ∃ d ≤ i, hasWalk D d s u := by
  classical
  exact mem_filter

omit [DecidableEq V] in
lemma exteriorBall_mono {s : V} {T : Finset V} :
    Monotone (exteriorBall D s T) := by
  intro i j hij u hu
  obtain ⟨ht, d, hd, hw⟩ := mem_exteriorBall.mp hu
  exact mem_exteriorBall.mpr ⟨ht, d, hd.trans hij, hw⟩

omit [DecidableEq V] in
private lemma from_first {f : ℕ → V}
    (step : ∀ i < q + 1, D (f i) (f (i + 1))) {i : ℕ} (hi : i ≤ q) :
    hasWalk D i (f 0) (f i) := by
  simpa using segment step (Nat.zero_le i) (by omega)

omit [DecidableEq V] in
/-- Even a jump over a reversed cycle edge increases actual distance
by at most one. The cycle supplies the path to the new tail. -/
theorem jump_distance (hf : IsQFree D q) (f : ℕ → V)
    (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {T : Finset V} {i : ℕ} {u v : V} (hu : u ∈ exteriorBall D (f 0) T i)
    (hv : v ∈ T) (e : jump D q f u v) : v ∈ exteriorBall D (f 0) T (i + 1) := by
  obtain ⟨_, d, hd, hw⟩ := mem_exteriorBall.mp hu
  refine mem_exteriorBall.mpr ⟨hv, ?_⟩
  rcases e with e | ⟨j, hj, eu, ev⟩
  · exact ⟨d + 1, by omega, hasWalk_append hw (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)⟩
  have w := hasWalk_append hw (show hasWalk D 1 _ _ from ⟨_, eu, rfl⟩)
  have := (exit_bounds hf step wrap (Nat.zero_le q) hj w).1
  exact ⟨j + 1, by omega, hasWalk_append (from_first step hj)
    (show hasWalk D 1 _ _ from ⟨_, ev, rfl⟩)⟩

/-- If there is too little room for two separate closed regions, the
exterior ball must admit a jump to a new vertex at every radius. -/
theorem ball_escape (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {a : ℕ} (S : Finset V) (hs : S ⊆ T) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) (R : Finset V) (hrs : R ⊆ T) (hrn : R.Nonempty)
    (hrr : ∀ u ∈ R, D u (f 0)) (hsmall : a + 2 * T.card < 2 * q + S.card + R.card)
    {i : ℕ} (lo : a + 1 ≤ i) (hi : i < q) :
    ∃ u ∈ exteriorBall D (f 0) T i, ∃ v ∈ T, v ∉ exteriorBall D (f 0) T i ∧ jump D q f u v := by
  let B := exteriorBall D (f 0) T i
  have sub : B ⊆ T := fun _ hu => (mem_exteriorBall.mp hu).1
  have base : S ⊆ B := by
    intro u hu
    exact mem_exteriorBall.mpr ⟨hs hu, a + 1, lo, hasWalk_append
      (from_first step (by omega : a ≤ q)) (show hasWalk D 1 _ _ from ⟨_, hr u hu, rfl⟩)⟩
  have last : R ⊆ T \ B := by
    intro u hu
    refine mem_sdiff.mpr ⟨hrs hu, fun hb => ?_⟩
    obtain ⟨_, d, hd, w⟩ := mem_exteriorBall.mp hb
    exact hf (d + 1) (by omega) (by omega) _ (hasWalk_append w
      (show hasWalk D 1 _ _ from ⟨_, hrr u hu, rfl⟩))
  by_contra! h
  exact hsmall.not_ge (split_count hf sep rev f step wrap T off cover B sub
    (fun u hu v hv e => by by_contra n; exact h u hu v hv n e)
    (by omega : a ≤ q) S base hn hr R last hrn hrr)

/-- The distance ball gains at least one vertex at each step.
This gives a seed bound without any hypothesis on the exterior size. -/
theorem growing_balls (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ T) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) (R : Finset V) (hrs : R ⊆ T) (hrn : R.Nonempty)
    (hrr : ∀ u ∈ R, D u (f 0)) (hsmall : a + 2 * T.card < 2 * q + S.card + R.card) :
    q + S.card ≤ a + T.card + 1 ∧
    (∀ i, a + 1 ≤ i → i ≤ q →
      S.card + i ≤ (exteriorBall D (f 0) T i).card + a + 1 ∧
      (exteriorBall D (f 0) T i).card + q ≤ T.card + i) := by
  let B := exteriorBall D (f 0) T
  have sub : S ⊆ B (a + 1) := by
    intro u hu
    exact mem_exteriorBall.mpr ⟨hs hu, a + 1, le_rfl, hasWalk_append
      (from_first step ha) (show hasWalk D 1 _ _ from ⟨_, hr u hu, rfl⟩)⟩
  have top : B q ⊆ T := fun _ hu => (mem_exteriorBall.mp hu).1
  have gain (i j : ℕ) (hi : a + 1 ≤ i) (hij : i ≤ j) (hj : j ≤ q) :
      (B i).card + j ≤ (B j).card + i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      obtain ⟨u, hu, v, hv, hnv, e⟩ := ball_escape hf sep rev f step wrap T off cover
        S hs hn hr R hrs hrn hrr hsmall (hi.trans hij) (by omega)
      have lt : (B j).card < (B (j + 1)).card := card_lt_card
        ⟨exteriorBall_mono (by omega), fun h => hnv (h (jump_distance hf f step wrap hu hv e))⟩
      have := ih (by omega)
      omega
  have start := card_le_card sub
  have finish := card_le_card top
  constructor
  · by_cases h : a + 1 ≤ q
    · have := gain (a + 1) q le_rfl h le_rfl
      omega
    have := card_le_card hs
    omega
  intro i lo hi
  have := gain (a + 1) i le_rfl lo hi
  have := gain i q lo hi le_rfl
  change _ ≤ (B i).card + _ + _ ∧ (B i).card + _ ≤ _
  omega

/-- The two possible estimates apply to arbitrary exterior size. In
the first alternative the contacts on the two sides both count.
In the second there is a forward distance layer at each radius. -/
theorem seed_alternative (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ T) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) (R : Finset V) (hrs : R ⊆ T) (hrn : R.Nonempty)
    (hrr : ∀ u ∈ R, D u (f 0)) :
    2 * q + S.card + R.card ≤ a + 2 * T.card ∨
      q + S.card ≤ a + T.card + 1 := by
  by_cases small : a + 2 * T.card < 2 * q + S.card + R.card
  · exact Or.inr (growing_balls hf sep rev f step wrap T off cover ha S hs hn hr
      R hrs hrn hrr small).1
  exact Or.inl (le_of_not_gt small)

/-- A sharp seed count forces the distance ball to begin at exactly S,
end at T and have precisely one new vertex at each step. -/
theorem sharp_balls (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ T) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) (R : Finset V) (hrs : R ⊆ T) (hrn : R.Nonempty)
    (hrr : ∀ u ∈ R, D u (f 0)) (hsmall : a + 2 * T.card < 2 * q + S.card + R.card)
    (sharp : q + S.card = a + T.card + 1) :
    let B := exteriorBall D (f 0) T
    a + 1 ≤ q ∧ B (a + 1) = S ∧ B q = T ∧
      ∀ i, a + 1 ≤ i → i < q → (B (i + 1) \ B i).card = 1 := by
  have h := (growing_balls hf sep rev f step wrap T off cover ha S hs hn hr
    R hrs hrn hrr hsmall).2
  let B := exteriorBall D (f 0) T
  have lo : a + 1 ≤ q := by have := card_le_card hs; omega
  have size (i : ℕ) (hi : a + 1 ≤ i) (hi' : i ≤ q) : (B i).card + q = T.card + i := by
    obtain ⟨l, r⟩ := h i hi hi'
    unfold B
    omega
  refine ⟨lo, Eq.symm (eq_of_subset_of_card_le ?_ ?_), eq_of_subset_of_card_le ?_ ?_,
    fun i hi hi' => ?_⟩
  · intro u hu
    exact mem_exteriorBall.mpr ⟨hs hu, a + 1, le_rfl, hasWalk_append
      (from_first step ha) (show hasWalk D 1 _ _ from ⟨_, hr u hu, rfl⟩)⟩
  · have := size (a + 1) le_rfl lo
    change (B _).card ≤ _
    omega
  · exact fun _ hu => (mem_exteriorBall.mp hu).1
  · have := size q lo le_rfl
    change _ ≤ (B q).card
    omega
  have := size i hi hi'.le
  have := size (i + 1) (by omega) hi'
  have sub : B i ⊆ B (i + 1) := exteriorBall_mono (by omega)
  change (B (i + 1) \ B i).card = _
  rw [card_sdiff_of_subset sub]
  omega

/-- At equality each later exterior vertex lies on a shortest cycle
through the first cycle vertex. Starting at the final predecessor,
work backwards using the unique new vertex of each ball. -/
theorem sharp_routes (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ T) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) (R : Finset V) (hrs : R ⊆ T) (hrn : R.Nonempty)
    (hrr : ∀ u ∈ R, D u (f 0)) (hsmall : a + 2 * T.card < 2 * q + S.card + R.card)
    (sharp : q + S.card = a + T.card + 1) :
    (a + 1 < q → R.card ≤ 1) ∧
      ∀ u ∈ T, u ∉ S → ∃ i, a + 1 < i ∧ i ≤ q ∧ hasWalk D i (f 0) u ∧
        hasWalk D (q + 1 - i) u (f 0) := by
  obtain ⟨lo, start, finish, layers⟩ := sharp_balls hf sep rev f step wrap T off cover
    ha S hs hn hr R hrs hrn hrr hsmall sharp
  let B := exteriorBall D (f 0) T
  have end_sub : R ⊆ B q \ B (q - 1) := by
    intro u hu
    refine mem_sdiff.mpr ⟨?_, fun hb => ?_⟩
    · change u ∈ exteriorBall D (f 0) T q
      rw [finish]
      exact hrs hu
    obtain ⟨_, d, hd, hw⟩ := mem_exteriorBall.mp hb
    exact hf (d + 1) (by omega) (by omega) _ (hasWalk_append hw
      (show hasWalk D 1 _ _ from ⟨_, hrr u hu, rfl⟩))
  have single (i : ℕ) (hi : a + 1 < i) (hi' : i ≤ q) :
      (B i \ B (i - 1)).card ≤ 1 := by
    have h := layers (i - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
    exact h.le
  refine ⟨fun lt => (card_le_card end_sub).trans (single q lt le_rfl), ?_⟩
  have shorter (v : V) (i : ℕ) (hv : v ∈ B i \ B (i - 1)) : hasWalk D i (f 0) v := by
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
    obtain ⟨ht, d, hd, hw⟩ := mem_exteriorBall.mp hv
    have eq : d = i := by
      by_contra ne
      exact hn (mem_exteriorBall.mpr ⟨ht, d, by omega, hw⟩)
    exact eq ▸ hw
  have back (t i : ℕ) (hi : a + 1 < i) (eq : i + t = q) (u : V)
      (hu : u ∈ B i \ B (i - 1)) : hasWalk D (t + 1) u (f 0) := by
    induction t generalizing i u with
    | zero =>
      have he : i = q := by omega
      subst i
      obtain ⟨y, hy⟩ := hrn
      have same := card_le_one.mp (single q hi le_rfl) _ hu _ (end_sub hy)
      exact ⟨_, same.symm ▸ hrr y hy, rfl⟩
    | succ t ih =>
      obtain ⟨x, hx, y, hy, no, e⟩ := ball_escape hf sep rev f step wrap T off cover S hs hn
        hr R hrs hrn hrr hsmall (by omega : a + 1 ≤ i) (by omega)
      have hxi : x ∈ B i \ B (i - 1) := by
        refine mem_sdiff.mpr ⟨hx, fun h => no ?_⟩
        have hh := jump_distance hf f step wrap h hy e
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
      have same := card_le_one.mp (single i hi (by omega)) _ hxi _ hu
      subst x
      rcases e with e | ⟨j, hj, eu, ey⟩
      · have mem : y ∈ B (i + 1) \ B i :=
          mem_sdiff.mpr ⟨jump_distance hf f step wrap hx hy (Or.inl e), no⟩
        exact ⟨_, e, ih (i + 1) (by omega) (by omega) y mem⟩
      have w := hasWalk_append (shorter u i hu) (show hasWalk D 1 _ _ from ⟨_, eu, rfl⟩)
      have := (exit_bounds hf step wrap (Nat.zero_le q) hj w).1
      have he : j = i := by
        by_contra ne
        exact no (mem_exteriorBall.mpr ⟨hy, j + 1, by omega, hasWalk_append
          (from_first step hj) (show hasWalk D 1 _ _ from ⟨_, ey, rfl⟩)⟩)
      subst j
      have hpath := segment step (i := i + 1) (j := q + 1) (by omega) le_rfl
      rw [wrap, show q + 1 - (i + 1) = t + 1 by omega] at hpath
      exact ⟨_, eu, hpath⟩
  intro u hu hns
  have reach : ∃ i, u ∈ B i := ⟨q, by change u ∈ exteriorBall D (f 0) T q; rwa [finish]⟩
  let i := Nat.find reach
  have mem : u ∈ B i := Nat.find_spec reach
  have iq : i ≤ q := Nat.find_min' reach
    (by change u ∈ exteriorBall D (f 0) T q; rwa [finish])
  have lower : a + 1 < i := by
    by_contra! lt
    exact hns (start ▸ (show u ∈ exteriorBall D (f 0) T (a + 1) from exteriorBall_mono lt mem))
  have diff : u ∈ B i \ B (i - 1) := mem_sdiff.mpr ⟨mem, Nat.find_min reach
    (by change i - 1 < i; omega)⟩
  refine ⟨i, lower, iq, shorter u i diff, ?_⟩
  rw [show q + 1 - i = (q - i) + 1 by omega]
  exact back (q - i) i lower (by omega) u diff

variable [Fintype V]

/-- Vertices occurring at position i on a shortest cycle rooted at s. -/
def cycleLayer (D : V → V → Prop) (q : ℕ) (s : V) (i : ℕ) : Finset V := by
  classical
  exact univ.filter fun v => hasWalk D i s v ∧ hasWalk D (q + 1 - i) v s

omit [DecidableEq V] in
lemma mem_cycleLayer {s u : V} {i : ℕ} :
    u ∈ cycleLayer D q s i ↔ hasWalk D i s u ∧ hasWalk D (q + 1 - i) u s := by
  classical
  simp [cycleLayer]

omit [DecidableEq V] in
lemma layer_minimal (hf : IsQFree D q) {s u : V} {i j : ℕ} (hi : i ≤ q)
    (hu : u ∈ cycleLayer D q s i) (w : hasWalk D j s u) : i ≤ j := by
  by_contra! lt
  exact hf _ (by omega) (by omega) s (hasWalk_append w (mem_cycleLayer.mp hu).2)

omit [DecidableEq V] in
lemma layer_unique (hf : IsQFree D q) {s u : V} {i j : ℕ} (hi : i ≤ q) (hj : j ≤ q)
    (hu : u ∈ cycleLayer D q s i) (hv : u ∈ cycleLayer D q s j) : i = j :=
  le_antisymm (layer_minimal hf hi hu (mem_cycleLayer.mp hv).1)
    (layer_minimal hf hj hv (mem_cycleLayer.mp hu).1)

omit [DecidableEq V] in
lemma on_cycleLayer {f : ℕ → V} (step : ∀ i < q + 1, D (f i) (f (i + 1)))
    (wrap : f (q + 1) = f 0) {i : ℕ} (hi : i ≤ q) : f i ∈ cycleLayer D q (f 0) i := by
  refine mem_cycleLayer.mpr ⟨from_first step hi, ?_⟩
  have h := segment step (i := i) (j := q + 1) (by omega) le_rfl
  rwa [wrap] at h

omit [DecidableEq V] [Fintype V] in
private lemma cover_zero {f : ℕ → V} (wrap : f (q + 1) = f 0)
    {T : Finset V} (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    {u : V} (hu : u ∉ T) : ∃ j ≤ q, u = f j := by
  obtain ⟨j, hj, e⟩ := cover _ hu
  by_cases eq : j = q
  · exact ⟨0, by omega, e.trans (eq ▸ wrap)⟩
  exact ⟨j + 1, by omega, e⟩

/-- At order twice the girth, the degree after a gap of k steps is at
most k + 3. Equality forces every later shortest-cycle layer to have
width two. If all the initial successors close through the root, every
vertex lies on a shortest cycle through it. -/
theorem beyond_spacing [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    {k : ℕ} (hk : k ≤ q) (ha : 1 < (outN D (f q)).card)
    (hm : Fintype.card V = 2 * q + 2) :
    (outN D (f k)).card ≤ k + 3 ∧
      ((outN D (f k)).card = k + 3 →
        (∀ i, k + 1 < i → i ≤ q → (cycleLayer D q (f 0) i).card = 2) ∧
        ((∀ u, D (f k) u → hasWalk D (q - k) u (f 0)) →
          ∀ u, ∃ i ≤ q, u ∈ cycleLayer D q (f 0) i)) := by
  classical
  obtain ⟨T, total, off, cover⟩ := cycle_data hf f step wrap
  have ht : T.card = q + 1 := by omega
  let S := (outN D (f k)).erase (f (k + 1))
  have sc : S.card + 1 = (outN D (f k)).card :=
    card_erase_add_one (mem_outN.mpr (step k (by omega)))
  have hs : S ⊆ T := by
    intro x hx
    obtain ⟨hn, hx'⟩ := mem_erase.mp hx
    by_contra notT
    obtain ⟨j, hj, e⟩ := cover x notT
    have w : hasWalk D (0 + 1) (f k) (f (j + 1)) := ⟨x, mem_outN.mp hx', e⟩
    obtain ⟨h1, h2⟩ := exit_bounds hf step wrap hk hj w
    have eq : j = k := by omega
    exact hn (eq ▸ e)
  have hr : ∀ u ∈ S, D (f k) u := fun _ h => mem_outN.mp (mem_erase.mp h).2
  have last : ∃ y ∈ T, D y (f 0) := by
    obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp ha
    obtain ⟨z, hz, hne⟩ : ∃ z, D (f q) z ∧ z ≠ f 0 := by
      by_cases e : u = f 0
      · exact ⟨v, mem_outN.mp hv, fun h => ne (e.trans h.symm)⟩
      exact ⟨u, mem_outN.mp hu, e⟩
    obtain ⟨y, hy, no⟩ := rev _ _ hne.symm
    refine ⟨y, ?_, hy⟩
    by_contra h
    obtain ⟨i, hi, rfl⟩ := cover_zero wrap cover h
    have w : hasWalk D (0 + 1) (f i) (f (q + 1)) := ⟨_, hy, wrap.symm⟩
    have := (exit_bounds hf step wrap hi le_rfl w).1
    have eq : i = q := by omega
    exact no (eq.symm ▸ hz)
  obtain ⟨y, hy, he⟩ := last
  have rs : ({y} : Finset V) ⊆ T := singleton_subset_iff.mpr hy
  have rr : ∀ u ∈ ({y} : Finset V), D u (f 0) := by simpa
  by_cases big : k + 2 ≤ S.card
  swap
  · omega
  have hn := card_pos.mp (by omega : 0 < S.card)
  have small : k + 2 * T.card < 2 * q + S.card + ({y} : Finset V).card := by
    rw [card_singleton]
    omega
  have bound := (growing_balls hf sep rev f step wrap T off cover hk S hs hn hr
    {y} rs (singleton_nonempty y) rr small).1
  have sharp : q + S.card = k + T.card + 1 := by omega
  obtain ⟨lo, first, _, sizes⟩ := sharp_balls hf sep rev f step wrap T off cover hk S hs hn hr
    {y} rs (singleton_nonempty y) rr small sharp
  have routes := (sharp_routes hf sep rev f step wrap T off cover hk S hs hn hr
    {y} rs (singleton_nonempty y) rr small sharp).2
  refine ⟨by omega, fun _ => ⟨?_, ?_⟩⟩
  · intro i low hi
    have size := sizes (i - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at size
    obtain ⟨z, hz⟩ := card_eq_one.mp size
    have mem : z ∈ exteriorBall D (f 0) T i \ exteriorBall D (f 0) T (i - 1) := by simp [hz]
    obtain ⟨hzi, hzt⟩ := mem_sdiff.mp mem
    obtain ⟨zt, d, hd, wd⟩ := mem_exteriorBall.mp hzi
    have nz : z ∉ S := by
      intro h
      rw [← first] at h
      exact hzt (exteriorBall_mono (by omega) h)
    obtain ⟨j, _, hj, fw, bw⟩ := routes z zt nz
    have zj : z ∈ cycleLayer D q (f 0) j := mem_cycleLayer.mpr ⟨fw, bw⟩
    have ji := layer_minimal hf hj zj wd
    have eq : j = i := by
      by_contra ne
      exact hzt (mem_exteriorBall.mpr ⟨zt, j, by omega, fw⟩)
    have all : cycleLayer D q (f 0) i = {f i, z} := by
      apply Subset.antisymm
      · intro u hu
        by_cases ut : u ∈ T
        · have m : u ∈ exteriorBall D (f 0) T i \ exteriorBall D (f 0) T (i - 1) := by
            refine mem_sdiff.mpr ⟨mem_exteriorBall.mpr ⟨ut, i, le_rfl, (mem_cycleLayer.mp hu).1⟩,
              fun h => ?_⟩
            obtain ⟨_, j, hj, w⟩ := mem_exteriorBall.mp h
            have := layer_minimal hf hi hu w
            omega
          rw [hz] at m
          exact mem_insert_of_mem m
        obtain ⟨j, hj, rfl⟩ := cover_zero wrap cover ut
        have same := layer_unique hf hi hj hu (on_cycleLayer step wrap hj)
        exact mem_insert.mpr (Or.inl (congrArg f same.symm))
      exact insert_subset (on_cycleLayer step wrap hi) (singleton_subset_iff.mpr (eq ▸ zj))
    have ne : f i ≠ z := fun e => off i hi (e.symm ▸ zt)
    rw [all, card_insert_of_notMem (by simpa using ne), card_singleton]
  intro close u
  by_cases ut : u ∈ T
  · by_cases us : u ∈ S
    · refine ⟨k + 1, lo, mem_cycleLayer.mpr ⟨?_, ?_⟩⟩
      · exact hasWalk_append (from_first step hk) (show hasWalk D 1 _ _ from ⟨_, hr u us, rfl⟩)
      rw [show q + 1 - (k + 1) = q - k by omega]
      exact close u (hr u us)
    obtain ⟨i, _, hi, fw, bw⟩ := routes u ut us
    exact ⟨i, hi, mem_cycleLayer.mpr ⟨fw, bw⟩⟩
  obtain ⟨j, hj, rfl⟩ := cover_zero wrap cover ut
  exact ⟨j, hj, on_cycleLayer step wrap hj⟩

omit [DecidableEq V] [Fintype V] in
lemma before_last {u x : V} {n : ℕ} (w : hasWalk D (n + 1) u x) :
    ∃ y, hasWalk D n u y ∧ D y x := by
  induction n generalizing u with
  | zero =>
    obtain ⟨y, e, w⟩ := w
    change y = x at w
    exact ⟨u, rfl, w ▸ e⟩
  | succ n ih =>
    obtain ⟨v, ev, path⟩ := w
    obtain ⟨y, w, e⟩ := ih path
    exact ⟨y, ⟨_, ev, w⟩, e⟩

omit [DecidableEq V] [Fintype V] in
/-- The unique incoming arcs of a singleton chain force the last
k steps of every sufficiently long walk to its endpoint. -/
lemma strip_chain (L : Finset V) (f : V → V)
    (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (col : ∀ i ∈ L, ∀ j, D j (f i) → j = i)
    {s x u : V} {k n : ℕ} (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (w : hasWalk D (n + k) u x) : hasWalk D n u s := by
  induction k generalizing x with
  | zero =>
    change x = s at chain
    exact chain ▸ w
  | succ k ih =>
    obtain ⟨v, ⟨hv, e⟩, path⟩ := chain
    obtain ⟨y, wy, hy⟩ := before_last (n := n + k) w
    have eq := col v hv y (by rw [(row v hv x).mp e]; exact hy)
    exact ih path (eq ▸ wy)

/-- A chain ending in a sufficiently large row forces a common
shortest-cycle root. The chain itself is retained for further use. -/
theorem tight_chain [DecidableRel D] (hf : IsQFree D q) (hm : Fintype.card V = 2 * q + 2)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ x y, D x y → hasWalk D q y x) (incoming : ∀ y, ∃ x, D x y)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    (f : V → V) (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (col : ∀ i ∈ L, ∀ j, D j (f i) → j = i)
    {k : ℕ} (hk : k ≤ q) {x s : V} (hs : s ∉ L.image f)
    (hw : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (big : k + 3 ≤ (outN D x).card) :
    (outN D x).card = k + 3 ∧
      (∀ i, k + 1 < i → i ≤ q → (cycleLayer D q s i).card = 2) ∧
      (∀ u, ∃ i ≤ q, u ∈ cycleLayer D q s i) := by
  obtain ⟨a, ha⟩ := incoming s
  have hbranch : 1 < (outN D a).card := by
    by_contra! h
    have hl := (mem a).mpr h
    exact hs (mem_image.mpr ⟨a, hl, (row a hl _).mp ha⟩)
  obtain ⟨p, hp, h0, he, step⟩ := index_return ha (ret a s ha)
  have same (l : ℕ) (y : V) (hl : l ≤ q) (w : hasWalk (fun a b => b ∈ L ∧ D b a) l y s) :
      p l = y := by
    induction l generalizing y with
    | zero => exact h0.trans (show y = s from w).symm
    | succ l ih =>
      obtain ⟨u, ⟨hu, huy⟩, path⟩ := w
      have hpu := step l (by omega)
      rw [ih u (by omega) path] at hpu
      exact ((row u hu _).mp hpu).symm.trans ((row u hu _).mp huy)
  have res := beyond_spacing hf sep rev p step he hk (by rwa [hp]) hm
  rw [same k x hk hw, h0] at res
  have eq := le_antisymm res.1 big
  obtain ⟨width, all⟩ := res.2 eq
  refine ⟨eq, width, all ?_⟩
  intro u hu
  apply strip_chain L f row col hw
  rw [Nat.sub_add_cancel hk]
  exact ret _ _ hu

/-- Summing the forced chain lengths costs exactly one per singleton.
A larger excess forces at least one sharp row. -/
theorem find_tight_chain [DecidableRel D] (hf : IsQFree D q) (hm : Fintype.card V = 2 * q + 2)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ x y, D x y → hasWalk D q y x) (incoming : ∀ y, ∃ x, D x y)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    (f : V → V) (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (col : ∀ i ∈ L, ∀ j, D j (f i) → j = i)
    (hl : L.card < q) (cost : L.card < ∑ i, ((outN D i).card - 2)) :
    ∃ s x k, k ≤ L.card ∧ s ∉ L.image f ∧ hasWalk (fun a b => b ∈ L ∧ D b a) k x s ∧
      (outN D x).card = k + 3 ∧
      (∀ i, k + 1 < i → i ≤ q → (cycleLayer D q s i).card = 2) ∧
      (∀ u, ∃ i ≤ q, u ∈ cycleLayer D q s i) := by
  obtain ⟨d, bound, _, _, chain, total⟩ := chain_lengths hf L hl.le f row col
  have big : ∃ x, d x + 3 ≤ (outN D x).card := by
    by_contra! small
    let e := fun i => (outN D i).card - 2
    have sum : ∑ i ∈ Lᶜ, e i = ∑ i, e i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have := (mem i).mp (notMem_compl.mp hi)
      exact Nat.sub_eq_zero_of_le (by omega)
    apply cost.not_ge
    change (∑ i, e i) ≤ _
    rw [← sum, ← total]
    exact sum_le_sum fun i _ => by unfold e; have := small i; omega
  obtain ⟨x, hx⟩ := big
  obtain ⟨s, hs, w⟩ := chain x
  exact ⟨s, x, d x, bound x, hs, w, tight_chain hf hm sep rev ret incoming L mem f row col
    ((bound x).trans hl.le) hs w hx⟩

omit [DecidableEq V] [Fintype V] in
lemma follow_chain (L : Finset V) {k : ℕ} {x s u : V}
    (row : ∀ i ∈ L, ∀ j z, D i j → D i z → j = z)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (w : hasWalk D k s u) : x = u := by
  induction k generalizing x u with
  | zero => exact (show x = s from chain).trans (show s = u from w)
  | succ d ih =>
    obtain ⟨r, ⟨hr, er⟩, pw⟩ := chain
    obtain ⟨t, wt, et⟩ := before_last w
    have he := ih pw wt
    exact row r hr _ _ er (he.symm ▸ et)

omit [DecidableEq V] [Fintype V] in
private lemma inside_chain (L : Finset V) {k : ℕ} {x s : V}
    (row : ∀ i ∈ L, ∀ j z, D i j → D i z → j = z)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    {i : ℕ} (hi : i < k) {u : V} (w : hasWalk D i s u) : u ∈ L := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    obtain ⟨a, ⟨ha, _⟩, path⟩ := chain
    by_cases eq : i = k
    · subst i
      exact (follow_chain L row path w) ▸ ha
    exact ih path (by omega)

omit [DecidableEq V] in
lemma after_chain [DecidableRel D] (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x u z : V} {k i : ℕ} (hu : u ∉ L) (hz : D u z) (nz : z ≠ s)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (fw : hasWalk D i s z) : k < i := by
  have ip : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega] at fw
    exact nz (show s = z from fw).symm
  by_contra! le
  rw [show i = (i - 1) + 1 by omega] at fw
  obtain ⟨a, wa, ea⟩ := before_last fw
  have row (b : V) (hb : b ∈ L) (j l : V) (e : D b j) (e' : D b l) : j = l :=
    card_le_one.mp ((mem b).mp hb) _ (mem_outN.mpr e) _ (mem_outN.mpr e')
  have ha := inside_chain L row chain (by omega : i - 1 < k) wa
  have na : a ≠ u := fun e => hu (e ▸ ha)
  obtain ⟨t, et, nt⟩ := sep a u na
  exact nt ((row a ha _ _ ea et) ▸ hz)

omit [DecidableEq V] in
lemma last_layer_iff {s u : V} (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i)
    (hf : IsQFree D q) : u ∈ cycleLayer D q s q ↔ D u s := by
  constructor
  · intro h
    have w := (mem_cycleLayer.mp h).2
    rw [show q + 1 - q = 1 by omega] at w
    obtain ⟨v, e, path⟩ := w
    exact (show v = s from path) ▸ e
  intro e
  obtain ⟨i, hi, h⟩ := all u
  have eq : i = q := by
    by_contra ne
    exact hf _ (by omega) (by omega) s (hasWalk_append (mem_cycleLayer.mp h).1
      (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩))
  rw [eq] at h
  exact h

omit [DecidableEq V] in
/-- A predecessor of the common root can avoid the root and reach a
different predecessor in at most q - k steps. The first k non-root
layers are inaccessible since each has a unique incoming arc. -/
theorem alternate_predecessor [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i)
    {u : V} (hu : D u s) :
    ∃ v, D v s ∧ u ≠ v ∧ ∃ d, 1 ≤ d ∧ d ≤ q - k ∧ hasWalk D d u v := by
  have diff : 1 < (outN D u).card := lt_of_not_ge (fun h => pred u hu ((mem u).mpr h))
  obtain ⟨p, hp, r, hr, ne⟩ := one_lt_card.mp diff
  obtain ⟨z, hz, nz⟩ : ∃ z, D u z ∧ z ≠ s := by
    by_cases e : p = s
    · exact ⟨r, mem_outN.mp hr, fun h => ne (e.trans h.symm)⟩
    exact ⟨p, mem_outN.mp hp, e⟩
  obtain ⟨i, hi, hzi⟩ := all z
  obtain ⟨fw, bw⟩ := mem_cycleLayer.mp hzi
  have lo := after_chain sep L mem (pred u hu) hz nz chain fw
  rw [show q + 1 - i = (q - i) + 1 by omega] at bw
  obtain ⟨v, wv, ev⟩ := before_last bw
  have w : hasWalk D (q - i + 1) u v := ⟨_, hz, wv⟩
  exact ⟨v, ev, fun e => hf _ (by omega) (by omega) _ (e ▸ w),
    q - i + 1, by omega, by omega, w⟩

omit [DecidableEq V] in
/-- When there are just two final vertices the two alternate walks
close up, bounding the length of the initial singleton chain. Neither
final vertex can point to the other when the chain is nonempty. -/
theorem short_chain [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i)
    (last : (cycleLayer D q s q).card = 2) :
    2 * k + 1 ≤ q ∧ (0 < k → ∀ a b, D a s → D b s → ¬ D a b) := by
  classical
  have reach (a b : V) (ha : D a s) (hb : D b s) (ne : a ≠ b) :
      ∃ d, 1 ≤ d ∧ d ≤ q - k ∧ hasWalk D d a b := by
    obtain ⟨v, ev, nv, paths⟩ := alternate_predecessor hf sep L mem pred chain all ha
    have sub : ({a, b} : Finset V) ⊆ cycleLayer D q s q :=
      insert_subset ((last_layer_iff all hf).mpr ha)
        (singleton_subset_iff.mpr ((last_layer_iff all hf).mpr hb))
    have eq : ({a, b} : Finset V) = cycleLayer D q s q :=
      eq_of_subset_of_card_le sub (by simp [last, ne])
    have there := (last_layer_iff all hf).mpr ev
    rw [← eq] at there
    have vb := mem_singleton.mp ((mem_insert.mp there).resolve_left nv.symm)
    exact vb ▸ paths
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (by omega : 1 < (cycleLayer D q s q).card)
  have ea := (last_layer_iff all hf).mp ha
  have eb := (last_layer_iff all hf).mp hb
  obtain ⟨d, hd, ld, w⟩ := reach a b ea eb ne
  obtain ⟨n, hn, ln, z⟩ := reach b a eb ea ne.symm
  constructor
  · by_contra! bad
    exact hf _ (by omega) (by omega) _ (hasWalk_append w z)
  intro pos u v eu ev e
  have une : v ≠ u := by
    intro he
    exact isQFree_irrefl (by omega) hf u (he ▸ e)
  obtain ⟨r, _, lr, wr⟩ := reach v u ev eu une
  exact hf (r + 1) (by omega) (by omega) _ ⟨_, e, wr⟩

/-- A graph whose arcs lie on shortest cycles and whose outgoing
neighborhoods are incomparable cannot have just one spare vertex. -/
theorem not_one_spare (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (ret : ∀ x y, D x y → hasWalk D q y x)
    (hm : Fintype.card V = q + 2) : False := by
  classical
  have one (a b c : V) (h : D a b) (h' : D a c) : b = c := by
    by_contra ne
    have := order_of_branch hf (by omega) sep h h' ne (ret _ _ h)
    omega
  obtain ⟨a, _, b, _, ne⟩ := one_lt_card.mp (by rw [card_univ]; omega :
    1 < (univ : Finset V).card)
  obtain ⟨c, e, _⟩ := sep a b ne
  obtain ⟨p, _, _, wrap, step⟩ := index_return e (ret _ _ e)
  obtain ⟨T, size, off, cover⟩ := cycle_data hf p step wrap
  obtain ⟨u, hu⟩ := card_eq_one.mp (by omega : T.card = 1)
  subst T
  have nu (i : ℕ) (hi : i ≤ q) : p i ≠ u := fun h => off i hi (mem_singleton.mpr h)
  obtain ⟨v, ev, _⟩ := sep u (p 0) (nu 0 (by omega)).symm
  have nv : v ∉ ({u} : Finset V) := by
    intro h
    rw [mem_singleton.mp h] at ev
    exact isQFree_irrefl (by omega) hf u ev
  obtain ⟨i, hi, rfl⟩ := cover v nv
  obtain ⟨z, ez, nz⟩ := sep (p i) u (nu i hi)
  exact nz ((one _ _ _ (step i (by omega)) ez) ▸ ev)

omit [DecidableEq V] in
/-- A chain of length q - 1 would leave q + 2 vertices all pointing
to the common root. Removing the root and its chain preserves every
return walk of an internal edge and both outgoing differences. -/
theorem not_long_chain [DecidableRel D] (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (ret : ∀ x y, D x y → hasWalk D q y x)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i)
    (degree : (outN D x).card = k + 3) (long : k + 1 = q) : False := by
  classical
  let H := inN D s
  have contain (u z : V) (hu : u ∉ L) (e : D u z) (ns : z ≠ s) : z ∈ H := by
    obtain ⟨i, hi, lay⟩ := all z
    have lo := after_chain sep L mem hu e ns chain (mem_cycleLayer.mp lay).1
    rw [show i = q by omega] at lay
    exact mem_inN.mpr ((last_layer_iff all hf).mp lay)
  have sx : hasWalk D k s x := by
    suffices ∀ n y, hasWalk (fun a b => b ∈ L ∧ D b a) n y s → hasWalk D n s y from
      this _ _ chain
    intro n y
    induction n generalizing y with
    | zero => exact fun h => (show y = s from h).symm
    | succ n ih =>
      rintro ⟨z, ⟨_, ez⟩, path⟩
      exact hasWalk_append (ih _ path) (show hasWalk D 1 _ _ from ⟨_, ez, rfl⟩)
  have eq : H = outN D x := by
    ext z
    constructor
    · intro hz
      have fw := (mem_cycleLayer.mp ((last_layer_iff all hf).mpr (mem_inN.mp hz))).1
      rw [← long] at fw
      obtain ⟨u, wu, eu⟩ := before_last fw
      have row (b : V) (hb : b ∈ L) (j l : V) (e : D b j) (e' : D b l) : j = l :=
        card_le_one.mp ((mem b).mp hb) _ (mem_outN.mpr e) _ (mem_outN.mpr e')
      exact mem_outN.mpr ((follow_chain L row chain wu).symm ▸ eu)
    intro hz
    have nx : x ∉ L := fun h => by have := (mem x).mp h; omega
    refine contain x z nx (mem_outN.mp hz) ?_
    intro he
    subst z
    exact hf _ (by omega) (by omega) _ (hasWalk_append sx
      (show hasWalk D 1 _ _ from ⟨_, mem_outN.mp hz, rfl⟩))
  let E := fun a b : H => D a.1 b.1
  have diff (u v : H) (hne : u ≠ v) : ∃ z, E u z ∧ ¬ E v z := by
    obtain ⟨z, ez, nz⟩ := sep u.1 v.1 (fun h => hne (Subtype.ext h))
    have ns : z ≠ s := fun h => nz (h.symm ▸ mem_inN.mp v.2)
    exact ⟨⟨z, contain _ _ (pred _ (mem_inN.mp u.2)) ez ns⟩, ez, nz⟩
  have lift (n : ℕ) (hn : n ≤ q) (u v : H) (w : hasWalk D n u.1 v.1) :
      hasWalk E n u v := by
    induction n generalizing u with
    | zero => exact Subtype.ext w
    | succ n ih =>
      obtain ⟨z, ez, path⟩ := w
      have ns : z ≠ s := by
        rintro rfl
        exact hf _ (by omega) (by omega) _ (hasWalk_append path
          (show hasWalk D 1 _ _ from ⟨_, mem_inN.mp v.2, rfl⟩))
      have zh := contain _ _ (pred _ (mem_inN.mp u.2)) ez ns
      exact ⟨⟨z, zh⟩, ez, ih (by omega) _ path⟩
  apply not_one_spare hq (isQFree_subtype hf (fun u => u ∈ H)) diff
    (fun u v e => lift q le_rfl v u (ret _ _ e))
  change Fintype.card H = _
  rw [Fintype.card_coe, eq, degree]
  omega

omit [DecidableEq V] in
/-- Every tight chain has length at most half the cutoff rounded down
after subtracting one. This also excludes the one exceptional case
in which the final layer would be the initial successors themselves. -/
theorem tight_length [DecidableRel D] (hq : 3 ≤ q) (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (ret : ∀ x y, D x y → hasWalk D q y x)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (hk : k < q) (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (degree : (outN D x).card = k + 3)
    (width : ∀ i, k + 1 < i → i ≤ q → (cycleLayer D q s i).card = 2)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i) :
    2 * k + 1 ≤ q ∧ (inN D s).card = 2 ∧
      (0 < k → ∀ a b, D a s → D b s → ¬ D a b) := by
  have lo : k + 1 < q := by
    by_contra! h
    exact not_long_chain hq hf sep ret L mem pred chain all degree (by omega)
  have last := width q lo le_rfl
  obtain ⟨bound, no⟩ := short_chain hf sep L mem pred chain all last
  have eq : inN D s = cycleLayer D q s q := by
    ext v
    rw [mem_inN, last_layer_iff all hf]
  exact ⟨bound, eq.symm ▸ last, no⟩

omit [DecidableEq V] in
/-- If the two predecessors are adjacent, every additional successor
of the second predecessor is already a successor of the common root. -/
theorem horizontal_successors [DecidableRel D] (hf : IsQFree D q)
    {s a b : V} (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i)
    (last : (inN D s).card = 2) (ha : D a s) (hb : D b s) (edge : D a b) :
    ∀ z, D b z → z ≠ s → D s z := by
  classical
  intro z e ne
  obtain ⟨i, hi, lay⟩ := all z
  obtain ⟨fw, bw⟩ := mem_cycleLayer.mp lay
  have pos : 0 < i := by
    by_contra! lt
    rw [show i = 0 by omega] at fw
    exact ne (show s = z from fw).symm
  rw [show q + 1 - i = q - i + 1 by omega] at bw
  obtain ⟨u, wu, hu⟩ := before_last bw
  have nub : u ≠ b := by
    intro h
    subst u
    exact hf (q - i + 1) (by omega) (by omega) _ ⟨_, e, wu⟩
  have sub : ({a, b} : Finset V) ⊆ inN D s :=
    insert_subset (mem_inN.mpr ha) (singleton_subset_iff.mpr (mem_inN.mpr hb))
  have nab : a ≠ b := by intro h; subst b; exact isQFree_irrefl (by omega) hf a edge
  have eq : ({a, b} : Finset V) = inN D s := eq_of_subset_of_card_le sub (by simp [last, nab])
  have ua : u = a := by
    have h := mem_inN.mpr hu
    rw [← eq, mem_insert, mem_singleton] at h
    exact h.resolve_right nub
  subst u
  have one : i = 1 := by
    by_contra bad
    exact hf (q - i + 1 + 1) (by omega) (by omega) _ ⟨_, edge, _, e, wu⟩
  rw [one] at fw
  obtain ⟨v, ev, hv⟩ := fw
  exact (show v = z from hv) ▸ ev

omit [DecidableEq V] in
/-- If the final two layers have width two and there is no edge
within the last layer, the two penultimate rows are singletons. -/
theorem singleton_predecessors [DecidableRel D] (hf : IsQFree D q)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    {s : V} (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i)
    (last : (inN D s).card = 2) (pen : (cycleLayer D q s (q - 1)).card = 2)
    (no : ∀ a b, D a s → D b s → ¬ D a b) :
    ∀ a, D a s → ∃ v, D v a ∧ (inN D a).card = 1 ∧ (outN D v).card = 1 := by
  classical
  have pre (u v : V) (hu : D u s) (e : D v u) : v ∈ cycleLayer D q s (q - 1) := by
    obtain ⟨i, hi, lay⟩ := all v
    have w := hasWalk_append (mem_cycleLayer.mp lay).1 (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)
    have len := layer_minimal hf le_rfl ((last_layer_iff all hf).mpr hu) w
    have ne : i ≠ q := by
      intro eq
      rw [eq] at lay
      exact no v u ((last_layer_iff all hf).mp lay) hu e
    rwa [show q - 1 = i by omega]
  intro a ha
  obtain ⟨p, hp, r, hr, hpr⟩ := one_lt_card.mp (by omega : 1 < (inN D s).card)
  obtain ⟨b, hb, ne⟩ : ∃ b, D b s ∧ a ≠ b := by
    by_cases h : a = p
    · exact ⟨r, mem_inN.mp hr, h ▸ hpr⟩
    exact ⟨p, mem_inN.mp hp, h⟩
  obtain ⟨v, hv, _⟩ := rev a b ne
  obtain ⟨z, hz, nz⟩ := rev b a ne.symm
  have sub : insert z (inN D a) ⊆ cycleLayer D q s (q - 1) :=
    insert_subset (pre b z hb hz) (fun u h => pre a u ha (mem_inN.mp h))
  have size := card_le_card sub
  rw [card_insert_of_notMem (fun h => nz (mem_inN.mp h)), pen] at size
  have pos := card_pos.mpr (show (inN D a).Nonempty from ⟨v, mem_inN.mpr hv⟩)
  refine ⟨v, hv, by omega, ?_⟩
  have eq : outN D v = {a} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_outN.mpr hv))
    intro c hc
    apply mem_singleton.mpr
    by_contra nc
    obtain ⟨y, hy, ny⟩ := rev a c (Ne.symm nc)
    have same := card_le_one.mp (by omega : (inN D a).card ≤ 1)
      _ (mem_inN.mpr hy) _ (mem_inN.mpr hv)
    exact ny (same.symm ▸ mem_outN.mp hc)
  rw [eq, card_singleton]

omit [DecidableEq V] in
lemma next_layer (s : V) {u : V} {i : ℕ} (hi : i < q)
    (h : u ∈ cycleLayer D q s i) : ∃ v ∈ cycleLayer D q s (i + 1), D u v := by
  obtain ⟨fw, bw⟩ := mem_cycleLayer.mp h
  rw [show q + 1 - i = q + 1 - (i + 1) + 1 by omega] at bw
  obtain ⟨v, e, w⟩ := bw
  exact ⟨v, mem_cycleLayer.mpr ⟨hasWalk_append fw (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩), w⟩, e⟩

omit [DecidableEq V] in
private lemma forced_layer [DecidableRel D]
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    {s : V} {i : ℕ} (hi : i < q) (size : (cycleLayer D q s i).card = 2)
    (next : (cycleLayer D q s (i + 1)).card = 2)
    (prev : ∀ a ∈ cycleLayer D q s (i + 1), ∀ u, D u a → u ∈ cycleLayer D q s i) :
    ∀ u ∈ cycleLayer D q s i, (outN D u).card ≤ 1 := by
  classical
  intro u hu
  obtain ⟨a, ha, e⟩ := next_layer s hi hu
  obtain ⟨p, hp, r, hr, hpr⟩ := one_lt_card.mp (by omega :
    1 < (cycleLayer D q s (i + 1)).card)
  obtain ⟨b, hb, ne⟩ : ∃ b ∈ cycleLayer D q s (i + 1), a ≠ b := by
    by_cases he : a = p
    · exact ⟨r, hr, he ▸ hpr⟩
    exact ⟨p, hp, he⟩
  obtain ⟨z, hz, nz⟩ := rev b a ne.symm
  have sub : insert z (inN D a) ⊆ cycleLayer D q s i :=
    insert_subset (prev b hb z hz) (fun y h => prev a ha y (mem_inN.mp h))
  have bound := card_le_card sub
  rw [card_insert_of_notMem (fun h => nz (mem_inN.mp h)), size] at bound
  have only (c : V) (hc : c ∈ outN D u) : c = a := by
    by_contra nc
    obtain ⟨y, hy, ny⟩ := rev a c (Ne.symm nc)
    have same := card_le_one.mp (by omega : (inN D a).card ≤ 1)
      _ (mem_inN.mpr hy) _ (mem_inN.mpr e)
    exact ny (same.symm ▸ mem_outN.mp hc)
  exact card_le_one.mpr fun c hc d hd => (only c hc).trans (only d hd).symm

omit [DecidableEq V] in
/-- The last two vertices cannot re-enter the last k layers. Such
a return, followed by the route to a predecessor and the alternate
walk back to its partner, would be a short closed walk. -/
theorem terminal_exclusion [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i) (last : (inN D s).card = 2)
    {a z : V} {i : ℕ} (hi : i ≤ q) (lo : q < i + k)
    (ha : D a s) (hz : z ∈ cycleLayer D q s i) : ¬ D a z := by
  classical
  intro e
  have bw := (mem_cycleLayer.mp hz).2
  rw [show q + 1 - i = q - i + 1 by omega] at bw
  obtain ⟨b, w, hb⟩ := before_last bw
  obtain ⟨c, hc, nc, d, hdp, hd, wd⟩ := alternate_predecessor hf sep L mem pred chain all hb
  have ab : a ≠ b := by
    intro h
    subst b
    exact hf (q - i + 1) (by omega) (by omega) _ ⟨_, e, w⟩
  have sub : ({a, b} : Finset V) ⊆ inN D s :=
    insert_subset (mem_inN.mpr ha) (singleton_subset_iff.mpr (mem_inN.mpr hb))
  have eq : ({a, b} : Finset V) = inN D s := eq_of_subset_of_card_le sub (by simp [last, ab])
  have ca : c = a := by
    have h := mem_inN.mpr hc
    rw [← eq, mem_insert, mem_singleton] at h
    exact h.resolve_right nc.symm
  subst c
  exact hf _ (by omega) (by omega) _ (hasWalk_append
    (show hasWalk D (q - i + 1) a b from ⟨_, e, w⟩) wd)

omit [DecidableEq V] in
/-- Propagate forced singleton rows backwards through all of the last
k levels that still have width two. -/
theorem late_singletons [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (width : ∀ i, k + 1 < i → i ≤ q → (cycleLayer D q s i).card = 2)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i) (last : (inN D s).card = 2)
    {i : ℕ} (lo : k + 1 < i) (hi : i < q) (near : q ≤ i + k) :
    cycleLayer D q s i ⊆ L := by
  have aux (n j : ℕ) (lo' : k + 1 < j) (hi' : j < q) (near' : q ≤ j + k)
      (lim : q ≤ j + n) : cycleLayer D q s j ⊆ L := by
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
      suffices prev : ∀ a ∈ cycleLayer D q s (j + 1), ∀ u, D u a → u ∈ cycleLayer D q s j by
        exact fun u hu => (mem u).mpr (forced_layer rev hi' (width j lo' hi'.le)
          (width (j + 1) (by omega) hi') prev u hu)
      intro a ha u e
      obtain ⟨l, hl, hu⟩ := all u
      have len := layer_minimal hf hi' ha (hasWalk_append (mem_cycleLayer.mp hu).1
        (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩))
      by_cases eq : l = j
      · exact eq ▸ hu
      by_cases top : l = q
      · rw [top] at hu
        exact (terminal_exclusion hf sep L mem pred chain all last hi' (by omega)
          ((last_layer_iff all hf).mp hu) ha e).elim
      have hs := ih l (by omega) (by omega) (by omega) (by omega) hu
      obtain ⟨v, hv, ev⟩ := next_layer s (by omega : l < q) hu
      have same := card_le_one.mp ((mem u).mp hs) _ (mem_outN.mpr e) _ (mem_outN.mpr ev)
      subst v
      have := layer_unique hf hi' (by omega : l + 1 ≤ q) ha hv
      omega
  exact aux k i lo hi near near

/-- Count singleton tails in disjoint early and late distance layers.
In particular 3k ≤ |L| whenever q ≥ 2k + 2. -/
theorem singleton_count [DecidableRel D] (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    {s x : V} {k : ℕ} (hk : k + 2 ≤ q) (pred : ∀ u, D u s → u ∉ L)
    (chain : hasWalk (fun a b => b ∈ L ∧ D b a) k x s)
    (width : ∀ i, k + 1 < i → i ≤ q → (cycleLayer D q s i).card = 2)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q s i) (last : (inN D s).card = 2) :
    k + 2 * min k (q - (k + 2)) ≤ L.card := by
  classical
  let F := cycleLayer D q s
  let t := min k (q - (k + 2))
  let J := Ico (q - t) q
  have tk : t ≤ k := min_le_left _ _
  have tq : t ≤ q - (k + 2) := min_le_right _ _
  have exists_layer (i : ℕ) (hi : i ≤ q) : (F i).Nonempty := by
    induction i with
    | zero =>
      obtain ⟨j, hj, hs⟩ := all s
      have eq : j = 0 := by
        by_contra h
        exact hf j (by omega) hj _ (mem_cycleLayer.mp hs).1
      exact ⟨s, eq ▸ hs⟩
    | succ i ih =>
      obtain ⟨u, hu⟩ := ih (by omega)
      obtain ⟨v, hv, _⟩ := next_layer s hi hu
      exact ⟨v, hv⟩
  have disj (i j : ℕ) (hi : i ≤ q) (hj : j ≤ q) (ne : i ≠ j) : Disjoint (F i) (F j) :=
    disjoint_left.mpr fun _ hu hv => ne (layer_unique hf hi hj hu hv)
  have early : (range k).biUnion F ⊆ L := by
    intro u hu
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hu
    have row (b : V) (hb : b ∈ L) (j l : V) (e : D b j) (e' : D b l) : j = l :=
      card_le_one.mp ((mem b).mp hb) _ (mem_outN.mpr e) _ (mem_outN.mpr e')
    exact inside_chain L row chain (mem_range.mp hi) (mem_cycleLayer.mp hm).1
  have late : J.biUnion F ⊆ L := by
    intro u hu
    obtain ⟨i, hi, hm⟩ := mem_biUnion.mp hu
    obtain ⟨lo, up⟩ := mem_Ico.mp hi
    exact late_singletons hf sep rev L mem pred chain width all last (by omega) up (by omega) hm
  have separate : Disjoint ((range k).biUnion F) (J.biUnion F) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i, hi, hmi⟩ := mem_biUnion.mp hu
    obtain ⟨j, hj, hmj⟩ := mem_biUnion.mp hv
    obtain ⟨lo, up⟩ := mem_Ico.mp hj
    have := mem_range.mp hi
    exact disjoint_left.mp (disj i j (by omega) up.le (by omega)) hmi hmj
  have size1 : k ≤ ((range k).biUnion F).card := by
    rw [card_biUnion (fun i hi j hj ne => disj i j (by have := mem_range.mp hi; omega)
      (by have := mem_range.mp hj; omega) ne)]
    calc
      k = ∑ _i ∈ range k, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => card_pos.mpr (exists_layer i (by
        have := mem_range.mp hi; omega))
  have size2 : (J.biUnion F).card = 2 * t := by
    rw [card_biUnion (fun i hi j hj ne => disj i j (mem_Ico.mp hi).2.le (mem_Ico.mp hj).2.le ne)]
    calc
      _ = ∑ _i ∈ J, 2 := sum_congr rfl fun i hi => by
        obtain ⟨lo, up⟩ := mem_Ico.mp hi
        exact width i (by omega) up.le
      _ = _ := by
        rw [sum_const, smul_eq_mul, Nat.card_Ico, Nat.sub_sub_self (by omega : t ≤ q), mul_comm]
  have total := card_le_card (union_subset early late)
  rw [card_union_of_disjoint separate, size2] at total
  change k + 2 * t ≤ _
  omega

/-- With no singleton rows the degrees are at most three. Each
degree-three row has two predecessors a and b with a pointing to b,
and the two predecessor pairs of a and b overlap at one vertex p.
Every successor of b apart from the root is a successor of the root. -/
theorem no_singletons [DecidableRel D] (hq : 3 ≤ q) (hf : IsQFree D q)
    (hm : Fintype.card V = 2 * q + 2)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ x y, D x y → hasWalk D q y x)
    (out : ∀ v, 2 ≤ (outN D v).card) (inc : ∀ v, 2 ≤ (inN D v).card) (x : V) :
    (outN D x).card ≤ 3 ∧
    ((outN D x).card = 3 →
      (∀ v, ∃ i ≤ q, v ∈ cycleLayer D q x i) ∧
      (∀ i, 1 < i → i ≤ q → (cycleLayer D q x i).card = 2) ∧
      ∃ a b p r, a ≠ b ∧ p ≠ r ∧ inN D x = {a, b} ∧ inN D a = {p, r} ∧
        inN D b = {a, p} ∧ (∀ z, D b z → z ≠ x → D x z)) := by
  classical
  obtain ⟨u, hu⟩ := card_pos.mp (by have := inc x; omega : 0 < (inN D x).card)
  have e := mem_inN.mp hu
  obtain ⟨f, fq, f0, wrap, step⟩ := index_return e (ret _ _ e)
  have branch : 1 < (outN D (f q)).card := by rw [fq]; exact out _
  have res := beyond_spacing hf sep rev f step wrap (Nat.zero_le q) branch hm
  rw [f0] at res
  refine ⟨res.1, fun degree => ?_⟩
  obtain ⟨width, through⟩ := res.2 degree
  have all := through (fun v h => ret x v h)
  refine ⟨all, width, ?_⟩
  have last : (inN D x).card = 2 := by
    have eq : inN D x = cycleLayer D q x q := by
      ext v
      rw [mem_inN, last_layer_iff all hf]
    rw [eq]
    exact width _ (by omega) le_rfl
  have pen : (cycleLayer D q x (q - 1)).card = 2 := width _ (by omega) (by omega)
  have horiz : ∃ a b, D a x ∧ D b x ∧ D a b := by
    by_contra! h
    obtain ⟨v, _, _, size⟩ := singleton_predecessors hf rev all last pen h u e
    have := out v
    omega
  obtain ⟨a, b, ha, hb, ab⟩ := horiz
  have ne : a ≠ b := by intro h; subst b; exact isQFree_irrefl (by omega) hf a ab
  have top : inN D x = {a, b} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset (mem_inN.mpr ha) (singleton_subset_iff.mpr (mem_inN.mpr hb)))
    (by simp [ne, last]))
  have prev (v z : V) (hv : D v x) (ez : D z v) :
      z ∈ cycleLayer D q x (q - 1) ∨ z = a ∨ z = b := by
    obtain ⟨i, hi, hz⟩ := all z
    have w := hasWalk_append (mem_cycleLayer.mp hz).1 (show hasWalk D 1 _ _ from ⟨_, ez, rfl⟩)
    have len := layer_minimal hf le_rfl ((last_layer_iff all hf).mpr hv) w
    by_cases eq : i = q
    · rw [eq] at hz
      have h := mem_inN.mpr ((last_layer_iff all hf).mp hz)
      rw [top, mem_insert, mem_singleton] at h
      exact Or.inr h
    left
    rwa [show q - 1 = i by omega]
  have lower : inN D a = cycleLayer D q x (q - 1) := by
    apply eq_of_subset_of_card_le _ (by rw [pen]; exact inc _)
    intro z hz
    have ez := mem_inN.mp hz
    rcases prev a z ha ez with h | rfl | rfl
    · exact h
    · exact (isQFree_irrefl (by omega) hf _ ez).elim
    exact (isQFree_asym (by omega) hf ab ez).elim
  have mid (z : V) (ez : D z b) (nz : z ≠ a) : z ∈ inN D a := by
    rw [lower]
    rcases prev b z hb ez with h | h | h
    · exact h
    · exact (nz h).elim
    exact (isQFree_irrefl (by omega) hf b (h ▸ ez)).elim
  obtain ⟨r, er, nr⟩ := rev a b ne
  obtain ⟨p, ep, np⟩ : ∃ p, D p b ∧ p ≠ a := by
    obtain ⟨c, hc, d, hd, cd⟩ := one_lt_card.mp (inc b)
    by_cases h : c = a
    · exact ⟨d, mem_inN.mp hd, fun he => cd (h.trans he.symm)⟩
    exact ⟨c, mem_inN.mp hc, h⟩
  have pr : p ≠ r := fun h => nr (h ▸ ep)
  have pair : inN D a = {p, r} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset (mid p ep np) (singleton_subset_iff.mpr (mem_inN.mpr er)))
    (by rw [lower, pen]; simp [pr]))
  refine ⟨a, b, p, r, ne, pr, top, pair, ?_, horizontal_successors hf all last ha hb ab⟩
  apply Subset.antisymm _ (insert_subset (mem_inN.mpr ab) (singleton_subset_iff.mpr (mem_inN.mpr ep)))
  intro z hz
  by_cases za : z = a
  · exact mem_insert.mpr (Or.inl za)
  have h := mid z (mem_inN.mp hz) za
  rw [pair, mem_insert, mem_singleton] at h
  exact mem_insert_of_mem (mem_singleton.mpr (h.resolve_right fun eq => nr (eq ▸ mem_inN.mp hz)))

omit [DecidableEq V] in
lemma via_two {x u : V} {i : ℕ} (hi : 2 ≤ i) (iq : i ≤ q)
    (h : u ∈ cycleLayer D q x i) :
    ∃ z ∈ cycleLayer D q x 2, hasWalk D (i - 2) z u := by
  obtain ⟨fw, bw⟩ := mem_cycleLayer.mp h
  rw [show i = i - 2 + 1 + 1 by omega] at fw
  obtain ⟨v, xv, z, vz, wz⟩ := fw
  refine ⟨z, mem_cycleLayer.mpr ⟨⟨_, xv, _, vz, rfl⟩, ?_⟩, wz⟩
  rw [show q + 1 - 2 = (i - 2) + (q + 1 - i) by omega]
  exact hasWalk_append wz bw

omit [DecidableEq V] in
lemma first_layer_iff (hq : 3 ≤ q) (hf : IsQFree D q)
    {x u : V} (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q x i) :
    u ∈ cycleLayer D q x 1 ↔ D x u := by
  constructor
  · intro h
    obtain ⟨z, e, wz⟩ := (mem_cycleLayer.mp h).1
    exact (show z = u from wz) ▸ e
  intro e
  obtain ⟨i, hi, h⟩ := all u
  have le := layer_minimal hf hi h (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)
  have eq : i = 1 := by
    by_contra bad
    have w := (mem_cycleLayer.mp h).1
    rw [show i = 0 by omega] at w
    exact isQFree_irrefl (by omega) hf u ((show x = u from w) ▸ e)
  rw [eq] at h
  exact h

omit [DecidableEq V] in
/-- A vertex hitting the whole second layer within two steps and
the whole final layer within q - 1 steps needs a predecessor in the
first layer. Every later candidate would give a short closed walk. -/
lemma needs_first [DecidableRel D] (hq : 3 ≤ q) (hf : IsQFree D q)
    {x t : V} (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q x i)
    (inc : 2 ≤ (inN D t).card)
    (two : ∀ z ∈ cycleLayer D q x 2, ∃ d ≤ 2, hasWalk D d t z)
    (last : ∀ a, D a x → hasWalk D (q - 1) t a) :
    ∃ u, D x u ∧ D u t := by
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp inc
  obtain ⟨u, e, ne⟩ : ∃ u, D u t ∧ x ≠ u := by
    by_cases eq : x = a
    · exact ⟨b, mem_inN.mp hb, eq ▸ ab⟩
    exact ⟨a, mem_inN.mp ha, eq⟩
  obtain ⟨i, hi, hu⟩ := all u
  have nz : i ≠ 0 := by
    intro eq
    rw [eq] at hu
    exact ne (mem_cycleLayer.mp hu).1
  by_cases top : i = q
  · rw [top] at hu
    have w := last u ((last_layer_iff all hf).mp hu)
    exact (hf _ (by omega) (by omega) _ (hasWalk_append w
      (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩))).elim
  by_cases one : i = 1
  · rw [one] at hu
    exact ⟨u, (first_layer_iff hq hf all).mp hu, e⟩
  obtain ⟨z, hz, path⟩ := via_two (by omega) hi hu
  obtain ⟨d, hd, w⟩ := two z hz
  exact (hf _ (by omega) (by omega) _ (hasWalk_append (hasWalk_append w path)
    (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩))).elim

lemma both_last [DecidableRel D] (hq : 3 ≤ q) (hf : IsQFree D q)
    {x a b p t : V} (xt : D x t) (top : inN D x = {a, b})
    (pa : D p a) (next : inN D b = {a, p})
    (tb : hasWalk D (q - 1) t b) :
    ∀ v, D v x → hasWalk D (q - 1) t v := by
  classical
  intro v e
  have mem := mem_inN.mpr e
  rw [top, mem_insert, mem_singleton] at mem
  rcases mem with rfl | rfl
  swap
  · exact tb
  rw [show q - 1 = q - 2 + 1 by omega] at tb ⊢
  obtain ⟨u, wu, eu⟩ := before_last tb
  have h := mem_inN.mpr eu
  rw [next, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl
  · exact (hf (q - 2 + 1 + 1) (by omega) (by omega) x
      ⟨_, xt, hasWalk_append wu (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)⟩).elim
  exact hasWalk_append wu (show hasWalk D 1 _ _ from ⟨_, pa, rfl⟩)

end CycleExterior

/-- At twice the girth every maximal critical obstruction has a vertex
s sharing a shortest cycle with every other vertex. The late layers at
s have width two, and the chain of k singleton tails ends in a row of
degree k + 3 with 2k + 1 ≤ q. No assumption on disjoint cycles is necessary. -/
theorem PurePSDCriticalObstruction.exists_tight_chain {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * q + 2) :
    let _ := P.decAdj
    let L := univ.filter fun i => (outN P.adj i).card ≤ 1
    ∃ s x k, k + 2 * min k (q - (k + 2)) ≤ L.card ∧ L.card < q ∧ 2 * k + 1 ≤ q ∧
      (inN P.adj s).card = 2 ∧
      (∀ a, P.adj a s → a ∉ L) ∧
      hasWalk (fun a b => b ∈ L ∧ P.adj b a) k x s ∧
      (outN P.adj x).card = k + 3 ∧
      (∀ i, k + 1 < i → i ≤ q → (CycleExterior.cycleLayer P.adj q s i).card = 2) ∧
      (∀ u, ∃ i ≤ q, u ∈ CycleExterior.cycleLayer P.adj q s i) ∧
      (0 < k → ∀ a b, P.adj a s → P.adj b s → ¬ P.adj a b) ∧
      (0 < k → k + 2 < q → ∀ a, P.adj a s → ∃ v, P.adj v a ∧
        (inN P.adj a).card = 1 ∧ (outN P.adj v).card = 1) := by
  classical
  let _ := P.decAdj
  have hq := P.hq
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  have ret (x y : Fin m) (h : P.adj x y) : hasWalk P.adj q y x := by
    obtain ⟨u, hux, _, hyu, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc h
    have w := hasWalk_append hyu (show hasWalk P.adj 1 u x from ⟨x, hux, rfl⟩)
    rwa [show q - 1 + 1 = q by omega] at w
  have incoming (y : Fin m) : ∃ x, P.adj x y := by
    obtain ⟨x, hx⟩ := P.inN_nonempty y
    exact ⟨x, mem_inN.mp hx⟩
  have out (x : Fin m) : ∃ y, P.adj x y := by
    obtain ⟨y, hy⟩ := P.outN_nonempty x
    exact ⟨y, mem_outN.mp hy⟩
  choose f edge using out
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  have mem (i : Fin m) : i ∈ L ↔ (outN P.adj i).card ≤ 1 := by simp [L]
  have row (i : Fin m) (hi : i ∈ L) (j : Fin m) : P.adj i j ↔ f i = j := by
    constructor
    · intro h
      exact card_le_one.mp ((mem i).mp hi) _ (mem_outN.mpr (edge i)) _ (mem_outN.mpr h)
    · rintro rfl; exact edge i
  have col (i : Fin m) (hi : i ∈ L) (j : Fin m) (h : P.adj j (f i)) : j = i := by
    by_contra ne
    obtain ⟨z, hiz, hjz⟩ := sep i j (Ne.symm ne)
    exact hjz (((row i hi z).mp hiz) ▸ h)
  have hl : L.card < q := by
    by_contra! h
    obtain ⟨a, b, c, hab, hac, hne⟩ := P.branch
    have ha : a ∉ L := fun h => hne (((row a h b).mp hab).symm.trans ((row a h c).mp hac))
    exact P.toPurePSDCriticalCore.not_degreeProduct
      (CycleExterior.certificate_of_singletons (by simp; omega) L f row col a ha h)
  have cost : L.card < ∑ i, ((outN P.adj i).card - 2) := by
    have : m + L.card ≤ 2 * q + 1 + ∑ i, ((outN P.adj i).card - 2) := P.edge_excess_bound.1
    omega
  obtain ⟨s, x, k, hk, hs, w, deg, width, all⟩ := CycleExterior.find_tight_chain P.hfree
    (by simpa using hm)
    sep rev ret incoming L mem f row col hl cost
  have pred (a : Fin m) (ha : P.adj a s) : a ∉ L :=
    fun h => hs (mem_image.mpr ⟨a, h, (row a h _).mp ha⟩)
  obtain ⟨bound, last, no⟩ := CycleExterior.tight_length hq P.hfree sep ret L mem
    (hk.trans_lt hl) pred w deg width all
  have charge := CycleExterior.singleton_count P.hfree sep rev L mem
    (by omega : k + 2 ≤ q) pred w width all last
  exact ⟨s, x, k, charge, hl, bound, last, pred, w, deg, width, all, no, fun pos lt =>
    CycleExterior.singleton_predecessors P.hfree rev all last
      (width (q - 1) (by omega) (by omega)) (no pos)⟩

/-- With no singleton rows at order twice the girth there are at least
two degree-three rows. At every such row the three predecessor sets are
forced. The second predecessor either has degree two or shares a pair
of high-indegree targets with the given row. -/
theorem PurePSDCriticalObstruction.cubic_rows {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * q + 2)
    (out : let _ := P.decAdj; ∀ i, 2 ≤ (outN P.adj i).card) :
    let _ := P.decAdj
    (∀ v, 2 ≤ (inN P.adj v).card ∧ (outN P.adj v).card ≤ 3) ∧
    2 ≤ (univ.filter fun i => (outN P.adj i).card = 3).card ∧
    ∀ x, (outN P.adj x).card = 3 →
      (∀ v, ∃ i ≤ q, v ∈ CycleExterior.cycleLayer P.adj q x i) ∧
      (∀ i, 1 < i → i ≤ q → (CycleExterior.cycleLayer P.adj q x i).card = 2) ∧
      ∃ a b p r, a ≠ b ∧ p ≠ r ∧ inN P.adj x = {a, b} ∧ inN P.adj a = {p, r} ∧
        inN P.adj b = {a, p} ∧ (∀ z, P.adj b z → z ≠ x → P.adj x z) ∧
        ((outN P.adj b).card = 2 ∨
          ∃ S : Finset (Fin m), S.card = 2 ∧ S ⊆ outN P.adj x ∩ outN P.adj b ∧
            ∀ z ∈ S, 3 ≤ (inN P.adj z).card) := by
  classical
  let _ := P.decAdj
  have hq := P.hq
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  have ret (x y : Fin m) (h : P.adj x y) : hasWalk P.adj q y x := by
    obtain ⟨u, hux, _, hyu, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc h
    have w := hasWalk_append hyu (show hasWalk P.adj 1 u x from ⟨x, hux, rfl⟩)
    rwa [show q - 1 + 1 = q by omega] at w
  have inc (v : Fin m) : 2 ≤ (inN P.adj v).card := by
    obtain ⟨u, hu⟩ := P.inN_nonempty v
    obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (out u)
    obtain ⟨z, ez, nz⟩ : ∃ z, P.adj u z ∧ v ≠ z := by
      by_cases h : v = a
      · exact ⟨b, mem_outN.mp hb, h ▸ ne⟩
      exact ⟨a, mem_outN.mp ha, h⟩
    obtain ⟨p, ep, np⟩ := rev v z nz
    exact one_lt_card.mpr ⟨u, hu, p, mem_inN.mpr ep, fun h => np (h ▸ ez)⟩
  have shape := CycleExterior.no_singletons hq P.hfree (by simpa using hm) sep rev ret out inc
  refine ⟨fun v => ⟨inc v, (shape v).1⟩, ?_, ?_⟩
  · have cost : 2 ≤ ∑ i, ((outN P.adj i).card - 2) := by
      have := P.edge_excess_bound.2
      omega
    rw [card_filter]
    exact cost.trans (sum_le_sum fun v _ => by have := (shape v).1; split <;> omega)
  intro x hx
  obtain ⟨all, width, a, b, p, r, ab, pr, top, left, right, common⟩ := (shape x).2 hx
  refine ⟨all, width, a, b, p, r, ab, pr, top, left, right, common, ?_⟩
  by_cases two : (outN P.adj b).card = 2
  · exact Or.inl two
  right
  have bx : P.adj b x := mem_inN.mp (by simp [top])
  have ne : x ≠ b := by intro he; subst b; exact isQFree_irrefl (by omega) P.hfree x bx
  let S := (outN P.adj b).erase x
  have size : S.card = 2 := by
    have sc : S.card + 1 = (outN P.adj b).card := card_erase_add_one (mem_outN.mpr bx)
    have := (shape b).1
    have := out b
    omega
  have sub : S ⊆ outN P.adj x ∩ outN P.adj b := by
    intro z hz
    obtain ⟨zn, zb⟩ := mem_erase.mp hz
    exact mem_inter.mpr ⟨mem_outN.mpr (common z (mem_outN.mp zb) zn), zb⟩
  refine ⟨S, size, sub, ?_⟩
  intro z hz
  have pair (y : Fin m) (hy : y ∈ S) : ({x, b} : Finset (Fin m)) ⊆ inN P.adj y := by
    obtain ⟨xy, by'⟩ := mem_inter.mp (sub hy)
    exact insert_subset (mem_inN.mpr (mem_outN.mp xy))
      (singleton_subset_iff.mpr (mem_inN.mpr (mem_outN.mp by')))
  have proper : ({x, b} : Finset (Fin m)) ⊂ inN P.adj z := by
    refine ⟨pair z hz, fun le => ?_⟩
    obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.mp (by omega : 1 < S.card)
    by_cases h : z = u
    · exact P.not_inN_subset (show z ≠ v from h ▸ uv) (le.trans (pair v hv))
    exact P.not_inN_subset h (le.trans (pair u hu))
  have high := card_lt_card proper
  rw [card_insert_of_notMem (by simpa using ne), card_singleton] at high
  exact high

namespace CycleExterior

variable {V : Type*} {D : V → V → Prop} {q : ℕ}

private lemma two_initial_arcs (hq : 3 ≤ q) {a b c : V}
    (ab : D a b) (bc : D b c) (ret : hasWalk D (q - 1) c a) :
    ∃ f : ℕ → V, f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f (q + 1) = f 0 ∧
      ∀ i < q + 1, D (f i) (f (i + 1)) := by
  obtain ⟨p, hp, he, step⟩ := sequence_of_walk ret
  let f : ℕ → V := fun i => Nat.casesOn i a (fun j => Nat.casesOn j b p)
  refine ⟨f, rfl, rfl, hp, ?_, ?_⟩
  · rw [show q + 1 = (q - 1) + 1 + 1 by omega]
    exact he
  rintro (_ | _ | i) hi
  · exact ab
  · change D b (p 0)
    rwa [hp]
  exact step i (by omega)

lemma as_ring (hq : 3 ≤ q) (f : ℕ → V) (wrap : f (q + 1) = f 0)
    (step : ∀ i < q + 1, D (f i) (f (i + 1))) :
    CycleContacts.Ring D (fun i : Fin (q + 1) => f i.val) := by
  intro i
  have e := step i.val i.isLt
  change D (f i.val) (f (i + 1).val)
  rw [CycleContacts.next_val hq]
  split
  · exact e
  rw [show i.val + 1 = q + 1 by omega, wrap] at e
  exact e

/-- Two choices of first and second arcs supply disjoint shortest
cycles. A meeting of the two later paths would give a short return
to b by switching from one path to the other at the meeting point. -/
theorem rings_of_switch [Fintype V] (hq : 3 ≤ q) (hf : IsQFree D q)
    {x b h j l z : V} (bx : D b x) (bh : D b h) (xh : D x h) (xj : D x j)
    (xl : D x l) (hj : D h j) (hz : D h z) (lz : D l z) (lh : l ≠ h) (lj : l ≠ j)
    (zx : hasWalk D (q - 1) z x) (jb : hasWalk D (q - 1) j b) :
    ∃ A B : Fin (q + 1) → V, CycleContacts.Ring D A ∧ CycleContacts.Ring D B ∧
      ∀ i k, A i ≠ B k := by
  classical
  obtain ⟨f, f0, f1, f2, fw, fs⟩ := two_initial_arcs hq xl lz zx
  obtain ⟨g, g0, g1, g2, gw, gs⟩ := two_initial_arcs hq bh hj jb
  have first (i : ℕ) (hi : i ≤ q) : f i ∈ cycleLayer D q x i := by
    rw [← f0]
    exact on_cycleLayer fs fw hi
  have endg : g (q + 1) = b := gw.trans g0
  have away (i k : ℕ) (hi : i ≤ q) (hk : 1 ≤ k) (kq : k ≤ q + 1) :
      f i ≠ g k := by
    intro eq
    by_cases one : k = 1
    · rw [one, g1] at eq
      have low := layer_minimal hf hi (first i hi)
        (show hasWalk D 1 x (f i) from ⟨_, xh, eq.symm⟩)
      have pos : 0 < i := by
        by_contra! no
        rw [show i = 0 by omega, f0] at eq
        exact isQFree_irrefl (by omega) hf h (eq ▸ xh)
      rw [show i = 1 by omega, f1] at eq
      exact lh eq
    have w1 := segment gs (i := 2) (j := k) (by omega) kq
    rw [g2] at w1
    have w2 := segment gs (i := k) (j := q + 1) kq le_rfl
    rw [endg] at w2
    have lay : g k ∈ cycleLayer D q x (k - 1) := by
      refine mem_cycleLayer.mpr ⟨?_, ?_⟩
      · rw [show k - 1 = k - 2 + 1 by omega]
        exact ⟨_, xj, w1⟩
      rw [show q + 1 - (k - 1) = (q + 1 - k) + 1 by omega]
      exact hasWalk_append w2 (show hasWalk D 1 _ _ from ⟨_, bx, rfl⟩)
    have ik := layer_unique hf hi (by omega : k - 1 ≤ q) (first i hi) (eq.symm ▸ lay)
    by_cases two : k = 2
    · rw [show i = 1 by omega, f1, two, g2] at eq
      exact lj eq
    have path := segment fs (i := 2) (j := i) (by omega) (by omega)
    rw [f2, eq] at path
    have close := hasWalk_append path w2
    exact hf (i - 2 + (q + 1 - k) + 1 + 1) (by omega) (by omega) _
      ⟨_, bh, _, hz, close⟩
  refine ⟨_, _, as_ring hq f fw fs, as_ring hq g gw gs, ?_⟩
  intro i k
  by_cases z0 : k.val = 0
  · rw [z0, ← gw]
    exact away i.val (q + 1) (by omega) (by omega) le_rfl
  exact away i.val k.val (by omega) (by omega) (by omega)

end CycleExterior

namespace CycleExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D] {q : ℕ}

omit [DecidableEq V] [DecidableRel D] in
lemma first_targets (hq : 3 ≤ q) (hf : IsQFree D q)
    {x : V} (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q x i)
    {u z : V} (xu : D x u) (uz : D u z) : D x z ∨ z ∈ cycleLayer D q x 2 := by
  obtain ⟨i, hi, hz⟩ := all z
  have low := layer_minimal hf hi hz (show hasWalk D 2 x z from ⟨_, xu, _, uz, rfl⟩)
  by_cases two : i = 2
  · right; rw [two] at hz; exact hz
  have one : i = 1 := by
    by_contra ne
    have w := (mem_cycleLayer.mp hz).1
    rw [show i = 0 by omega] at w
    exact hf 2 (by omega) (by omega) x ⟨_, xu, _, uz, (show x = z from w).symm⟩
  rw [one] at hz
  exact Or.inl ((first_layer_iff hq hf all).mp hz)

omit [DecidableRel D] in
/-- Failure to hit the second vertex forces an arc from the terminal
predecessor, by maximality and the length of any alternate return. -/
lemma forced_reverse (hq : 3 ≤ q) (hf : IsQFree D q)
    (sat : ShortReturnComplete D q)
    {x b h z w t : V} (bx : D b x) (bh : D b h) (hz : D h z)
    (pair : cycleLayer D q x 2 = {z, w}) (xt : D x t) (ntw : ¬ D t w) :
    D b t := by
  rcases sat t b with e | ⟨d, hd, path⟩
  · exact e
  have len : d = q - 1 := by
    by_contra ne
    exact hf (d + 1 + 1) (by omega) (by omega) x
      ⟨_, xt, hasWalk_append path (show hasWalk D 1 _ _ from ⟨_, bx, rfl⟩)⟩
  rw [show d = q - 2 + 1 by omega] at path
  obtain ⟨u, tu, ub⟩ := path
  have lay : u ∈ cycleLayer D q x 2 := by
    refine mem_cycleLayer.mpr ⟨⟨_, xt, _, tu, rfl⟩, ?_⟩
    rw [show q + 1 - 2 = q - 2 + 1 by omega]
    exact hasWalk_append ub (show hasWalk D 1 _ _ from ⟨_, bx, rfl⟩)
  rw [pair, mem_insert, mem_singleton] at lay
  rcases lay with rfl | rfl
  · exact (hf (q - 2 + 1 + 1) (by omega) (by omega) b ⟨_, bh, _, hz, ub⟩).elim
  exact (ntw tu).elim

/-- A three-element first layer has a sink c internally. It hits
both second-layer vertices. The other two first-layer vertices must
each point inside their layer by incomparability. This forces the two
initial paths needed by the switching lemma. -/
theorem cubic_switch (hq : 3 ≤ q) (hf : IsQFree D q)
    (sat : ShortReturnComplete D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (out : ∀ v, 2 ≤ (outN D v).card) (inc : ∀ v, 2 ≤ (inN D v).card)
    {x a b p : V} (three : (outN D x).card = 3)
    (all : ∀ v, ∃ i ≤ q, v ∈ cycleLayer D q x i)
    (size : (cycleLayer D q x 2).card = 2)
    (top : inN D x = {a, b}) (pa : D p a) (next : inN D b = {a, p})
    (common : ∀ z, D b z → z ≠ x → D x z) :
    ∃ A B : Fin (q + 1) → V, CycleContacts.Ring D A ∧ CycleContacts.Ring D B ∧
      ∀ i k, A i ≠ B k := by
  classical
  have bx : D b x := mem_inN.mp (by simp [top])
  obtain ⟨h, hb, hn⟩ := exists_mem_notMem_of_card_lt_card (s := {x}) (t := outN D b)
    (by rw [card_singleton]; exact out _)
  have bh := mem_outN.mp hb
  have xh := common h bh (fun e => hn (mem_singleton.mpr e))
  obtain ⟨z, z2, hz⟩ := next_layer x (by omega : 1 < q) ((first_layer_iff hq hf all).mpr xh)
  obtain ⟨w, w2, wb⟩ := via_two (by omega : 2 ≤ q) le_rfl ((last_layer_iff all hf).mpr bx)
  have zw : z ≠ w := by
    intro eq
    subst w
    exact hf (q - 2 + 1 + 1) (by omega) (by omega) b ⟨_, bh, _, hz, wb⟩
  have pair : cycleLayer D q x 2 = {z, w} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset z2 (singleton_subset_iff.mpr w2)) (by simp [size, zw]))
  have zx : hasWalk D (q - 1) z x := by
    rw [show q - 1 = q + 1 - 2 by omega]
    exact (mem_cycleLayer.mp z2).2
  have via_w (v : V) (e : D v w) : hasWalk D (q - 1) v b := by
    rw [show q - 1 = q - 2 + 1 by omega]
    exact ⟨_, e, wb⟩
  obtain ⟨c, hc, _, sink⟩ := reachable_sink hf x (outN D x) (by omega)
    ⟨h, mem_outN.mpr xh, xh⟩
  have xc := mem_outN.mp hc
  have full : outN D c = cycleLayer D q x 2 := by
    apply eq_of_subset_of_card_le _ (by rw [size]; exact out _)
    intro v hv
    have e := mem_outN.mp hv
    exact (first_targets hq hf all xc e).resolve_left (fun f => sink v (mem_outN.mpr f) e)
  have cz : D c z := mem_outN.mp (by rw [full]; exact z2)
  have cw : D c w := mem_outN.mp (by rw [full]; exact w2)
  have ch : c ≠ h := by
    intro eq
    subst c
    exact hf _ (by omega) (by omega) _ (hasWalk_append (via_w h cw)
      (show hasWalk D 1 _ _ from ⟨_, bh, rfl⟩))
  obtain ⟨t, ht, nt⟩ := exists_mem_notMem_of_card_lt_card (s := {h, c}) (t := outN D x)
    (by simp [three, ch.symm])
  have xt := mem_outN.mp ht
  have th : t ≠ h := fun e => nt (mem_insert.mpr (Or.inl e))
  have tc : t ≠ c := fun e => nt (mem_insert_of_mem (mem_singleton.mpr e))
  have heads : outN D x = {t, h, c} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset ht (insert_subset (mem_outN.mpr xh) (singleton_subset_iff.mpr hc)))
    (by simp [three, th, tc, ch.symm]))
  have internal (v : V) (ev : D x v) (ne : v ≠ c) : ∃ u, D x u ∧ D v u := by
    obtain ⟨u, e, no⟩ := sep v c ne
    refine ⟨u, (first_targets hq hf all ev e).resolve_right ?_, e⟩
    intro hu
    exact no (mem_outN.mp (by rw [full]; exact hu))
  have tstep : D t h ∨ D t c := by
    obtain ⟨u, xu, tu⟩ := internal t xt tc
    have inside := mem_outN.mpr xu
    rw [heads, mem_insert, mem_insert, mem_singleton] at inside
    rcases inside with rfl | rfl | rfl
    · exact (isQFree_irrefl (by omega) hf _ tu).elim
    · exact Or.inl tu
    exact Or.inr tu
  by_cases tw : D t w
  · have near (v : V) (hv : v ∈ cycleLayer D q x 2) : ∃ d ≤ 2, hasWalk D d t v := by
      rw [pair, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · rcases tstep with e | e
        · exact ⟨2, le_rfl, _, e, _, hz, rfl⟩
        exact ⟨2, le_rfl, _, e, _, cz, rfl⟩
      exact ⟨1, by omega, _, tw, rfl⟩
    obtain ⟨u, xu, ut⟩ := needs_first hq hf all (inc t) near
      (both_last hq hf xt top pa next (via_w t tw))
    have inside := mem_outN.mpr xu
    rw [heads, mem_insert, mem_insert, mem_singleton] at inside
    have et : D h t := by
      rcases inside with rfl | rfl | rfl
      · exact (isQFree_irrefl (by omega) hf _ ut).elim
      · exact ut
      exact (sink _ ht ut).elim
    exact rings_of_switch hq hf bx bh xh xt xc et hz cz ch tc.symm zx (via_w t tw)
  have bt := forced_reverse hq hf sat bx bh hz pair xt tw
  have tz : D t z := by
    obtain ⟨v, hv, e⟩ := next_layer x (by omega : 1 < q) ((first_layer_iff hq hf all).mpr xt)
    rw [pair, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact e
    exact (tw e).elim
  by_cases ec : D t c
  · exact rings_of_switch hq hf bx bt xt xc xh ec tz hz th.symm ch.symm zx (via_w c cw)
  have ht' := tstep.resolve_right ec
  obtain ⟨u, xu, hu⟩ := internal h xh ch.symm
  have inside := mem_outN.mpr xu
  rw [heads, mem_insert, mem_insert, mem_singleton] at inside
  have edge : D h c := by
    rcases inside with rfl | rfl | rfl
    · exact (isQFree_asym (by omega) hf ht' hu).elim
    · exact (isQFree_irrefl (by omega) hf _ hu).elim
    exact hu
  exact rings_of_switch hq hf bx bh xh xc xt edge hz tz th tc zx (via_w c cw)

end CycleExterior

/-- In the absence of singleton rows, every maximal critical
obstruction of order twice the girth splits into two disjoint cycles
of length q + 1. -/
theorem PurePSDCriticalObstruction.disjoint_cycles_of_no_singletons {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * q + 2)
    (out : let _ := P.decAdj; ∀ i, 2 ≤ (outN P.adj i).card) :
    ∃ A B : Fin (q + 1) → Fin m, CycleContacts.Ring P.adj A ∧
      CycleContacts.Ring P.adj B ∧ ∀ i j, A i ≠ B j := by
  classical
  let _ := P.decAdj
  have hq := P.hq
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have sat : ShortReturnComplete P.adj q := by
    obtain ⟨E, sub, free, complete⟩ := exists_shortReturnComplete P.adj P.hfree
    have eq : E = P.adj := by
      funext u v
      apply propext
      refine ⟨fun e => ?_, sub u v⟩
      by_contra hn
      have ne : u ≠ v := by intro h; subst v; exact isQFree_irrefl (by omega) free u e
      apply P.hmax u v ne hn
      apply isQFree_mono _ free
      rintro i j (h | ⟨rfl, rfl⟩)
      · exact sub i j h
      exact e
    rwa [eq] at complete
  obtain ⟨inc, count, pattern⟩ := P.cubic_rows hm out
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) count)
  have deg := (mem_filter.mp hx).2
  obtain ⟨all, width, a, b, p, r, _, _, top, left, next, common, _⟩ := pattern x deg
  have pa : P.adj p a := mem_inN.mp (by simp [left])
  exact CycleExterior.cubic_switch hq P.hfree sat sep out (fun v => (inc v).1)
    deg all (width 2 (by omega) (by omega)) top pa next common

end

end LeanCH.DirectCapstone
