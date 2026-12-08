import Mathlib.Tactic

/-!
# Universal All-`Δ` Fan-Target Zero-Backarc Theorem (Pillar 1 for ALL `Δ ≥ 2`, Odd & Even `q`)
(`checkpoints/breakthroughs_20261207/FanTargetZeroBackarcAllDelta.lean`)

Self-contained, zero-table Lean 4 formalization generalizing Pillar 1 (`interior_no_backarc_q3_ge_77`
in `checkpoints/subdiagonal/Subdiag3Struct.lean`, which was restricted to `Δ = 3`, odd `q ≥ 77`,
and `z₀ ∈ L_j \ M_j`) simultaneously to:
- **ALL `Δ ≥ 2`** (uniform linear cone **`14 * Δ ≤ q`**),
- **BOTH odd and even `q`**,
- **EVERY vertex `z₀ ∈ L_j`** of ANY fan target layer `L_j` (no `M_j` drop-base hypothesis needed!),
- **Tight small-`Δ` specializations:**
  - `Δ = 2` (`r = q + 2`): ALL `q ≥ 11` (`fan_target_zero_backarc_delta2`),
  - `Δ = 3` (`r = q + 3`): ALL `q ≥ 24` (`fan_target_zero_backarc_delta3` — down from `77` odd-only!),
  - `Δ = 4` (`r = q + 4`): ALL `q ≥ 38` (`fan_target_zero_backarc_delta4` — brand-new Pillar 1 for `r = q + 4`!),
  - `Δ = 5` (`r = q + 5`): ALL `q ≥ 51` (`fan_target_zero_backarc_delta5`),
  - `Δ = 6` (`r = q + 6`): ALL `q ≥ 64` (`fan_target_zero_backarc_delta6`).

## Proof Architecture (~350 lines, ZERO lookup tables, ONLY `Mathlib.Tactic`)
1. **15-Line Clone Blow-Up Proof of `|V₁(N')| ≥ 2q + 1 − |N'|` (`minFanDelta_V1_card_ge`):**
   Given a `q`-free sink-free `H`, cloning each `x ∈ V₁(H)` via projection `π : H ⊕ V₁ → H`
   (`π(inr x) = f(x)`) yields a `q`-free digraph of minimum out-degree `≥ 2` on `|H| + |V₁|`
   vertices, immediately giving `2q < |H| + |V₁|` from `CH(q, 2)` and `dist(x, V₁) ≤ 2Δ − 1`.
2. **All-`Δ` Sink Escape into `U_prev` (`exists_walk_to_Uprev_le_delta`):**
   Any back-arc `z₀ → u₁ ∈ L_{j-1}` lands in `R_prev = L_{j-1} \ N_prev` (`|R_prev| ≤ Δ − 1`).
   By `CH(q, 1)`, the `R_prev`-reachable set from `u₁` has a sink `u_sink` at distance `≤ Δ − 2`,
   forcing `outN(u_sink) \ U_prev ⊆ L_j \ {z₀}` (`|L_j \ {z₀}| = q + Δ − 2 < q + Δ`), hence a
   walk `z₀ ⇝ u* ∈ U_prev` of length `≤ Δ`.
3. **Pure-`ℕ` `AboveDiagonalAll` Exponential Contraction + 3-Term Binomial Certificate:**
   Every `x ∈ ball(U_prev, u*, s)` (`s < q − 3Δ`) has `d⁺_{U_prev}(x) ≥ (q + Δ) − (Δ − 1) = q + 1`,
   contradicting `|U_prev| ≤ (⌊q/2⌋ − 2) * (q + Δ)` via exact positive polynomials in `(d, v)`.
-/

namespace LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta

section Core

open scoped BigOperators
open Finset Classical

noncomputable section

/-! ### 1. Directed Walks, `ShortFree`, `CHDegUniv`, and `IsMinFanDelta` -/

/-- Exact-length directed walk (`k` arcs from `x` to `y`). -/
def ReachExact {V : Type*} (E : V → V → Prop) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, ReachExact E k x z ∧ E z y

/-- `E` has no directed closed walk of length `1 ≤ k ≤ q`. -/
def ShortFree {V : Type*} (E : V → V → Prop) (q : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ x, ¬ ReachExact E k x x

/-- Subgraph edge relation induced on `S`. -/
def SubE {V : Type*} (E : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ E x y

/-- Induced subgraph `E[S]` is strongly connected. -/
def StronglyConnectedOn {V : Type*} (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ m, ReachExact (SubE E S) m x y

/-- Out-neighborhood of `x` in `(V, E)`. -/
def outN {V : Type*} [Fintype V] (E : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun y => E x y)

/-- Out-neighborhood of `x` restricted to `S`. -/
def outNIn {V : Type*} (E : V → V → Prop) (S : Finset V) (x : V) : Finset V :=
  S.filter (fun y => E x y)

/-- Above-diagonal Caccetta–Häggkvist predicate at girth `q` (universe-polymorphic in a fixed
    universe `u`, matching `LeanCH.AboveDiagonal.above_diagonal_all : ∀ {q r}, r ≤ q → CHdegAt q r`). -/
def AboveDiagCHUniv.{u} (q : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (F : W → W → Prop) (d : ℕ),
    1 ≤ d → d ≤ q → ShortFree F q → Nonempty W →
    (∀ x : W, d ≤ (outN F x).card) → q * d < Fintype.card W

/-- Minimal `Δ`-collar fan `(N', T)` inside `(V, E)`:
    `q + 1 ≤ |N'| ≤ q + Δ`, `|T| = q + Δ - 1`, `Disjoint N' T`, `N'` strongly connected,
    and `outN E z ⊆ N' ∪ T` for all `z ∈ N'`. -/
def IsMinFanDelta {V : Type*} [Fintype V] (E : V → V → Prop) (q Δ : ℕ) (N' T : Finset V) : Prop :=
  Disjoint N' T ∧
  q + 1 ≤ N'.card ∧ N'.card ≤ q + Δ ∧ T.card = q + Δ - 1 ∧
  StronglyConnectedOn E N' ∧
  (∀ z ∈ N', outN E z ⊆ N' ∪ T)

lemma reachExact_trans {V : Type*} {E : V → V → Prop} {a b : ℕ} {x y z : V}
    (h1 : ReachExact E a x y) (h2 : ReachExact E b y z) :
    ReachExact E (a + b) x z := by
  induction b generalizing z with
  | zero => simpa [ReachExact] using h2 ▸ h1
  | succ b ih =>
    rcases h2 with ⟨w, hw, hzw⟩
    exact ⟨w, ih hw, hzw⟩

lemma reachExact_mono {V : Type*} {E₁ E₂ : V → V → Prop} (hsub : ∀ a b, E₁ a b → E₂ a b)
    {k : ℕ} {x y : V} (h : ReachExact E₁ k x y) : ReachExact E₂ k x y := by
  induction k generalizing y with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨z, hz, hzy⟩
    exact ⟨z, ih hz, hsub z y hzy⟩

lemma reachExact_map {V W : Type*} {E : V → V → Prop} {F : W → W → Prop} {f : V → W}
    (hf : ∀ a b, E a b → F (f a) (f b)) {k : ℕ} {x y : V} (h : ReachExact E k x y) :
    ReachExact F k (f x) (f y) := by
  induction k generalizing y with
  | zero => simpa [ReachExact] using congrArg f h
  | succ k ih =>
    rcases h with ⟨z, hz, hzy⟩
    exact ⟨f z, ih hz, hf z y hzy⟩

lemma reachExact_one_iff {V : Type*} {E : V → V → Prop} {x y : V} :
    ReachExact E 1 x y ↔ E x y := by
  constructor
  · rintro ⟨z, rfl, h⟩; exact h
  · intro h; exact ⟨x, rfl, h⟩

/-- `AboveDiagCHUniv q` specialized to any nonempty finset `H ⊆ V`. -/
lemma aboveDiagCH_finset.{u} {V : Type u} {E : V → V → Prop} {q d : ℕ}
    (hCH : AboveDiagCHUniv.{u} q) (hd1 : 1 ≤ d) (hdq : d ≤ q)
    (hfree : ShortFree E q) {H : Finset V} (hHne : H.Nonempty)
    (hdeg : ∀ x ∈ H, d ≤ (outNIn E H x).card) :
    q * d < H.card := by
  let F : {x // x ∈ H} → {x // x ∈ H} → Prop := fun a b => E a.1 b.1
  have hFfree : ShortFree F q := by
    intro k hk1 hkq x hcyc
    exact hfree k hk1 hkq x.1 (reachExact_map (f := Subtype.val) (fun _ _ h => h) hcyc)
  have hWne : Nonempty {x // x ∈ H} := let ⟨x, hx⟩ := hHne; ⟨⟨x, hx⟩⟩
  have hFdeg : ∀ a : {x // x ∈ H}, d ≤ (outN F a).card := by
    intro a
    have hbij : (outNIn E H a.1).card = (outN F a).card := by
      refine card_bij (fun y hy => ⟨y, (mem_filter.mp hy).1⟩) ?_ ?_ ?_
      · intro y hy; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro b hb; exact ⟨b.1, mem_filter.mpr ⟨b.2, (mem_filter.mp hb).2⟩, rfl⟩
    rw [← hbij]
    exact hdeg a.1 a.2
  have hlt := hCH F d hd1 hdq hFfree hWne hFdeg
  simpa [Fintype.card_coe] using hlt

/-- Shortest walk length in a finite set `S` is at most `S.card - 1`. -/
lemma exists_short_walk_le_card_sub_one {V : Type*} {E : V → V → Prop} {S : Finset V} {x y : V}
    (hx : x ∈ S) (hreach : ∃ m, ReachExact (SubE E S) m x y) :
    ∃ m ≤ S.card - 1, ReachExact (SubE E S) m x y := by
  let m := Nat.find hreach
  have hm : ReachExact (SubE E S) m x y := Nat.find_spec hreach
  have hmin : ∀ k < m, ¬ ReachExact (SubE E S) k x y := fun k hk => Nat.find_min hreach hk
  -- Extract prefix vertices `v 0, v 1, …, v m` along the shortest walk `hm`
  have hex_seq : ∀ k, ∀ z, ReachExact (SubE E S) k x z →
      ∃ f : ℕ → V, f 0 = x ∧ f k = z ∧ (∀ i ≤ k, f i ∈ S) ∧
        (∀ i < k, SubE E S (f i) (f (i + 1))) := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have hxz : x = z := hz
      exact ⟨fun _ => x, rfl, hxz, fun _ _ => hx, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro z ⟨w, hw, hwz⟩
      rcases ih w hw with ⟨f, hf0, hfk, hfS, hfE⟩
      refine ⟨fun i => if i = k + 1 then z else f i, by simp [hf0], by simp, ?_, ?_⟩
      · intro i hi
        by_cases h1 : i = k + 1
        · subst h1; simpa using hwz.2.1
        · simp only [h1, ↓reduceIte]; exact hfS i (by omega)
      · intro i hi
        by_cases h1 : i = k
        · rw [h1]
          have hne : k ≠ k + 1 := by omega
          simp only [hne, ↓reduceIte, hfk]
          exact hwz
        · have hne1 : i ≠ k + 1 := by omega
          have hne2 : i + 1 ≠ k + 1 := by omega
          simp only [hne1, hne2, ↓reduceIte]
          exact hfE i (by omega)
  rcases hex_seq m y hm with ⟨f, hf0, hfm, hfS, hfE⟩
  have hwalk_seg : ∀ a b, a ≤ b → b ≤ m → ReachExact (SubE E S) (b - a) (f a) (f b) := by
    intro a b hab hbm
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => rfl
    | succ d ih =>
      exact ⟨f (a + d), ih (by omega) (by omega), hfE (a + d) (by omega)⟩
  -- `f` is injective on `range (m + 1)` by minimality of `m`!
  have hinj : Set.InjOn f (range (m + 1) : Set ℕ) := by
    intro i hi j hj heq
    rw [mem_coe, mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h1 := hwalk_seg 0 i (Nat.zero_le i) (by omega)
      have h2 := hwalk_seg j m (by omega) (le_refl m)
      rw [Nat.sub_zero, hf0] at h1
      rw [hfm, ← heq] at h2
      exact hmin (i + (m - j)) (by omega) (reachExact_trans h1 h2)
    · have h1 := hwalk_seg 0 j (Nat.zero_le j) (by omega)
      have h2 := hwalk_seg i m (by omega) (le_refl m)
      rw [Nat.sub_zero, hf0] at h1
      rw [hfm, heq] at h2
      exact hmin (j + (m - i)) (by omega) (reachExact_trans h1 h2)
  have hsub : (range (m + 1)).image f ⊆ S := by
    intro z hz
    rcases mem_image.mp hz with ⟨i, hi, rfl⟩
    exact hfS i (by have := mem_range.mp hi; omega)
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at hc
  exact ⟨m, by omega, hm⟩

/-! ### 2. 15-Line Clone Blow-Up Proof of `|V₁(N')| ≥ 2q + 1 − |N'|` & `dist_V1 ≤ 2Δ − 1` -/

/-- **15-Line Clone Blow-Up Lemma (`CH(q, 2)` Deficiency Bound):**
    In any `q`-free nonempty sink-free finite set `H`, letting `V₁ := {x ∈ H | d⁺_H(x) = 1}`,
    we have `2 * q < H.card + V₁.card` (hence `|H \ V₁| ≤ 2 * (|H| - q) - 1`). -/
theorem sinkFree_V1_card_gt.{u} {V : Type u} {E : V → V → Prop} {q : ℕ} {H : Finset V}
    (hq2 : 2 ≤ q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hHne : H.Nonempty) (hsinkFree : ∀ x ∈ H, 1 ≤ (outNIn E H x).card) :
    let V1 := H.filter (fun x => (outNIn E H x).card = 1)
    2 * q < H.card + V1.card := by
  intro V1
  -- For each `x ∈ V1`, pick its unique out-neighbor `f x ∈ H` with `E x (f x)`
  have hf_ex : ∀ x : {a // a ∈ V1}, ∃ y ∈ H, E x.1 y := fun x => by
    have hxH : x.1 ∈ H := (mem_filter.mp x.2).1
    rcases card_pos.mp (hsinkFree x.1 hxH) with ⟨y, hy⟩
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
  let f : {a // a ∈ V1} → V := fun x => Classical.choose (hf_ex x)
  have hf_mem : ∀ x : {a // a ∈ V1}, f x ∈ H := fun x => (Classical.choose_spec (hf_ex x)).1
  have hf_edge : ∀ x : {a // a ∈ V1}, E x.1 (f x) := fun x => (Classical.choose_spec (hf_ex x)).2
  -- Clone blow-up `W := H ⊕ V₁` with projection `π` (`π(inl h) = h`, `π(inr x) = f x`) and `F u v := E (π u) (π v)`!
  let W := {a // a ∈ H} ⊕ {a // a ∈ V1}
  let π : W → V := fun u => Sum.elim (fun a => a.1) f u
  let F : W → W → Prop := fun u v => E (π u) (π v)
  have hFfree : ShortFree F q := by
    intro k hk1 hkq u hcyc
    exact hfree k hk1 hkq (π u) (reachExact_map (f := π) (fun _ _ h => h) hcyc)
  have hWne : Nonempty W := let ⟨x, hx⟩ := hHne; ⟨Sum.inl ⟨x, hx⟩⟩
  have hdeg_inl : ∀ a : {x // x ∈ H}, 2 ≤ (outN F (Sum.inl a)).card := by
    intro a
    by_cases haV1 : a.1 ∈ V1
    · let a1 : {x // x ∈ V1} := ⟨a.1, haV1⟩
      let w1 : W := Sum.inl ⟨f a1, hf_mem a1⟩
      let w2 : W := Sum.inr a1
      have hne : w1 ≠ w2 := Sum.inl_ne_inr
      have hw1 : w1 ∈ outN F (Sum.inl a) := mem_filter.mpr ⟨mem_univ _, hf_edge a1⟩
      have hw2 : w2 ∈ outN F (Sum.inl a) := mem_filter.mpr ⟨mem_univ _, hf_edge a1⟩
      have hsub : ({w1, w2} : Finset W) ⊆ outN F (Sum.inl a) := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      calc 2 = ({w1, w2} : Finset W).card := (card_pair hne).symm
        _ ≤ (outN F (Sum.inl a)).card := card_le_card hsub
    · have hge2 : 2 ≤ (outNIn E H a.1).card := by
        have h1 := hsinkFree a.1 a.2
        have hne1 : (outNIn E H a.1).card ≠ 1 := fun h => haV1 (mem_filter.mpr ⟨a.2, h⟩)
        omega
      have hinj : (outNIn E H a.1).card ≤ (outN F (Sum.inl a)).card := by
        let g : {y // y ∈ outNIn E H a.1} → W := fun y => Sum.inl ⟨y.1, (mem_filter.mp y.2).1⟩
        have hsub : (univ.image g) ⊆ outN F (Sum.inl a) := by
          intro w hw
          rcases mem_image.mp hw with ⟨y, _, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp y.2).2⟩
        have hginj : Function.Injective g := fun y₁ y₂ h => by
          dsimp only [g] at h
          have h1 : (⟨y₁.1, (mem_filter.mp y₁.2).1⟩ : {x // x ∈ H}) =
              ⟨y₂.1, (mem_filter.mp y₂.2).1⟩ := Sum.inl.inj h
          have h2 : y₁.1 = y₂.1 := congrArg (fun z : {x // x ∈ H} => z.1) h1
          exact Subtype.ext h2
        have hc := card_le_card hsub
        rw [card_image_of_injective _ hginj, card_univ, Fintype.card_coe] at hc
        exact hc
      omega
  have hFdeg : ∀ u : W, 2 ≤ (outN F u).card := by
    intro u
    cases u with
    | inl a => exact hdeg_inl a
    | inr x =>
      have hsame : outN F (Sum.inr x) = outN F (Sum.inl ⟨f x, hf_mem x⟩) := rfl
      rw [hsame]
      exact hdeg_inl ⟨f x, hf_mem x⟩
  have hlt := hCH F 2 (by omega) hq2 hFfree hWne hFdeg
  have hcardW : Fintype.card W = H.card + V1.card := by
    simp [W, Fintype.card_sum, Fintype.card_coe]
  rw [hcardW] at hlt
  omega

/-- Every vertex `x ∈ N'` in a minimal `Δ`-fan reaches `V₁(N')` within `≤ 2 * Δ - 1` steps inside `N'`. -/
theorem minFanDelta_dist_V1_le.{u} {V : Type u} [Fintype V] {E : V → V → Prop} {N' T : Finset V}
    {q Δ : ℕ} {x : V}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (hΔq : Δ ≤ q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hfan : IsMinFanDelta E q Δ N' T) (hx : x ∈ N') :
    ∃ v₁ ∈ N', (outNIn E N' v₁).card = 1 ∧ ∃ m ≤ 2 * Δ - 1, ReachExact (SubE E N') m x v₁ := by
  let V1 := N'.filter (fun w => (outNIn E N' w).card = 1)
  have hN'ne : N'.Nonempty := card_pos.mp (by have := hfan.2.1; omega)
  have hsinkFree : ∀ z ∈ N', 1 ≤ (outNIn E N' z).card := by
    intro z hz
    have herase : (N'.erase z).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hz]; have := hfan.2.1; omega)
    rcases herase with ⟨y, hy⟩
    have hyne : y ≠ z := (mem_erase.mp hy).1
    have hyN' : y ∈ N' := mem_of_mem_erase hy
    rcases hfan.2.2.2.2.1 z hz y hyN' with ⟨m, hreach⟩
    have hfirst : ∀ k, ∀ a b, a ≠ b → ReachExact (SubE E N') k a b →
        ∃ w ∈ N', E a w := by
      intro k
      induction k with
      | zero => intro a b hne h; exact (hne h).elim
      | succ k ih =>
        intro a b _ ⟨c, hc, hcb⟩
        by_cases hac : a = c
        · subst hac; exact ⟨b, hcb.2.1, hcb.2.2⟩
        · exact ih a c hac hc
    rcases hfirst m z y hyne.symm hreach with ⟨w, hwN', hzw⟩
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwN', hzw⟩⟩
  have hV1gt := sinkFree_V1_card_gt hq2 hCH hfree hN'ne hsinkFree
  have hN'le := hfan.2.2.1
  dsimp only at hV1gt
  have hV1pos : 0 < V1.card := by dsimp only [V1]; omega
  have hdiff_le : (N' \ V1).card ≤ 2 * Δ - 1 := by
    have := card_sdiff_add_card_eq_card (filter_subset (fun w => (outNIn E N' w).card = 1) N')
    dsimp only [V1]; omega
  -- Pick `v₁ ∈ V1` minimizing walk length `d` from `x` in `N'`
  have hex : ∃ d, ∃ v₁ ∈ V1, ReachExact (SubE E N') d x v₁ := by
    rcases card_pos.mp hV1pos with ⟨v₀, hv₀⟩
    rcases hfan.2.2.2.2.1 x hx v₀ (mem_filter.mp hv₀).1 with ⟨m, hreach⟩
    exact ⟨m, v₀, hv₀, hreach⟩
  let d := Nat.find hex
  rcases Nat.find_spec hex with ⟨v₁, hv₁V1, hreach⟩
  have hd_le : d ≤ 2 * Δ - 1 := by
    -- Extract vertices `f 0, …, f d` along the shortest walk to `V1`; `f 0, …, f (d - 1)` are distinct in `N' \ V1`!
    have hex_seq : ∀ k, ∀ z, ReachExact (SubE E N') k x z →
        ∃ f : ℕ → V, f 0 = x ∧ f k = z ∧ (∀ i ≤ k, f i ∈ N') ∧
          (∀ i < k, SubE E N' (f i) (f (i + 1))) := by
      intro k
      induction k with
      | zero =>
        intro z hz; exact ⟨fun _ => x, rfl, hz, fun _ _ => hx, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro z ⟨w, hw, hwz⟩
        rcases ih w hw with ⟨f, hf0, hfk, hfS, hfE⟩
        refine ⟨fun i => if i = k + 1 then z else f i, by simp [hf0], by simp, ?_, ?_⟩
        · intro i hi
          by_cases h1 : i = k + 1
          · subst h1; simpa using hwz.2.1
          · simp only [h1, ↓reduceIte]; exact hfS i (by omega)
        · intro i hi
          by_cases h1 : i = k
          · rw [h1]; simp only [show k ≠ k + 1 by omega, ↓reduceIte, hfk]; exact hwz
          · simp only [show i ≠ k + 1 by omega, show i + 1 ≠ k + 1 by omega, ↓reduceIte]
            exact hfE i (by omega)
    rcases hex_seq d v₁ hreach with ⟨f, hf0, hfd, hfN', hfE⟩
    have hwalk_seg : ∀ a b, a ≤ b → b ≤ d → ReachExact (SubE E N') (b - a) (f a) (f b) := by
      intro a b hab hbd
      obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
      rw [Nat.add_sub_cancel_left]
      induction t with
      | zero => rfl
      | succ t ih => exact ⟨f (a + t), ih (by omega) (by omega), hfE (a + t) (by omega)⟩
    have hsub : (range d).image f ⊆ N' \ V1 := by
      intro z hz
      rcases mem_image.mp hz with ⟨i, hi, rfl⟩
      have hid : i < d := mem_range.mp hi
      refine mem_sdiff.mpr ⟨hfN' i (by omega), fun hV1 => ?_⟩
      have hw := hwalk_seg 0 i (Nat.zero_le i) (by omega)
      rw [Nat.sub_zero, hf0] at hw
      exact Nat.find_min hex hid ⟨f i, hV1, hw⟩
    have hinj : Set.InjOn f (range d : Set ℕ) := by
      intro i hi j hj heq
      rw [mem_coe, mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have h1 := hwalk_seg 0 i (Nat.zero_le i) (by omega)
        have h2 := hwalk_seg j d (by omega) (le_refl d)
        rw [Nat.sub_zero, hf0] at h1; rw [hfd, ← heq] at h2
        exact Nat.find_min hex (by omega : i + (d - j) < d) ⟨v₁, hv₁V1, reachExact_trans h1 h2⟩
      · have h1 := hwalk_seg 0 j (Nat.zero_le j) (by omega)
        have h2 := hwalk_seg i d (by omega) (le_refl d)
        rw [Nat.sub_zero, hf0] at h1; rw [hfd, heq] at h2
        exact Nat.find_min hex (by omega : j + (d - i) < d) ⟨v₁, hv₁V1, reachExact_trans h1 h2⟩
    have hc := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at hc
    omega
  exact ⟨v₁, (mem_filter.mp hv₁V1).1, (mem_filter.mp hv₁V1).2, d, hd_le, hreach⟩

/-- Every `v₁ ∈ V₁(N')` of a minimal `Δ`-fan is complete to `T`. -/
theorem minFanDelta_V1_complete_T {V : Type*} [Fintype V] {E : V → V → Prop} {N' T : Finset V}
    {q Δ : ℕ} {v₁ : V}
    (hfan : IsMinFanDelta E q Δ N' T) (hmin : ∀ x : V, q + Δ ≤ (outN E x).card)
    (hv₁ : v₁ ∈ N') (hd1 : (outNIn E N' v₁).card = 1) :
    ∀ t ∈ T, E v₁ t := by
  have hsplit : outN E v₁ ⊆ outNIn E N' v₁ ∪ outNIn E T v₁ := by
    intro y hy
    rcases mem_union.mp (hfan.2.2.2.2.2 v₁ hv₁ hy) with hyN' | hyT
    · exact mem_union_left _ (mem_filter.mpr ⟨hyN', (mem_filter.mp hy).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hyT, (mem_filter.mp hy).2⟩)
  have hc := (hmin v₁).trans ((card_le_card hsplit).trans (card_union_le _ _))
  rw [hd1] at hc
  have hTeq : outNIn E T v₁ = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by have := hfan.2.2.2.1; omega)
  intro t ht
  rw [← hTeq] at ht
  exact (mem_filter.mp ht).2

/-- No walk of length `m` with `m + 2 * Δ ≤ q` leads from `t ∈ T` back to `x ∈ N'`. -/
theorem minFanDelta_no_short_walk_T_to_N'.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {N' T : Finset V} {q Δ m : ℕ} {t x : V}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ w : V, q + Δ ≤ (outN E w).card) (hfan : IsMinFanDelta E q Δ N' T)
    (ht : t ∈ T) (hx : x ∈ N') (hm : m + 2 * Δ ≤ q) :
    ¬ ReachExact E m t x := by
  intro wk1
  rcases minFanDelta_dist_V1_le hq2 hΔ1 (by omega) hCH hfree hfan hx with ⟨v₁, hv₁N', hd1, j, hj, wk2⟩
  have hv₁t : E v₁ t := minFanDelta_V1_complete_T hfan hmin hv₁N' hd1 t ht
  have hwk2 : ReachExact E j x v₁ := reachExact_mono (fun _ _ h => h.2.2) wk2
  have hcyc : ReachExact E (1 + m + j) v₁ v₁ :=
    reachExact_trans (reachExact_trans (reachExact_one_iff.mpr hv₁t) wk1) hwk2
  exact hfree (1 + m + j) (by omega) (by omega) v₁ hcyc

/-! ### 3. Pure-`ℕ` `AboveDiagonalAll` Exponential Contraction & 3-Term Binomial Lower Bound -/

/-- Punctured ball of radius `k` inside `(W, E)` starting from `u₀ ∈ W`. -/
def puncIn {V : Type*} (E : V → V → Prop) (W : Finset V) (u₀ : V) (k : ℕ) : Finset V :=
  W.filter (fun x => ∃ m, 1 ≤ m ∧ m ≤ k ∧ ReachExact (SubE E W) m u₀ x)

/-- Closed ball of radius `k` inside `(W, E)` starting from `u₀ ∈ W`. -/
def ballIn {V : Type*} (E : V → V → Prop) (W : Finset V) (u₀ : V) (k : ℕ) : Finset V :=
  W.filter (fun x => ∃ m ≤ k, ReachExact (SubE E W) m u₀ x)

lemma puncIn_mono {V : Type*} {E : V → V → Prop} {W : Finset V} {u₀ : V} {a b : ℕ} (hab : a ≤ b) :
    puncIn E W u₀ a ⊆ puncIn E W u₀ b := fun _ hx => by
  rcases mem_filter.mp hx with ⟨hxW, m, hm1, hma, hwk⟩
  exact mem_filter.mpr ⟨hxW, m, hm1, le_trans hma hab, hwk⟩

/-- Pure `AboveDiagonalAll` exponential contraction of `q² − |puncIn E W u₀ (t + 1)|`:
    if every `x ∈ ballIn E W u₀ s` (`s < t_max`, `t_max < q`) has `q + 1 ≤ d⁺_W(x)`, then
    `q ^ t * (q * q - (puncIn E W u₀ (t + 1)).card) ≤ (q - 1) ^ t * ((q - 1) * q)` for `t < t_max`. -/
theorem above_diag_ball_recurrence.{u} {V : Type u} {E : V → V → Prop} {W : Finset V}
    {q t_max : ℕ} {u₀ : V}
    (hq2 : 2 ≤ q) (htq : t_max < q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hu₀ : u₀ ∈ W)
    (hdeg : ∀ s < t_max, ∀ x ∈ ballIn E W u₀ s, q + 1 ≤ (outNIn E W x).card) :
    ∀ t < t_max,
      q ^ t * (q * q - (puncIn E W u₀ (t + 1)).card) ≤
        (q - 1) ^ t * ((q - 1) * q) := by
  intro t
  induction t with
  | zero =>
    intro h0
    simp only [pow_zero, one_mul, Nat.zero_add]
    have hsub : outNIn E W u₀ ⊆ puncIn E W u₀ 1 := fun y hy => by
      rcases mem_filter.mp hy with ⟨hyW, huy⟩
      exact mem_filter.mpr ⟨hyW, 1, le_refl 1, le_refl 1, reachExact_one_iff.mpr ⟨hu₀, hyW, huy⟩⟩
    have hdu := hdeg 0 h0 u₀ (mem_filter.mpr ⟨hu₀, 0, le_refl 0, rfl⟩)
    have h1 := hdu.trans (card_le_card hsub)
    have hmul : (q - 1) * q + q = q * q := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.add_sub_cancel]; ring
    omega
  | succ t ih =>
    intro ht1
    have ih' := ih (by omega)
    set S := puncIn E W u₀ (t + 1)
    set Snext := puncIn E W u₀ (t + 2)
    set Lnxt := Snext \ S
    have hS_sub : S ⊆ Snext := puncIn_mono (by omega)
    have hcard_next : Snext.card = S.card + Lnxt.card := by
      have := card_sdiff_add_card_eq_card hS_sub; dsimp only [Lnxt]; omega
    by_cases hfull : q * q ≤ Snext.card
    · have h0 : q * q - Snext.card = 0 := by omega
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
    · have hstep_ineq : q * (q * q - (S.card + Lnxt.card)) ≤
          (q - 1) * (q * q - S.card) := by
        by_cases ha_big : q ≤ Lnxt.card
        · zify [show S.card + Lnxt.card ≤ q * q by omega,
                show S.card ≤ q * q by omega, show 1 ≤ q by omega]
          have h1 : (q : ℤ) ≤ (Lnxt.card : ℤ) := by exact_mod_cast ha_big
          have hS0 : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg _
          have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg _
          nlinarith only [h1, hS0, hq0]
        · have ha_lt : Lnxt.card < q := by omega
          have hSne : S.Nonempty := by
            have hsub0 : outNIn E W u₀ ⊆ puncIn E W u₀ 1 := fun y hy => by
              rcases mem_filter.mp hy with ⟨hyW, huy⟩
              exact mem_filter.mpr ⟨hyW, 1, le_refl 1, le_refl 1,
                reachExact_one_iff.mpr ⟨hu₀, hyW, huy⟩⟩
            have hsub1 : outNIn E W u₀ ⊆ S := hsub0.trans (puncIn_mono (by omega))
            have hdu := hdeg 0 (by omega) u₀ (mem_filter.mpr ⟨hu₀, 0, le_refl 0, rfl⟩)
            exact card_pos.mp (by have := hdu.trans (card_le_card hsub1); omega)
          have hSdeg : ∀ x ∈ S, q - Lnxt.card ≤ (outNIn E S x).card := by
            intro x hx
            rcases mem_filter.mp hx with ⟨hxW, m, hm1, hmt, hwk⟩
            have hxB : x ∈ ballIn E W u₀ (t + 1) := mem_filter.mpr ⟨hxW, m, hmt, hwk⟩
            have hdx := hdeg (t + 1) ht1 x hxB
            have hsplit : outNIn E W x ⊆ outNIn E S x ∪ Lnxt := by
              intro y hy
              rcases mem_filter.mp hy with ⟨hyW, hxy⟩
              have hy_next : y ∈ Snext :=
                mem_filter.mpr ⟨hyW, m + 1, by omega, by omega, ⟨x, hwk, hxW, hyW, hxy⟩⟩
              by_cases hyS : y ∈ S
              · exact mem_union_left _ (mem_filter.mpr ⟨hyS, hxy⟩)
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hy_next, hyS⟩)
            have hc := hdx.trans ((card_le_card hsplit).trans (card_union_le _ _))
            omega
          have hbig := aboveDiagCH_finset hCH (d := q - Lnxt.card) (by omega) (by omega)
            hfree hSne hSdeg
          zify [show S.card + Lnxt.card ≤ q * q by omega,
                show S.card ≤ q * q by omega, show 1 ≤ q by omega,
                show Lnxt.card ≤ q by omega] at hbig ⊢
          nlinarith only [hbig]
      calc q ^ (t + 1) * (q * q - Snext.card)
          = q ^ t * (q * (q * q - (S.card + Lnxt.card))) := by rw [hcard_next, pow_succ]; ring
        _ ≤ q ^ t * ((q - 1) * (q * q - S.card)) := Nat.mul_le_mul_left _ hstep_ineq
        _ = (q - 1) * (q ^ t * (q * q - S.card)) := by ring
        _ ≤ (q - 1) * ((q - 1) ^ t * ((q - 1) * q)) := Nat.mul_le_mul_left _ ih'
        _ = (q - 1) ^ (t + 1) * ((q - 1) * q) := by rw [pow_succ]; ring

/-- Pure-`ℕ` 3-term binomial lower bound on `6 * q ^ m` (`1 ≤ q`, `3 ≤ m`). -/
theorem binomial_three_term_nat {q : ℕ} (hq1 : 1 ≤ q) :
    ∀ m, 3 ≤ m →
      (q - 1) ^ (m - 3) *
        (6 * (q - 1) ^ 3 + 6 * m * (q - 1) ^ 2 + 3 * m * (m - 1) * (q - 1) + m * (m - 1) * (m - 2)) ≤
        6 * q ^ m := by
  intro m hm3
  induction m, hm3 using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul]
    set a := q - 1
    have hq_eq : q = a + 1 := by dsimp only [a]; omega
    rw [hq_eq]; ring_nf; exact le_rfl
  | succ m hm3 ih =>
    set a := q - 1
    have hq_eq : q = a + 1 := by dsimp only [a]; omega
    have hstep_poly :
        a * (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
              (m + 1) * (m + 1 - 1) * (m + 1 - 2)) ≤
          q * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2)) := by
      rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega, hq_eq]
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega]
      have hmnn : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
        have h1 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have h2 : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
        have h3 : (0 : ℤ) ≤ (m : ℤ) - 2 := by omega
        positivity
      have hid : ((a : ℤ) + 1) * (6 * (a : ℤ) ^ 3 + 6 * (m : ℤ) * (a : ℤ) ^ 2 +
            3 * (m : ℤ) * ((m : ℤ) - 1) * (a : ℤ) + (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)) -
          (a : ℤ) * (6 * (a : ℤ) ^ 3 + 6 * ((m : ℤ) + 1) * (a : ℤ) ^ 2 +
            3 * ((m : ℤ) + 1) * (m : ℤ) * (a : ℤ) + ((m : ℤ) + 1) * (m : ℤ) * ((m : ℤ) - 1)) =
          (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by ring
      linarith
    have hpow : a ^ (m + 1 - 3) = a ^ (m - 3) * a := by
      rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]
    calc a ^ (m + 1 - 3) *
          (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
            (m + 1) * (m + 1 - 1) * (m + 1 - 2))
        = a ^ (m - 3) * (a * (6 * a ^ 3 + 6 * (m + 1) * a ^ 2 + 3 * (m + 1) * (m + 1 - 1) * a +
            (m + 1) * (m + 1 - 1) * (m + 1 - 2))) := by rw [hpow, Nat.mul_assoc]
      _ ≤ a ^ (m - 3) * (q * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2))) :=
          Nat.mul_le_mul_left _ hstep_poly
      _ = q * (a ^ (m - 3) * (6 * a ^ 3 + 6 * m * a ^ 2 + 3 * m * (m - 1) * a + m * (m - 1) * (m - 2))) := by ring
      _ ≤ q * (6 * q ^ m) := Nat.mul_le_mul_left q ih
      _ = 6 * q ^ (m + 1) := by rw [pow_succ]; ring

/-! ### 4. Master All-`Δ` Fan-Target Zero-Backarc Theorem & Uniform / Small-`Δ` Corollaries -/

/-- **Abstract All-`Δ` Core (`fan_target_zero_backarc_of_binom`):**
    Given ANY `(q, Δ)` (`2 ≤ Δ`, `3 * Δ + 4 ≤ q`) satisfying the single 3-term binomial inequality,
    EVERY vertex `z₀ ∈ L j` of ANY fan target layer (`IsMinFanDelta E q Δ Nprev (L j)`) sends
    **ZERO** arcs into `U_j = (Icc 1 (j - 1)).biUnion L` (BOTH odd and even `q`, NO `M_j` needed!). -/
theorem fan_target_zero_backarc_of_binom.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {L : ℕ → Finset V} {Nprev : Finset V} {q Δ j : ℕ} {z₀ : V}
    (hΔ2 : 2 ≤ Δ) (hq_lo : 3 * Δ + 4 ≤ q)
    (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, q + Δ ≤ (outN E x).card)
    (hj2 : 2 ≤ j)
    (hstep : ∀ i, 1 ≤ i → i ≤ j - 1 → ∀ x ∈ L i, outN E x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + Δ))
    (hprev_card : (L (j - 1)).card ≤ q + Δ)
    (hNprev_sub : Nprev ⊆ L (j - 1))
    (hfan : IsMinFanDelta E q Δ Nprev (L j))
    (hz₀ : z₀ ∈ L j)
    (hbinom_pos :
      let m : ℤ := (q : ℤ) - 3 * (Δ : ℤ) - 1
      let Den : ℤ := 6 * ((q : ℤ) - 1) ^ 3 + 6 * m * ((q : ℤ) - 1) ^ 2 +
        3 * m * (m - 1) * ((q : ℤ) - 1) + m * (m - 1) * (m - 2)
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) <
        Den * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 4) * ((q : ℤ) + (Δ : ℤ)))) :
    Disjoint (outN E z₀) ((Icc 1 (j - 1)).biUnion L) := by
  set U_prev := (Icc 1 (j - 2)).biUnion L
  set R_prev := L (j - 1) \ Nprev
  have hR_le : R_prev.card ≤ Δ - 1 := by
    have := card_sdiff_add_card_eq_card hNprev_sub
    have := hfan.2.1
    dsimp only [R_prev]; omega
  have hno_hit_Nprev : ∀ x ∈ Nprev, ∀ m, m + 2 * Δ ≤ q → ¬ ReachExact E m z₀ x :=
    fun x hx m hm => minFanDelta_no_short_walk_T_to_N' (by omega) (by omega) hCH hfree hmin hfan hz₀ hx hm
  refine disjoint_left.mpr fun u₁ hu₁_out hu₁_Uj => ?_
  have hz₀_u₁ : E z₀ u₁ := (mem_filter.mp hu₁_out).2
  -- Step 1: Produce `uStar ∈ U_prev` reachable from `z₀` in `≤ Δ` steps (via sink of `R_prev`-reachable set!)
  have hex_uStar : ∃ uStar ∈ U_prev, ∃ l ≤ Δ, ReachExact E l z₀ uStar := by
    rcases mem_biUnion.mp hu₁_Uj with ⟨i, hi, hu₁i⟩
    rcases mem_Icc.mp hi with ⟨hi1, hij1⟩
    by_cases hi_lt : i ≤ j - 2
    · exact ⟨u₁, mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hi_lt⟩, hu₁i⟩,
        1, by omega, reachExact_one_iff.mpr hz₀_u₁⟩
    · have hi_eq : i = j - 1 := by omega
      have hu₁_Lprev : u₁ ∈ L (j - 1) := hi_eq ▸ hu₁i
      have hu₁_notN : u₁ ∉ Nprev := fun hm =>
        hno_hit_Nprev u₁ hm 1 (by omega) (reachExact_one_iff.mpr hz₀_u₁)
      have hu₁_R : u₁ ∈ R_prev := mem_sdiff.mpr ⟨hu₁_Lprev, hu₁_notN⟩
      let R_all := R_prev.filter (fun w => ∃ l, ReachExact (SubE E R_prev) l u₁ w)
      have hRall_sub : R_all ⊆ R_prev := filter_subset _ _
      have hu₁_Rall : u₁ ∈ R_all := mem_filter.mpr ⟨hu₁_R, 0, rfl⟩
      have hRall_ne : R_all.Nonempty := ⟨u₁, hu₁_Rall⟩
      -- By `CH(q, 1)` on `R_all` (`|R_all| ≤ Δ - 1 < q`), `R_all` has a sink `u_sink`!
      have hex_sink : ∃ u_sink ∈ R_all, (outNIn E R_all u_sink).card = 0 := by
        by_contra! hall
        have hbig := aboveDiagCH_finset hCH (d := 1) (le_refl 1) (by omega) hfree hRall_ne
          (fun x hx => by have := hall x hx; omega)
        have hle := card_le_card hRall_sub
        omega
      rcases hex_sink with ⟨u_sink, hu_sink_Rall, hu_sink0⟩
      have hu_sink_R : u_sink ∈ R_prev := hRall_sub hu_sink_Rall
      have hu_sink_Lprev : u_sink ∈ L (j - 1) := (mem_sdiff.mp hu_sink_R).1
      rcases exists_short_walk_le_card_sub_one hu₁_R (mem_filter.mp hu_sink_Rall).2 with
        ⟨l_R, hlR, hwk_R⟩
      have hwk_z0_sink : ReachExact E (1 + l_R) z₀ u_sink :=
        reachExact_trans (reachExact_one_iff.mpr hz₀_u₁) (reachExact_mono (fun _ _ h => h.2.2) hwk_R)
      -- `u_sink` has 0 arcs into `R_prev`, 0 arcs into `Nprev`, and cannot hit `z₀`, so `outN E u_sink \ U_prev ⊆ (L j).erase z₀`!
      have hsub_out : outN E u_sink \ U_prev ⊆ (L j).erase z₀ := by
        intro y hy
        rcases mem_sdiff.mp hy with ⟨hy_out, hy_notU⟩
        have hsy : E u_sink y := (mem_filter.mp hy_out).2
        rcases mem_biUnion.mp (hstep (j - 1) (by omega) le_rfl u_sink hu_sink_Lprev hy_out) with
          ⟨a, ha, hya⟩
        rcases mem_Icc.mp ha with ⟨ha1, haj⟩
        have haj' : a ≤ j := by omega
        by_cases ha_prev : a ≤ j - 2
        · exact (hy_notU (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩)).elim
        · by_cases ha_j1 : a = j - 1
          · exfalso
            have hyL : y ∈ L (j - 1) := ha_j1 ▸ hya
            by_cases hyN : y ∈ Nprev
            · exact hno_hit_Nprev y hyN (1 + l_R + 1) (by omega) ⟨u_sink, hwk_z0_sink, hsy⟩
            · have hyR : y ∈ R_prev := mem_sdiff.mpr ⟨hyL, hyN⟩
              have hyRall : y ∈ R_all :=
                mem_filter.mpr ⟨hyR, l_R + 1, ⟨u_sink, hwk_R, hu_sink_R, hyR, hsy⟩⟩
              have hpos : 0 < (outNIn E R_all u_sink).card :=
                card_pos.mpr ⟨y, mem_filter.mpr ⟨hyRall, hsy⟩⟩
              omega
          · have ha_j : a = j := by omega
            have hyLj : y ∈ L j := ha_j ▸ hya
            refine mem_erase.mpr ⟨?_, hyLj⟩
            intro heq
            rw [heq] at hsy
            exact hfree (1 + l_R + 1) (by omega) (by omega) z₀ ⟨u_sink, hwk_z0_sink, hsy⟩
      have hcard_erase : ((L j).erase z₀).card = q + Δ - 2 := by
        rw [card_erase_of_mem hz₀, hfan.2.2.2.1]; omega
      have hex_in : (outN E u_sink ∩ U_prev).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        have hsub_s : outN E u_sink ⊆ outN E u_sink \ U_prev := fun y hy =>
          mem_sdiff.mpr ⟨hy, fun hU => by
            have : y ∈ outN E u_sink ∩ U_prev := mem_inter.mpr ⟨hy, hU⟩
            rw [h0] at this; exact notMem_empty y this⟩
        have hc := (hmin u_sink).trans ((card_le_card hsub_s).trans (card_le_card hsub_out))
        omega
      rcases hex_in with ⟨uStar, huStar⟩
      rcases mem_inter.mp huStar with ⟨huStar_out, huStar_U⟩
      exact ⟨uStar, huStar_U, 1 + l_R + 1, by omega,
        ⟨u_sink, hwk_z0_sink, (mem_filter.mp huStar_out).2⟩⟩
  rcases hex_uStar with ⟨uStar, huStar_U, lStar, hlStar, wkStar⟩
  -- Step 2: Every `x ∈ ballIn E U_prev uStar s` (`s < q - 3 * Δ`) has `(outNIn E U_prev x).card ≥ q + 1`!
  have hdeg_U : ∀ s < q - 3 * Δ, ∀ x ∈ ballIn E U_prev uStar s, q + 1 ≤ (outNIn E U_prev x).card := by
    intro s hs x hxB
    rcases mem_filter.mp hxB with ⟨hxU, m, hms, wk_x⟩
    rcases mem_biUnion.mp hxU with ⟨i, hi, hxi⟩
    have hsplit : outN E x ⊆ outNIn E U_prev x ∪ R_prev := by
      intro y hy
      have hxy : E x y := (mem_filter.mp hy).2
      rcases mem_biUnion.mp (hstep i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) x hxi hy) with
        ⟨a, ha, hya⟩
      rcases mem_Icc.mp ha with ⟨ha1, hai1⟩
      by_cases ha_prev : a ≤ j - 2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨ha1, ha_prev⟩, hya⟩, hxy⟩)
      · have ha_eq : a = j - 1 := by have := (mem_Icc.mp hi).2; omega
        have hyL : y ∈ L (j - 1) := ha_eq ▸ hya
        have hyNotN : y ∉ Nprev := fun hm =>
          hno_hit_Nprev y hm (lStar + m + 1) (by omega)
            ⟨x, reachExact_trans wkStar (reachExact_mono (fun _ _ h => h.2.2) wk_x), hxy⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨hyL, hyNotN⟩)
    have hc := (hmin x).trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  -- Step 3: Apply `above_diag_ball_recurrence` at `m = q - 3 * Δ - 1` + `binomial_three_term_nat`!
  set m := q - 3 * Δ - 1
  have hm3 : 3 ≤ m := by dsimp only [m]; omega
  have hrec := above_diag_ball_recurrence (E := E) (W := U_prev) (q := q) (t_max := q - 3 * Δ)
    (u₀ := uStar) (by omega) (by omega) hCH hfree huStar_U hdeg_U m (by dsimp only [m]; omega)
  have hSp_le : (puncIn E U_prev uStar (m + 1)).card ≤ U_prev.card :=
    card_le_card (filter_subset _ _)
  set Den := 6 * (q - 1) ^ 3 + 6 * m * (q - 1) ^ 2 + 3 * m * (m - 1) * (q - 1) + m * (m - 1) * (m - 2)
  have hbin := binomial_three_term_nat (q := q) (by omega) m hm3
  have hrec' : q ^ m * (q * q - U_prev.card) ≤ (q - 1) ^ m * ((q - 1) * q) :=
    (Nat.mul_le_mul_left (q ^ m) (Nat.sub_le_sub_left hSp_le _)).trans hrec
  have hmul6 : (q - 1) ^ (m - 3) * (Den * (q * q - U_prev.card)) ≤
      (q - 1) ^ (m - 3) * (6 * (q - 1) ^ 3 * ((q - 1) * q)) := by
    calc (q - 1) ^ (m - 3) * (Den * (q * q - U_prev.card))
        = ((q - 1) ^ (m - 3) * Den) * (q * q - U_prev.card) := by ring
      _ ≤ (6 * q ^ m) * (q * q - U_prev.card) := Nat.mul_le_mul_right _ hbin
      _ = 6 * (q ^ m * (q * q - U_prev.card)) := by ring
      _ ≤ 6 * ((q - 1) ^ m * ((q - 1) * q)) := Nat.mul_le_mul_left 6 hrec'
      _ = (q - 1) ^ (m - 3) * (6 * (q - 1) ^ 3 * ((q - 1) * q)) := by
          have hp : (q - 1) ^ m = (q - 1) ^ (m - 3) * (q - 1) ^ 3 := by
            rw [← pow_add, Nat.sub_add_cancel hm3]
          rw [hp]; ring
  have hDen_le : Den * (q * q - U_prev.card) ≤ 6 * (q - 1) ^ 3 * ((q - 1) * q) :=
    Nat.le_of_mul_le_mul_left hmul6 (pow_pos (by omega) _)
  have h2U_le : 2 * U_prev.card ≤ (q - 4) * (q + Δ) := by
    have h2b : 2 * (q / 2 - 2) ≤ q - 4 := by omega
    calc 2 * U_prev.card ≤ 2 * ((q / 2 - 2) * (q + Δ)) := Nat.mul_le_mul_left 2 hU_prev_card
      _ = (2 * (q / 2 - 2)) * (q + Δ) := by ring
      _ ≤ (q - 4) * (q + Δ) := Nat.mul_le_mul_right (q + Δ) h2b
  have hU_lt : U_prev.card ≤ q * q := by
    have h1 : (q - 4) * (q + Δ) ≤ q * (2 * q) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : q * (2 * q) = 2 * (q * q) := by ring
    omega
  have h2UZ : 2 * (U_prev.card : ℤ) ≤ ((q : ℤ) - 4) * ((q : ℤ) + (Δ : ℤ)) := by
    have hZ : ((2 * U_prev.card : ℕ) : ℤ) ≤ (((q - 4) * (q + Δ) : ℕ) : ℤ) := by exact_mod_cast h2U_le
    push_cast at hZ
    rw [Nat.cast_sub (by omega : 4 ≤ q)] at hZ
    push_cast at hZ; exact hZ
  have hDenZ : (Den : ℤ) * (2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 4) * ((q : ℤ) + (Δ : ℤ))) ≤
      12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by
    have h1 : (Den : ℤ) * (2 * ((q * q - U_prev.card : ℕ) : ℤ)) ≤
        12 * (((q - 1 : ℕ) : ℤ) ^ 3 * (((q - 1 : ℕ) : ℤ) * (q : ℤ))) := by
      have hZ : ((Den * (q * q - U_prev.card) : ℕ) : ℤ) ≤
          ((6 * (q - 1) ^ 3 * ((q - 1) * q) : ℕ) : ℤ) := by exact_mod_cast hDen_le
      push_cast at hZ; linarith
    have h2 : 2 * (q : ℤ) * (q : ℤ) - ((q : ℤ) - 4) * ((q : ℤ) + (Δ : ℤ)) ≤
        2 * ((q * q - U_prev.card : ℕ) : ℤ) := by
      rw [Nat.cast_sub hU_lt]; push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Den)
    have hq1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hq1Z] at h1
    have hid : 12 * (((q : ℤ) - 1) ^ 3 * (((q : ℤ) - 1) * (q : ℤ))) =
        12 * ((q : ℤ) - 1) ^ 4 * (q : ℤ) := by ring
    linarith
  have hDen_cast : (Den : ℤ) = 6 * ((q : ℤ) - 1) ^ 3 +
      6 * ((q : ℤ) - 3 * (Δ : ℤ) - 1) * ((q : ℤ) - 1) ^ 2 +
      3 * ((q : ℤ) - 3 * (Δ : ℤ) - 1) * (((q : ℤ) - 3 * (Δ : ℤ) - 1) - 1) * ((q : ℤ) - 1) +
      ((q : ℤ) - 3 * (Δ : ℤ) - 1) * (((q : ℤ) - 3 * (Δ : ℤ) - 1) - 1) *
        (((q : ℤ) - 3 * (Δ : ℤ) - 1) - 2) := by
    dsimp only [Den, m]
    have h1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
    have h2 : ((q - 3 * Δ - 1 : ℕ) : ℤ) = (q : ℤ) - 3 * (Δ : ℤ) - 1 := by omega
    have h3 : ((q - 3 * Δ - 1 - 1 : ℕ) : ℤ) = ((q : ℤ) - 3 * (Δ : ℤ) - 1) - 1 := by omega
    have h4 : ((q - 3 * Δ - 1 - 2 : ℕ) : ℤ) = ((q : ℤ) - 3 * (Δ : ℤ) - 1) - 2 := by omega
    push_cast [h1, h2, h3, h4]; ring
  dsimp only at hbinom_pos
  rw [← hDen_cast] at hbinom_pos
  linarith

/-- **Headline Uniform Linear-Cone Theorem (`fan_target_zero_backarc_all_delta`, ALL `Δ ≥ 2`, `14 * Δ ≤ q`, Odd & Even `q`!):** -/
theorem fan_target_zero_backarc_all_delta.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {L : ℕ → Finset V} {Nprev : Finset V} {q Δ j : ℕ} {z₀ : V}
    (hΔ2 : 2 ≤ Δ) (hcone : 14 * Δ ≤ q)
    (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, q + Δ ≤ (outN E x).card) (hj2 : 2 ≤ j)
    (hstep : ∀ i, 1 ≤ i → i ≤ j - 1 → ∀ x ∈ L i, outN E x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + Δ))
    (hprev_card : (L (j - 1)).card ≤ q + Δ)
    (hNprev_sub : Nprev ⊆ L (j - 1)) (hfan : IsMinFanDelta E q Δ Nprev (L j)) (hz₀ : z₀ ∈ L j) :
    Disjoint (outN E z₀) ((Icc 1 (j - 1)).biUnion L) := by
  refine fan_target_zero_backarc_of_binom hΔ2 (by omega) hCH hfree hmin hj2 hstep
    hU_prev_card hprev_card hNprev_sub hfan hz₀ ?_
  dsimp only
  set d : ℤ := (Δ : ℤ) - 2
  set v : ℤ := (q : ℤ) - 14 * (Δ : ℤ)
  have hd : 0 ≤ d := by dsimp only [d]; omega
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hΔZ : (Δ : ℤ) = d + 2 := by dsimp only [d]; ring
  have hqZ : (q : ℤ) = 14 * (d + 2) + v := by dsimp only [d, v]; ring
  have hpos : (0 : ℤ) <
      64078 * d ^ 5 + 154755 * d ^ 4 * v + 2990614 * d ^ 4 + 42101 * d ^ 3 * v ^ 2 +
      1902641 * d ^ 3 * v + 20766384 * d ^ 3 + 4523 * d ^ 2 * v ^ 3 + 322962 * d ^ 2 * v ^ 2 +
      7572196 * d ^ 2 * v + 58002248 * d ^ 2 + 219 * d * v ^ 4 + 21395 * d * v ^ 3 +
      777256 * d * v ^ 2 + 12416828 * d * v + 73384184 * d + 4 * v ^ 5 + 496 * v ^ 4 +
      24472 * v ^ 3 + 599744 * v ^ 2 + 7289812 * v + 35091120 := by positivity
  rw [← sub_pos]
  exact lt_of_lt_of_eq hpos (by rw [hqZ, hΔZ]; ring)

/-- **Tight `Δ = 2` Specialization (`r = q + 2`, ALL `q ≥ 11`, Odd & Even `q`!):** -/
theorem fan_target_zero_backarc_delta2.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {L : ℕ → Finset V} {Nprev : Finset V} {q j : ℕ} {z₀ : V}
    (hq : 11 ≤ q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, q + 2 ≤ (outN E x).card) (hj2 : 2 ≤ j)
    (hstep : ∀ i, 1 ≤ i → i ≤ j - 1 → ∀ x ∈ L i, outN E x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 2))
    (hprev_card : (L (j - 1)).card ≤ q + 2)
    (hNprev_sub : Nprev ⊆ L (j - 1)) (hfan : IsMinFanDelta E q 2 Nprev (L j)) (hz₀ : z₀ ∈ L j) :
    Disjoint (outN E z₀) ((Icc 1 (j - 1)).biUnion L) := by
  refine fan_target_zero_backarc_of_binom (by omega) (by omega) hCH hfree hmin hj2 hstep
    hU_prev_card hprev_card hNprev_sub hfan hz₀ ?_
  dsimp only
  set v : ℤ := (q : ℤ) - 11
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hqZ : (q : ℤ) = v + 11 := by dsimp only [v]; ring
  have hpos : (0 : ℤ) < 4 * v ^ 5 + 156 * v ^ 4 + 2304 * v ^ 3 + 15216 * v ^ 2 + 38768 * v + 6384 := by positivity
  rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by rw [hqZ]; push_cast; ring)

/-- **Tight `Δ = 3` Specialization (`r = q + 3`, ALL `q ≥ 24`, Odd & Even `q` — down from `77` odd-only!):** -/
theorem fan_target_zero_backarc_delta3.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {L : ℕ → Finset V} {Nprev : Finset V} {q j : ℕ} {z₀ : V}
    (hq : 24 ≤ q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, q + 3 ≤ (outN E x).card) (hj2 : 2 ≤ j)
    (hstep : ∀ i, 1 ≤ i → i ≤ j - 1 → ∀ x ∈ L i, outN E x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 3))
    (hprev_card : (L (j - 1)).card ≤ q + 3)
    (hNprev_sub : Nprev ⊆ L (j - 1)) (hfan : IsMinFanDelta E q 3 Nprev (L j)) (hz₀ : z₀ ∈ L j) :
    Disjoint (outN E z₀) ((Icc 1 (j - 1)).biUnion L) := by
  refine fan_target_zero_backarc_of_binom (by omega) (by omega) hCH hfree hmin hj2 hstep
    hU_prev_card hprev_card hNprev_sub hfan hz₀ ?_
  dsimp only
  set v : ℤ := (q : ℤ) - 24
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hqZ : (q : ℤ) = v + 24 := by dsimp only [v]; ring
  have hpos : (0 : ℤ) < 4 * v ^ 5 + 355 * v ^ 4 + 11870 * v ^ 3 + 177683 * v ^ 2 + 1021044 * v + 299952 := by positivity
  rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by rw [hqZ]; push_cast; ring)

/-- **Tight `Δ = 4` Specialization (`r = q + 4`, ALL `q ≥ 38`, Odd & Even `q` — brand-new Pillar 1 for `r = q + 4`!):** -/
theorem fan_target_zero_backarc_delta4.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {L : ℕ → Finset V} {Nprev : Finset V} {q j : ℕ} {z₀ : V}
    (hq : 38 ≤ q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, q + 4 ≤ (outN E x).card) (hj2 : 2 ≤ j)
    (hstep : ∀ i, 1 ≤ i → i ≤ j - 1 → ∀ x ∈ L i, outN E x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 4))
    (hprev_card : (L (j - 1)).card ≤ q + 4)
    (hNprev_sub : Nprev ⊆ L (j - 1)) (hfan : IsMinFanDelta E q 4 Nprev (L j)) (hz₀ : z₀ ∈ L j) :
    Disjoint (outN E z₀) ((Icc 1 (j - 1)).biUnion L) := by
  refine fan_target_zero_backarc_of_binom (by omega) (by omega) hCH hfree hmin hj2 hstep
    hU_prev_card hprev_card hNprev_sub hfan hz₀ ?_
  dsimp only
  set v : ℤ := (q : ℤ) - 38
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hqZ : (q : ℤ) = v + 38 := by dsimp only [v]; ring
  have hpos : (0 : ℤ) < 4 * v ^ 5 + 574 * v ^ 4 + 31066 * v ^ 3 + 756212 * v ^ 2 + 7199884 * v + 6297864 := by positivity
  rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by rw [hqZ]; push_cast; ring)

/-- **Tight `Δ = 5` Specialization (`r = q + 5`, ALL `q ≥ 51`, Odd & Even `q`!):** -/
theorem fan_target_zero_backarc_delta5.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {L : ℕ → Finset V} {Nprev : Finset V} {q j : ℕ} {z₀ : V}
    (hq : 51 ≤ q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, q + 5 ≤ (outN E x).card) (hj2 : 2 ≤ j)
    (hstep : ∀ i, 1 ≤ i → i ≤ j - 1 → ∀ x ∈ L i, outN E x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 5))
    (hprev_card : (L (j - 1)).card ≤ q + 5)
    (hNprev_sub : Nprev ⊆ L (j - 1)) (hfan : IsMinFanDelta E q 5 Nprev (L j)) (hz₀ : z₀ ∈ L j) :
    Disjoint (outN E z₀) ((Icc 1 (j - 1)).biUnion L) := by
  refine fan_target_zero_backarc_of_binom (by omega) (by omega) hCH hfree hmin hj2 hstep
    hU_prev_card hprev_card hNprev_sub hfan hz₀ ?_
  dsimp only
  set v : ℤ := (q : ℤ) - 51
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hqZ : (q : ℤ) = v + 51 := by dsimp only [v]; ring
  have hpos : (0 : ℤ) < 4 * v ^ 5 + 773 * v ^ 4 + 56176 * v ^ 3 + 1824187 * v ^ 2 + 22624360 * v + 11418900 := by positivity
  rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by rw [hqZ]; push_cast; ring)

/-- **Tight `Δ = 6` Specialization (`r = q + 6`, ALL `q ≥ 64`, Odd & Even `q`!):** -/
theorem fan_target_zero_backarc_delta6.{u} {V : Type u} [Fintype V] {E : V → V → Prop}
    {L : ℕ → Finset V} {Nprev : Finset V} {q j : ℕ} {z₀ : V}
    (hq : 64 ≤ q) (hCH : AboveDiagCHUniv.{u} q) (hfree : ShortFree E q)
    (hmin : ∀ x : V, q + 6 ≤ (outN E x).card) (hj2 : 2 ≤ j)
    (hstep : ∀ i, 1 ≤ i → i ≤ j - 1 → ∀ x ∈ L i, outN E x ⊆ (Icc 1 (i + 1)).biUnion L)
    (hU_prev_card : ((Icc 1 (j - 2)).biUnion L).card ≤ (q / 2 - 2) * (q + 6))
    (hprev_card : (L (j - 1)).card ≤ q + 6)
    (hNprev_sub : Nprev ⊆ L (j - 1)) (hfan : IsMinFanDelta E q 6 Nprev (L j)) (hz₀ : z₀ ∈ L j) :
    Disjoint (outN E z₀) ((Icc 1 (j - 1)).biUnion L) := by
  refine fan_target_zero_backarc_of_binom (by omega) (by omega) hCH hfree hmin hj2 hstep
    hU_prev_card hprev_card hNprev_sub hfan hz₀ ?_
  dsimp only
  set v : ℤ := (q : ℤ) - 64
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hqZ : (q : ℤ) = v + 64 := by dsimp only [v]; ring
  have hpos : (0 : ℤ) < 4 * v ^ 5 + 972 * v ^ 4 + 88660 * v ^ 3 + 3598224 * v ^ 2 + 54873604 * v + 2563776 := by positivity
  rw [← sub_pos]; exact lt_of_lt_of_eq hpos (by rw [hqZ]; push_cast; ring)

end

end Core

/-! ### 5. Axiom Guards -/

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.sinkFree_V1_card_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinkFree_V1_card_gt

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.minFanDelta_dist_V1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minFanDelta_dist_V1_le

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.fan_target_zero_backarc_all_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fan_target_zero_backarc_all_delta

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.fan_target_zero_backarc_delta2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fan_target_zero_backarc_delta2

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.fan_target_zero_backarc_delta3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fan_target_zero_backarc_delta3

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.fan_target_zero_backarc_delta4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fan_target_zero_backarc_delta4

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.fan_target_zero_backarc_delta5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fan_target_zero_backarc_delta5

/-- info: 'LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta.fan_target_zero_backarc_delta6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fan_target_zero_backarc_delta6

end LeanCH.Breakthroughs20261207.FanTargetZeroBackarcAllDelta
