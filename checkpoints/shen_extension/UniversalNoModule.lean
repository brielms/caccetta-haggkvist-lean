import checkpoints.shen_extension.FlatPeelReach

/-!
# Universal All-`q` Subset Detour & One-Sided Module Elimination via `ForwardMerge.NativeMergePays`

A 100%-general Door-2 structural theorem family for EVERY `q ≥ 2` and EVERY subgraph `E ⊆ D`
with `¬SmallRow q E V` (under `QFree D V q` and `SmallerSmallRow q V.card`):

1. **`exists_heavy_outW_in_subset`:**
   For ANY proper nonempty subset `M ⊂ V` and ANY positive strict row witness `w` on `(E, V)`,
   pairing a `RealDual` on `M` (from `SmallerSmallRow`) against `w` cancels `M` completely and
   forces a vertex `x₀ ∈ M` with `mass (V \ M) w < q * mass (outN E (V \ M) x₀) w`.
2. **`no_isolated_subset_native_merge` / `exists_short_detour_between_subset`:**
   For ANY proper subset `M ⊂ V` (`2 ≤ M.card < V.card`), if no directed path
   `x → u →^l v → y` (`x, y ∈ M`, `u, v ∈ V \ M`, `l < q - 1`, internal vertices in `V \ M`)
   exists, then `outN E (V \ M) x₀ ⊆ FlatPeelReach.interior E V (V \ M) (q - 1)`, firing
   `ForwardMerge.NativeMergePays q D V` directly on `U = V \ M`!
   Contrapositively, EVERY proper subset `M ⊂ V` (`2 ≤ |M| < |V|`) MUST have a `(V \ M)`-internal
   directed detour of length `2 ≤ L ≤ q` between two distinct vertices `x ≠ y ∈ M`.
3. **`no_out_uniform_subset_native_merge` / `no_out_uniform_subset`:**
   Instant corollary: NO proper subset `M ⊂ V` (`2 ≤ |M| < |V|`) can have uniform outgoing
   contacts into `V \ M` (`∀ x y ∈ M, ∀ u ∈ V \ M, E x u = E y u`).
4. **`no_in_uniform_subset_native_merge` / `no_in_uniform_subset`:**
   Instant corollary (DIRECTLY under `¬SmallRow q E V`, without graph reversal!): NO proper
   subset `M ⊂ V` (`2 ≤ |M| < |V|`) can have uniform incoming contacts from `V \ M`
   (`∀ x y ∈ M, ∀ u ∈ V \ M, E u x = E u y`).
5. **`no_W_dominated_pair_native_merge` / `no_W_dominated_pair`:**
   Instant corollary for `M = {x, y}` (`|V| ≥ 3`): NO distinct `x, y ∈ V` can satisfy
   `outN E (V \ {x, y}) x ⊆ outN E (V \ {x, y}) y` AND `inN E (V \ {x, y}) x ⊆ inN E (V \ {x, y}) y`.

This single elementary all-`q` framework simultaneously subsumes:
- EVERY module 3-petal flower across all odd `q`,
- EVERY `C_{2q+1}[1, q+1]` non-disjoint `Iso` orbit module across all even and odd `q`,
- EVERY blowup / homogeneous / one-sided twin block `M` of ANY size `2 ≤ |M| < |V|`,
with ZERO `U₁`-flatness, ZERO `Sat`, and ZERO symmetry assumptions.
-/

set_option autoImplicit false

namespace LeanCH.BR.Closure.UniversalNoModule
open Finset BRq2 BRq3 BR45 BRsub WeightedSD ForwardMerge FlatPeelReach

private lemma walk_sub_digraph {G₁ G₂ : CH.Digraph} {S : Finset ℕ}
    (hsub : ∀ u v, G₁ u v = true → G₂ u v = true) {a b k : ℕ} (w : Walk G₁ S a b k) :
    Walk G₂ S a b k := by
  induction w with
  | refl => exact .refl _
  | step hv hed _ ih => exact .step hv (hsub _ _ hed) ih

private lemma qfree_sub_digraph {q : ℕ} {G₁ G₂ : CH.Digraph} {V : Finset ℕ}
    (hsub : ∀ u v, G₁ u v = true → G₂ u v = true) (free : QFree G₂ V q) : QFree G₁ V q :=
  fun a k hk1 hk2 w => free a k hk1 hk2 (walk_sub_digraph hsub w)

private lemma walk_trans_local {G : CH.Digraph} {S : Finset ℕ} {a b c k l : ℕ}
    (w1 : Walk G S a b k) (w2 : Walk G S b c l) : Walk G S a c (k + l) := by
  induction w1 with
  | refl => simpa using w2
  | @step x y _ n hy hxy _ ih =>
    have := Walk.step hy hxy (ih w2)
    simpa [Nat.succ_add] using this

private lemma first_exit_from_W {G : CH.Digraph} {V W : Finset ℕ} {a b k : ℕ}
    (w : Walk G V a b k) (ha : a ∈ W) (hb : b ∉ W) :
    ∃ l < k, ∃ v ∈ W, ∃ y ∈ V \ W, Walk G W a v l ∧ G v y = true := by
  induction w with
  | refl => exact (hb ha).elim
  | @step x y _ n hyV hxy _ ih =>
    by_cases hyW : y ∈ W
    · obtain ⟨l, hlt, v, hvW, z, hzVW, wW, hvz⟩ := ih hyW hb
      exact ⟨l + 1, Nat.succ_lt_succ hlt, v, hvW, z, hzVW, .step hyW hxy wW, hvz⟩
    · exact ⟨0, Nat.zero_lt_succ n, x, ha, y, mem_sdiff.mpr ⟨hyV, hyW⟩, .refl _, hxy⟩

private lemma realMass_of_rat (S : Finset ℕ) (w : ℕ → ℚ) :
    realMass S (fun u => (w u : ℝ)) = ((mass S w : ℚ) : ℝ) := by
  simp only [realMass, mass, Rat.cast_sum]

private lemma realOutW_of_rat (E : CH.Digraph) (S : Finset ℕ) (w : ℕ → ℚ) (x : ℕ) :
    realOutW E S (fun u => (w u : ℝ)) x = ((WeightedSD.outW E S w x : ℚ) : ℝ) := by
  simp only [realOutW, WeightedSD.outW, Rat.cast_sum]
  exact sum_congr rfl fun v _ => by split_ifs <;> simp

private lemma realRow_of_rat (q : ℕ) (E : CH.Digraph) (S : Finset ℕ) (w : ℕ → ℚ) (x : ℕ) :
    realRow q E S (fun u => (w u : ℝ)) x = ((WeightedSD.row q E S w x : ℚ) : ℝ) := by
  simp only [realRow, WeightedSD.row, realOutW_of_rat]
  push_cast
  rfl

private lemma real_cross_rows_local (q : ℕ) (E : CH.Digraph) (M : Finset ℕ) (x p : ℕ → ℝ) :
    ∑ u ∈ M, p u * realRow q E M x u = ∑ u ∈ M, x u * realCol q E M p u := by
  have h1 : ∑ u ∈ M, p u * realRow q E M x u =
      (∑ u ∈ M, p u * x u) + (q : ℝ) * ∑ u ∈ M, ∑ v ∈ M, if E u v = true then p u * x v else 0 := by
    simp only [realRow, realOutW, mul_add, sum_add_distrib]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by
      rw [mul_left_comm]; congr 1; rw [mul_sum]
      exact sum_congr rfl fun v _ => by split_ifs <;> ring
  have h2 : ∑ u ∈ M, x u * realCol q E M p u =
      (∑ u ∈ M, p u * x u) + (q : ℝ) * ∑ v ∈ M, ∑ u ∈ M, if E u v = true then p u * x v else 0 := by
    simp only [realCol, realInW, mul_add, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun u _ => mul_comm _ _
    · rw [mul_sum]
      exact sum_congr rfl fun v _ => by
        rw [mul_left_comm]; congr 1; rw [mul_sum]
        exact sum_congr rfl fun u _ => by split_ifs <;> ring
  rw [h1, h2, sum_comm]

/-- **Universal Heavy-Boundary Pigeonhole for Any Proper Subset `M ⊂ V`:**
pairing a `RealDual` on `M` (from `SmallerSmallRow`) against any positive strict row witness `w`
on `(E, V)` cancels `M` completely and produces a vertex `x₀ ∈ M` whose exterior out-weight into
`V \ M` exceeds `(1 / q) * mass (V \ M) w`. -/
theorem exists_heavy_outW_in_subset {q : ℕ} {E : CH.Digraph} {V M : Finset ℕ}
    (freeE : QFree E V q) (small : SmallerSmallRow q V.card)
    (hMsub : M ⊆ V) (hMne : M.Nonempty) (hMlt : M.card < V.card)
    {w : ℕ → ℚ} (wpos : ∀ u ∈ V, 0 < w u)
    (wstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u) :
    ∃ x₀ ∈ M, mass (V \ M) w < (q : ℚ) * mass (outN E (V \ M) x₀) w := by
  classical
  let W := V \ M
  have hMneV : M ≠ V := fun heq => by rw [heq] at hMlt; omega
  have hSmallM : SmallRow q E M := small.induced freeE M hMsub hMneV
  obtain ⟨p, hp⟩ := realDual_of_smallRow hSmallM hMne
  have hdisj : Disjoint M W := disjoint_sdiff_self_right
  have hunion : M ∪ W = V := union_sdiff_of_subset hMsub
  let wR : ℕ → ℝ := fun u => (w u : ℝ)
  have hwR_nn : ∀ u ∈ V, 0 ≤ wR u := fun u hu => by
    dsimp only [wR]
    exact_mod_cast (wpos u hu).le
  have hrow_split : ∀ x ∈ M, realRow q E V wR x = realRow q E M wR x + (q : ℝ) * realOutW E W wR x := by
    intro x _
    rw [realRow, realRow, realOutW, ← hunion, sum_union hdisj]
    change wR x + (q : ℝ) * (realOutW E M wR x + realOutW E W wR x) =
      wR x + (q : ℝ) * realOutW E M wR x + (q : ℝ) * realOutW E W wR x
    ring
  have hmass_split : realMass V wR = realMass M wR + realMass W wR := by
    rw [realMass, ← hunion, sum_union hdisj]; rfl
  have hstrictR : ∀ x ∈ M, realMass V wR < realRow q E V wR x := by
    intro x hx
    dsimp only [wR]
    rw [realMass_of_rat, realRow_of_rat]
    exact_mod_cast wstrict x (hMsub hx)
  have hp_pos_some : ∃ x ∈ M, 0 < p x := by
    by_contra! hall
    have hle : realMass M p ≤ 0 := sum_nonpos fun x hx => hall x hx
    linarith [hp.normalized]
  obtain ⟨x₁, hx₁M, hpx₁⟩ := hp_pos_some
  have hsum_lt : realMass V wR < ∑ x ∈ M, p x * realRow q E V wR x := by
    have hle_all : ∀ x ∈ M, p x * realMass V wR ≤ p x * realRow q E V wR x := fun x hx =>
      mul_le_mul_of_nonneg_left (hstrictR x hx).le (hp.nonneg x hx)
    have hlt_one : p x₁ * realMass V wR < p x₁ * realRow q E V wR x₁ :=
      mul_lt_mul_of_pos_left (hstrictR x₁ hx₁M) hpx₁
    have hsum := sum_lt_sum hle_all ⟨x₁, hx₁M, hlt_one⟩
    rw [← sum_mul, show ∑ x ∈ M, p x = realMass M p from rfl, hp.normalized, one_mul] at hsum
    exact hsum
  have hsum_eq : ∑ x ∈ M, p x * realRow q E V wR x =
      (∑ x ∈ M, p x * realRow q E M wR x) + ∑ x ∈ M, p x * ((q : ℝ) * realOutW E W wR x) := by
    calc ∑ x ∈ M, p x * realRow q E V wR x
        = ∑ x ∈ M, (p x * realRow q E M wR x + p x * ((q : ℝ) * realOutW E W wR x)) :=
          sum_congr rfl fun x hx => by rw [hrow_split x hx, mul_add]
      _ = (∑ x ∈ M, p x * realRow q E M wR x) + ∑ x ∈ M, p x * ((q : ℝ) * realOutW E W wR x) :=
          sum_add_distrib
  have hcancel : ∑ x ∈ M, p x * realRow q E M wR x ≤ realMass M wR := by
    rw [real_cross_rows_local]
    calc ∑ x ∈ M, wR x * realCol q E M p x
        ≤ ∑ x ∈ M, wR x * 1 := sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hp.columns x hx) (hwR_nn x (hMsub hx))
      _ = realMass M wR := by simp [realMass]
  have havg_lt : realMass W wR < ∑ x ∈ M, p x * ((q : ℝ) * realOutW E W wR x) := by linarith
  have hex : ∃ x₀ ∈ M, realMass W wR < (q : ℝ) * realOutW E W wR x₀ := by
    by_contra! hall
    have hbound : ∑ x ∈ M, p x * ((q : ℝ) * realOutW E W wR x) ≤ realMass W wR := by
      calc ∑ x ∈ M, p x * ((q : ℝ) * realOutW E W wR x)
          ≤ ∑ x ∈ M, p x * realMass W wR := sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (hall x hx) (hp.nonneg x hx)
        _ = (∑ x ∈ M, p x) * realMass W wR := (sum_mul _ _ _).symm
        _ = realMass W wR := by rw [show ∑ x ∈ M, p x = realMass M p from rfl, hp.normalized, one_mul]
    linarith
  obtain ⟨x₀, hx₀M, hheavyR⟩ := hex
  refine ⟨x₀, hx₀M, ?_⟩
  have hheavyR' : ((mass W w : ℚ) : ℝ) < ((q : ℚ) * mass (outN E W x₀) w : ℚ) := by
    have h1 : realMass W wR = ((mass W w : ℚ) : ℝ) := realMass_of_rat W w
    have h2 : realOutW E W wR x₀ = ((mass (outN E W x₀) w : ℚ) : ℝ) := by
      rw [← outW_eq_mass]
      exact realOutW_of_rat E W w x₀
    rw [h1, h2] at hheavyR
    simpa [Rat.cast_mul, Rat.cast_natCast] using hheavyR
  exact_mod_cast hheavyR'

/-- **Master Subset-Isolation Trigger (`ForwardMerge.NativeMergePays`):**
for EVERY `q ≥ 2`, ANY `E ⊆ D` with `¬SmallRow q E V`, and ANY proper subset `M ⊂ V`
(`2 ≤ M.card < V.card`) with NO `(V \ M)`-internal directed path `x → u →^l v → y`
(`x, y ∈ M`, `u, v ∈ V \ M`, `l < q - 1`), `ForwardMerge.NativeMergePays q D V` fires directly
on `U = V \ M`! -/
theorem no_isolated_subset_native_merge {q : ℕ} {D E : CH.Digraph} {V M : Finset ℕ}
    (hsub : ∀ u v, E u v = true → D u v = true)
    (freeE : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hMsub : M ⊆ V) (hM2 : 2 ≤ M.card) (hMlt : M.card < V.card)
    (hno_detour : ∀ x ∈ M, ∀ y ∈ M, ∀ u ∈ V \ M, ∀ v ∈ V \ M, ∀ l < q - 1,
      E x u = true → Walk E (V \ M) u v l → E v y = true → False) :
    NativeMergePays q D V := by
  classical
  let W := V \ M
  have hMne : M.Nonempty := card_pos.mp (by omega)
  obtain ⟨w, wnn, _, wstrict⟩ := strict_witness_of_not_smallRow bad
  have wpos : ∀ u ∈ V, 0 < w u :=
    strict_positive_of_proper_smallRow (fun S ss ne => small.induced freeE S ss ne) w wnn wstrict
  have hunion : M ∪ W = V := union_sdiff_of_subset hMsub
  have hWroom : W.card + 1 < V.card := by
    have := card_sdiff_add_card_eq_card hMsub
    dsimp only [W]; omega
  have hWlive : W.Nonempty := by
    have := card_sdiff_add_card_eq_card hMsub
    exact card_pos.mp (by dsimp only [W]; omega)
  obtain ⟨x₀, hx₀M, hheavy⟩ :=
    exists_heavy_outW_in_subset freeE small hMsub hMne hMlt wpos wstrict
  have hsafe : outN E W x₀ ⊆ interior E V W (q - 1) := by
    intro u hu
    have huW := (mem_outN.mp hu).1
    have hx₀u := (mem_outN.mp hu).2
    refine mem_filter.mpr ⟨sdiff_subset huW, fun z hz => ?_⟩
    by_contra hzW
    obtain ⟨_, k, hk, walk⟩ := mem_ball.mp hz
    obtain ⟨l, hlk, v, hvW, y, hyVW, wW, hvy⟩ := first_exit_from_W walk huW hzW
    have hyM : y ∈ M := by
      have hyV := (mem_sdiff.mp hyVW).1
      have hyNotW := (mem_sdiff.mp hyVW).2
      rw [← hunion] at hyV
      exact (mem_union.mp hyV).resolve_right hyNotW
    exact hno_detour x₀ hx₀M y hyM u huW v hvW l (by omega) hx₀u wW hvy
  have hsurv : outN E W x₀ ⊆ rounds q E V w W (q - 1) :=
    hsafe.trans (FlatPeelReach.survives sdiff_subset (fun i hi => (wstrict i hi).le) (q - 1))
  have hsubR : ∀ l, rounds q E V w W l ⊆ V := by
    intro l
    induction l with
    | zero => exact sdiff_subset
    | succ _ prev => exact (filter_subset _ _).trans prev
  have hmono : mass (outN E W x₀) w ≤ mass (rounds q E V w W (q - 1)) w :=
    mass_mono hsurv fun i hi => (wpos i (hsubR (q - 1) hi)).le
  have hbill : mass W w ≤ (q : ℚ) * mass (rounds q E V w W (q - 1)) w :=
    hheavy.le.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg q))
  exact ⟨E, hsub, Or.inl ⟨W, sdiff_subset, hWroom, hWlive, w, wpos, wstrict, hbill⟩⟩

/-- **Universal Short-Detour Theorem for Every Proper Subset `M ⊂ V` (`2 ≤ |M| < |V|`):**
under `QFree D V q` (`2 ≤ q`), `SmallerSmallRow q V.card`, and `¬SmallRow q E V` (`E ⊆ D`),
EVERY proper subset `M ⊂ V` of size `2 ≤ |M| < |V|` admits two DISTINCT vertices `x ≠ y ∈ M`
linked by a `(V \ M)`-internal directed path `x → u →^l v → y` of length `2 ≤ l + 2 ≤ q`. -/
theorem exists_short_detour_between_subset {q : ℕ} {D E : CH.Digraph} {V M : Finset ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hMsub : M ⊆ V) (hM2 : 2 ≤ M.card) (hMlt : M.card < V.card) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ∃ u ∈ V \ M, ∃ v ∈ V \ M, ∃ l < q - 1,
      E x u = true ∧ Walk E (V \ M) u v l ∧ E v y = true := by
  by_contra! hno
  have freeE : QFree E V q := qfree_sub_digraph hsub freeD
  have hno_any : ∀ x ∈ M, ∀ y ∈ M, ∀ u ∈ V \ M, ∀ v ∈ V \ M, ∀ l < q - 1,
      E x u = true → Walk E (V \ M) u v l → E v y = true → False := by
    intro x hx y hy u hu v hv l hl hxu wW hvy
    by_cases hxy : x = y
    · subst hxy
      let wstep : Walk E V v x 1 := .step (hMsub hx) hvy (.refl _)
      let wcyc := Walk.step (sdiff_subset hu) hxu (walk_trans_local (wW.mono sdiff_subset) wstep)
      exact freeE x _ (by omega) (by omega) wcyc
    · exact hno x hx y hy hxy u hu v hv l hl hxu wW hvy
  exact ForwardMerge.no_native_merge hq freeD small
    (no_isolated_subset_native_merge hsub freeE small bad hMsub hM2 hMlt hno_any)

/-- **Universal All-`q` Right-Module Trigger (`ForwardMerge.NativeMergePays`):**
no proper subset `M ⊂ V` (`2 ≤ M.card < V.card`) can have uniform outgoing contacts into `V \ M`. -/
theorem no_out_uniform_subset_native_merge {q : ℕ} {D E : CH.Digraph} {V M : Finset ℕ}
    (hsub : ∀ u v, E u v = true → D u v = true)
    (freeE : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hMsub : M ⊆ V) (hM2 : 2 ≤ M.card) (hMlt : M.card < V.card)
    (huni : ∀ x ∈ M, ∀ y ∈ M, ∀ u ∈ V \ M, E x u = E y u) :
    NativeMergePays q D V := by
  refine no_isolated_subset_native_merge hsub freeE small bad hMsub hM2 hMlt ?_
  intro x hx y hy u hu v _ l hl hxu wW hvy
  have hyu : E y u = true := (huni y hy x hx u hu).trans hxu
  let wstep : Walk E V v y 1 := .step (hMsub hy) hvy (.refl _)
  let wcyc := Walk.step (sdiff_subset hu) hyu (walk_trans_local (wW.mono sdiff_subset) wstep)
  exact freeE y _ (by omega) (by omega) wcyc

/-- **Universal All-`q` Right-Module Elimination (`False`):** -/
theorem no_out_uniform_subset {q : ℕ} {D E : CH.Digraph} {V M : Finset ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hMsub : M ⊆ V) (hM2 : 2 ≤ M.card) (hMlt : M.card < V.card)
    (huni : ∀ x ∈ M, ∀ y ∈ M, ∀ u ∈ V \ M, E x u = E y u) : False :=
  ForwardMerge.no_native_merge hq freeD small
    (no_out_uniform_subset_native_merge hsub (qfree_sub_digraph hsub freeD) small bad hMsub hM2 hMlt huni)

/-- **Universal All-`q` Left-Module Trigger (`ForwardMerge.NativeMergePays`):**
DIRECTLY under `¬SmallRow q E V` (no graph reversal needed!): no proper subset `M ⊂ V`
(`2 ≤ M.card < V.card`) can have uniform incoming contacts from `V \ M`. -/
theorem no_in_uniform_subset_native_merge {q : ℕ} {D E : CH.Digraph} {V M : Finset ℕ}
    (hsub : ∀ u v, E u v = true → D u v = true)
    (freeE : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hMsub : M ⊆ V) (hM2 : 2 ≤ M.card) (hMlt : M.card < V.card)
    (huni : ∀ x ∈ M, ∀ y ∈ M, ∀ v ∈ V \ M, E v x = E v y) :
    NativeMergePays q D V := by
  refine no_isolated_subset_native_merge hsub freeE small bad hMsub hM2 hMlt ?_
  intro x hx y hy u hu v hv l hl hxu wW hvy
  have hvx : E v x = true := (huni x hx y hy v hv).trans hvy
  let wstep : Walk E V v x 1 := .step (hMsub hx) hvx (.refl _)
  let wcyc := Walk.step (sdiff_subset hu) hxu (walk_trans_local (wW.mono sdiff_subset) wstep)
  exact freeE x _ (by omega) (by omega) wcyc

/-- **Universal All-`q` Left-Module Elimination (`False`):** -/
theorem no_in_uniform_subset {q : ℕ} {D E : CH.Digraph} {V M : Finset ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hMsub : M ⊆ V) (hM2 : 2 ≤ M.card) (hMlt : M.card < V.card)
    (huni : ∀ x ∈ M, ∀ y ∈ M, ∀ v ∈ V \ M, E v x = E v y) : False :=
  ForwardMerge.no_native_merge hq freeD small
    (no_in_uniform_subset_native_merge hsub (qfree_sub_digraph hsub freeD) small bad hMsub hM2 hMlt huni)

/-- **Universal All-`q` Two-Sided Exterior Domination Elimination (`M = {x, y}`):**
for EVERY `q ≥ 2`, `E ⊆ D`, `¬SmallRow q E V`, and `|V| ≥ 3`, NO distinct `x, y ∈ V` can satisfy
`outN E (V \ {x, y}) x ⊆ outN E (V \ {x, y}) y` AND `inN E (V \ {x, y}) x ⊆ inN E (V \ {x, y}) y`
(even with arbitrary arcs between `x` and `y`!). -/
theorem no_W_dominated_pair_native_merge {q : ℕ} {D E : CH.Digraph} {V : Finset ℕ} {x y : ℕ}
    (hsub : ∀ u v, E u v = true → D u v = true)
    (freeE : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hxV : x ∈ V) (hyV : y ∈ V) (hxy : x ≠ y) (hV3 : 3 ≤ V.card)
    (hout_dom : ∀ u ∈ V \ {x, y}, E x u = true → E y u = true)
    (hin_dom : ∀ v ∈ V \ {x, y}, E v x = true → E v y = true) :
    NativeMergePays q D V := by
  let M : Finset ℕ := {x, y}
  have hMsub : M ⊆ V := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact hxV
    · rw [mem_singleton.mp ha']; exact hyV
  have hMcard : M.card = 2 := card_pair hxy
  refine no_isolated_subset_native_merge hsub freeE small bad hMsub (by omega) (by omega) ?_
  intro a ha b hb u hu v hv l hl hau wW hvb
  have hyu : E y u = true := by
    rcases mem_insert.mp ha with rfl | ha'
    · exact hout_dom u hu hau
    · rwa [mem_singleton.mp ha'] at hau
  have hvy : E v y = true := by
    rcases mem_insert.mp hb with rfl | hb'
    · exact hin_dom v hv hvb
    · rwa [mem_singleton.mp hb'] at hvb
  let wstep : Walk E V v y 1 := .step hyV hvy (.refl _)
  let wcyc := Walk.step (sdiff_subset hu) hyu (walk_trans_local (wW.mono sdiff_subset) wstep)
  exact freeE y _ (by omega) (by omega) wcyc

/-- **Universal All-`q` Two-Sided Exterior Domination Elimination (`False`):** -/
theorem no_W_dominated_pair {q : ℕ} {D E : CH.Digraph} {V : Finset ℕ} {x y : ℕ}
    (hq : 2 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hxV : x ∈ V) (hyV : y ∈ V) (hxy : x ≠ y) (hV3 : 3 ≤ V.card)
    (hout_dom : ∀ u ∈ V \ {x, y}, E x u = true → E y u = true)
    (hin_dom : ∀ v ∈ V \ {x, y}, E v x = true → E v y = true) : False :=
  ForwardMerge.no_native_merge hq freeD small
    (no_W_dominated_pair_native_merge hsub (qfree_sub_digraph hsub freeD) small bad
      hxV hyV hxy hV3 hout_dom hin_dom)

#print axioms exists_heavy_outW_in_subset
#print axioms no_isolated_subset_native_merge
#print axioms exists_short_detour_between_subset
#print axioms no_out_uniform_subset_native_merge
#print axioms no_out_uniform_subset
#print axioms no_in_uniform_subset_native_merge
#print axioms no_in_uniform_subset
#print axioms no_W_dominated_pair_native_merge
#print axioms no_W_dominated_pair

end LeanCH.BR.Closure.UniversalNoModule
