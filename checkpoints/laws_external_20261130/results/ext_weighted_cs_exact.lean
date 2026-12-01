import checkpoints.shen_extension.EqualLayerTransit

/-!
# Exact-Base Multi-Step Weighted Chvátal–Szemerédi & Sharp `12(k - 1)²` All-Depth Theorem

Upgrades `ext_weighted_cs_hx.lean` with the **exact `(q + 1)` Chvátal–Szemerédi base**:
`m * (q + 1) * (d + 1) + p * A.card ≤ 2 * m * (A ∪ B).card`
(Brief 4 §G: sharp threshold closing `16 k²` down to `12 (k - 1)²` with zero additive constant).

## Main results (generic in `q`, `r`, `k`; zero `sorry`; pure `ℕ` arithmetic)

1. **`chvatal_szemeredi_weighted_exact`:**
   For disjoint `A, B` (`(A ∪ B).Nonempty`), `QFree D (A ∪ B) q` (`1 ≤ q`), out-degree `≥ r` on `A`
   and `≥ d` on `B` (`1 ≤ d ≤ r`), and ANY integers `1 ≤ M ≤ r`, `1 ≤ m`, `p ≤ 2 * m` with
   `2 * m * (d + 1) ≤ (2 * m - p) * (M + 1)` and `p * B.card ≤ 2 * m * (r - M + 1)`:
   **`m * (q + 1) * (d + 1) + p * A.card ≤ 2 * m * (A ∪ B).card`**.
2. **`hx_weighted_exact_floor` & climb-ready `hx_weighted_exact_no_dip`:**
   Shape-free, `keep`-free, range-free layered consequences in the vocabulary of `CumFloorLaw`.
3. **`hx_weighted_exact_all_depths` (Brief 4 §G sharp closed form):**
   For ALL `k ≥ 2`, ALL `12 * (k - 1) ^ 2 ≤ r ≤ q` (diagonal `q = r` included, zero additive
   constant!), ALL `E_{k-1} ≥ 0` and `E_k ≥ 1`, proves `E_{k+1} ≥ 0`.
4. **Sharp small-depth no-`keep` corollaries:**
   - `radius3_floor_e2_pos_r8`: ALL `8 ≤ r ≤ q`, `E_2 ≥ 1` ⇒ `2 * r ≤ |L 2| + |L 3|` (drops diagonal `15 → 8`).
   - `radius3_floor_e2_pos_s1_all_r`: ALL `2 ≤ r`, `r + 1 ≤ q`, `E_2 ≥ 1` ⇒ `2 * r ≤ |L 2| + |L 3|` (no small-`r` gap at `s ≥ 1`!).
   - `radius4_floor_e3_pos_r42`: ALL `42 ≤ r ≤ q`, `E_2 ≥ 0, E_3 ≥ 1` ⇒ `3 * r ≤ |L 2| + |L 3| + |L 4|` (drops diagonal `51 → 42`).
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ExtWeightedCSExact
open Finset BRq2 BRq3


theorem walk_zero {D : CH.Digraph} {V : Finset ℕ} {a b : ℕ} (w : Walk D V a b 0) : a = b := by
  cases w; rfl

/-! ## Deliverable A.1: Exact Chvátal–Szemerédi (1983): `(q + 1) * (d + 1) ≤ 2 * |V|` -/

/-- In-neighborhood of `u` inside `V`. -/
def inN (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) : Finset ℕ :=
  V.filter (fun x => D x u = true)

theorem mem_inN {D : CH.Digraph} {V : Finset ℕ} {u x : ℕ} :
    x ∈ inN D V u ↔ x ∈ V ∧ D x u = true := by
  simp [inN]

/-- Handshaking lemma inside `V`: sum of in-degrees equals sum of out-degrees. -/
theorem sum_inN_eq_sum_outN (D : CH.Digraph) (V : Finset ℕ) :
    ∑ u ∈ V, (inN D V u).card = ∑ v ∈ V, (outN D V v).card := by
  have h1 : ∀ u ∈ V, (inN D V u).card = ∑ x ∈ V, if D x u = true then 1 else 0 := fun u _ => by
    rw [inN, Finset.card_filter]
  have h2 : ∀ v ∈ V, (outN D V v).card = ∑ y ∈ V, if D v y = true then 1 else 0 := fun v _ => by
    have heq : outN D V v = V.filter (fun y => D v y = true) := by
      ext y; simp [mem_outN]
    rw [heq, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Pigeonhole on vertex averages: if `|V| * m < ∑_{v ∈ V} f v` and `V` is nonempty,
some `u ∈ V` has `m + 1 ≤ f u`. -/
theorem exists_ge_of_sum_gt {V : Finset ℕ} {f : ℕ → ℕ} {m : ℕ} (_ne : V.Nonempty)
    (hsum : V.card * m < ∑ v ∈ V, f v) : ∃ u ∈ V, m + 1 ≤ f u := by
  by_contra h
  push Not at h
  have hle : ∑ v ∈ V, f v ≤ ∑ _v ∈ V, m :=
    Finset.sum_le_sum (fun v hv => Nat.le_of_lt_succ (h v hv))
  simp only [Finset.sum_const, smul_eq_mul] at hle
  omega

/-- Every positive-length walk inside `V` ends at a vertex in `V`. -/
theorem walk_end_mem {D : CH.Digraph} {V : Finset ℕ} {a b m : ℕ} (hm : 1 ≤ m)
    (w : Walk D V a b m) : b ∈ V := by
  induction w with
  | refl _ => omega
  | @step x y z n hy _ rest ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases rest; exact hy
    · exact ih hn

/-- Monotonicity of `Walk` when enlarging both the arc relation and the vertex set. -/
theorem walk_mono {D D' : CH.Digraph} {V V' : Finset ℕ} {a b m : ℕ}
    (hV : V ⊆ V') (hD : ∀ x y, D x y = true → D' x y = true)
    (w : Walk D V a b m) : Walk D' V' a b m := by
  induction w with
  | refl x => exact .refl x
  | step hy arc _ ih => exact .step (hV hy) (hD _ _ arc) ih

/-- Helper: split a walk in the shortcut digraph `D'` inside `V'` at its first non-`D` arc. -/
theorem walk_split_new {D : CH.Digraph} {V' : Finset ℕ} {P : ℕ → Prop} {U : Finset ℕ}
    [DecidablePred P]
    {a b m : ℕ} (ha : a ∈ V')
    (w : Walk (fun x y => decide (D x y = true ∨ (P x ∧ y ∈ U))) V' a b m) :
    Walk D V' a b m ∨
      ∃ (p s x y : ℕ), p + 1 + s = m ∧ x ∈ V' ∧ y ∈ V' ∧
        Walk D V' a x p ∧ P x ∧ y ∈ U ∧
        Walk (fun x y => decide (D x y = true ∨ (P x ∧ y ∈ U))) V' y b s := by
  induction w with
  | refl x => exact Or.inl (.refl x)
  | @step x y z n hy arc rest ih =>
    have hdisj : D x y = true ∨ (P x ∧ y ∈ U) := by simpa [decide_eq_true_eq] using arc
    by_cases hold : D x y = true
    · rcases ih hy with hrest | ⟨p, s, x', y', hlen, hx', hy', w1, hPx', hy'U, w2⟩
      · exact Or.inl (.step hy hold hrest)
      · exact Or.inr ⟨p + 1, s, x', y', by omega, hx', hy', .step hy hold w1, hPx', hy'U, w2⟩
    · rcases hdisj with h1 | ⟨hPx, hyU⟩
      · exact (hold h1).elim
      · exact Or.inr ⟨0, n, x, y, by omega, ha, hy, .refl x, hPx, hyU, rest⟩

/-- **Chvátal–Szemerédi one-step reduction:** Given a `q`-free digraph (`3 ≤ q`) on `V` with
minimum out-degree `≥ d` (`1 ≤ d`) and a vertex `u ∈ V` of in-degree `≥ d_in`, deleting
`W = {u} ∪ inN D V u` (`|W| ≥ d_in + 1`) and shortcutting arcs entering `inN D V u` to `outN D V u`
yields a nonempty `(q - 2)`-free digraph `D'` on `V' = V \ W` with minimum out-degree `≥ d` and
`|V'| + d_in + 1 ≤ |V|`. -/
theorem cs_reduction_step {D : CH.Digraph} {V : Finset ℕ} {q d d_in u : ℕ}
    (q3 : 3 ≤ q) (d1 : 1 ≤ d) (free : QFree D V q)
    (deg : ∀ v ∈ V, d ≤ (outN D V v).card)
    (uV : u ∈ V) (hu_in : d_in ≤ (inN D V u).card) :
    ∃ (D' : CH.Digraph) (V' : Finset ℕ),
      V'.Nonempty ∧ V'.card + d_in + 1 ≤ V.card ∧
      (∀ x ∈ V', d ≤ (outN D' V' x).card) ∧ QFree D' V' (q - 2) := by
  classical
  set W := insert u (inN D V u) with hWdef
  set V' := V \ W with hV'def
  have hWV : W ⊆ V := insert_subset uV (filter_subset _ _)
  have hu_not_in : u ∉ inN D V u := by
    intro hm
    exact free u 1 le_rfl (by omega) (.step uV (mem_inN.mp hm).2 (.refl u))
  have hWcard : d_in + 1 ≤ W.card := by
    rw [hWdef, card_insert_of_notMem hu_not_in]; omega
  have hV'card : V'.card + d_in + 1 ≤ V.card := by
    have := card_sdiff_add_card_eq_card hWV
    rw [← hV'def] at this
    omega
  have hout_sub : outN D V u ⊆ V' := by
    intro y yo
    obtain ⟨yV, uy⟩ := mem_outN.mp yo
    refine mem_sdiff.mpr ⟨yV, ?_⟩
    rw [hWdef, mem_insert]
    rintro (rfl | yin)
    · exact free y 1 le_rfl (by omega) (.step yV uy (.refl y))
    · exact free u 2 (by omega) (by omega) (.step yV uy (.step uV (mem_inN.mp yin).2 (.refl u)))
  have hV'ne : V'.Nonempty := by
    have : d ≤ V'.card := (deg u uV).trans (card_le_card hout_sub)
    exact card_pos.mp (by omega)
  let hitW : ℕ → Prop := fun x => ∃ w ∈ inN D V u, D x w = true
  let D' : CH.Digraph := fun x y => decide (D x y = true ∨ (hitW x ∧ y ∈ outN D V u))
  refine ⟨D', V', hV'ne, hV'card, ?_, ?_⟩
  · -- Minimum out-degree `≥ d` on `V'`
    intro x xV'
    have xV : x ∈ V := (mem_sdiff.mp xV').1
    have xW : x ∉ W := (mem_sdiff.mp xV').2
    by_cases hx : hitW x
    · refine (deg u uV).trans (card_le_card ?_)
      intro y yo
      exact mem_outN.mpr ⟨hout_sub yo, by simp [D', hx, yo]⟩
    · refine (deg x xV).trans (card_le_card ?_)
      intro y yo
      obtain ⟨yV, xy⟩ := mem_outN.mp yo
      have yW : y ∉ W := by
        rw [hWdef, mem_insert]
        rintro (rfl | yin)
        · exact xW (by rw [hWdef]; exact mem_insert_of_mem (mem_inN.mpr ⟨xV, xy⟩))
        · exact hx ⟨y, yin, xy⟩
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨yV, yW⟩, by simp [D', xy]⟩
  · -- `QFree D' V' (q - 2)`
    by_contra hnot
    unfold QFree at hnot
    push Not at hnot
    obtain ⟨c0, ℓ0, hℓ0_1, hℓ0_q, wk0⟩ := hnot
    have hex : ∃ ℓ, 1 ≤ ℓ ∧ ∃ c, Walk D' V' c c ℓ := ⟨ℓ0, hℓ0_1, c0, wk0⟩
    let ℓ := Nat.find hex
    have hℓ_spec : 1 ≤ ℓ ∧ ∃ c, Walk D' V' c c ℓ := Nat.find_spec hex
    have hℓ_le : ℓ ≤ q - 2 := (Nat.find_min' hex ⟨hℓ0_1, c0, wk0⟩).trans hℓ0_q
    obtain ⟨c, wk⟩ := hℓ_spec.2
    have hcV' : c ∈ V' := walk_end_mem hℓ_spec.1 wk
    have hV'sub : V' ⊆ V := sdiff_subset
    rcases walk_split_new (D := D) (V' := V') (P := hitW) (U := outN D V u) hcV' wk with
      hold | ⟨p, s, x, y, hlen, hxV', hyV', w1, hx_hit, hy_out, w2⟩
    · -- 0 new arcs -> closed walk in `D` of length `ℓ ≤ q - 2`
      exact free c ℓ hℓ_spec.1 (by omega) (walk_mono hV'sub (fun _ _ h => h) hold)
    · -- At least 1 new arc `x → y`; split the tail `w2 : y ⇝ c`
      rcases walk_split_new (D := D) (V' := V') (P := hitW) (U := outN D V u) hyV' w2 with
        hrest | ⟨p', s', x', y', hlen', _hx'V', hy'V', _w2a, _hx'_hit, hy'_out, w2b⟩
      · -- Exactly 1 new arc `x → y`: lift to `u → y ⇝ c ⇝ x → w → u` of length `ℓ + 2 ≤ q`
        obtain ⟨w, hw_in, hxw⟩ := hx_hit
        have wV : w ∈ V := (mem_inN.mp hw_in).1
        have wu : D w u = true := (mem_inN.mp hw_in).2
        have yV : y ∈ V := (mem_outN.mp hy_out).1
        have uy : D u y = true := (mem_outN.mp hy_out).2
        have wyx : Walk D V y x (s + p) :=
          (walk_mono hV'sub (fun _ _ h => h) hrest).append
            (walk_mono hV'sub (fun _ _ h => h) w1)
        have wloop : Walk D V u u (s + p + 3) :=
          .step yV uy (wyx.append (.step wV hxw (.step uV wu (.refl u))))
        exact free u (s + p + 3) (by omega) (by omega) wloop
      · -- At least 2 new arcs (`x → y` and `x' → y'`): shortcut `x → y'` gives length `< ℓ`!
        have hxy' : D' x y' = true := by simp [D', hx_hit, hy'_out]
        have w1' : Walk D' V' c x p := walk_mono subset_rfl (fun _ _ h => by simp [D', h]) w1
        have wshort : Walk D' V' y' y' (s' + p + 1) :=
          (w2b.append w1').append (.step hy'V' hxy' (.refl y'))
        have hlt : s' + p + 1 < ℓ := by omega
        exact Nat.find_min hex hlt ⟨by omega, y', wshort⟩

/-- **Exact Chvátal–Szemerédi (1983) Theorem (Deliverable A.1):**
Every nonempty `q`-free digraph on `V` with minimum out-degree `≥ d` (`1 ≤ d`) satisfies
**`(q + 1) * (d + 1) ≤ 2 * V.card`**. -/
theorem chvatal_szemeredi :
    ∀ q (D : CH.Digraph) (V : Finset ℕ) (d : ℕ),
      V.Nonempty → 1 ≤ d → (∀ v ∈ V, d ≤ (outN D V v).card) → QFree D V q →
      (q + 1) * (d + 1) ≤ 2 * V.card := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro D V d ne d1 deg free
    rcases q with _ | _ | _ | q'
    · -- `q = 0`
      obtain ⟨v, hv⟩ := ne
      have h1 : d ≤ V.card := (deg v hv).trans (card_le_card (fun _ hy => (mem_outN.mp hy).1))
      have h2 : 1 ≤ V.card := card_pos.mpr ⟨v, hv⟩
      omega
    · -- `q = 1` (loopless: `d + 1 ≤ |V|`)
      obtain ⟨v, hv⟩ := ne
      have hsub : outN D V v ⊆ V.erase v := by
        intro y yo
        obtain ⟨yV, vy⟩ := mem_outN.mp yo
        refine mem_erase.mpr ⟨?_, yV⟩
        rintro rfl
        exact free y 1 le_rfl le_rfl (.step yV vy (.refl y))
      have h1 : d ≤ V.card - 1 := (deg v hv).trans ((card_le_card hsub).trans (by rw [card_erase_of_mem hv]))
      have h2 : 1 ≤ V.card := card_pos.mpr ⟨v, hv⟩
      omega
    · -- `q = 2` (oriented: `2 * d + 1 ≤ |V|`, so `3 * (d + 1) ≤ 4 * d + 2 ≤ 2 * |V|`)
      have hsum_out : V.card * d ≤ ∑ v ∈ V, (outN D V v).card := by
        have := Finset.sum_le_sum (fun v hv => deg v hv)
        simpa [Finset.sum_const, smul_eq_mul] using this
      have hsum_in : V.card * d ≤ ∑ v ∈ V, (inN D V v).card := by
        rwa [sum_inN_eq_sum_outN]
      have hpair : ∀ v ∈ V, (outN D V v).card + (inN D V v).card ≤ V.card - 1 := by
        intro v hv
        have hdj : Disjoint (outN D V v) (inN D V v) := by
          rw [disjoint_left]
          intro y yo yi
          exact free v 2 (by omega) le_rfl
            (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.step hv (mem_inN.mp yi).2 (.refl v)))
        have hsub : outN D V v ∪ inN D V v ⊆ V.erase v := by
          intro y hy
          rcases mem_union.mp hy with yo | yi
          · refine mem_erase.mpr ⟨?_, (mem_outN.mp yo).1⟩
            rintro rfl
            exact free y 1 le_rfl (by omega) (.step hv (mem_outN.mp yo).2 (.refl y))
          · refine mem_erase.mpr ⟨?_, (mem_inN.mp yi).1⟩
            rintro rfl
            exact free y 1 le_rfl (by omega) (.step hv (mem_inN.mp yi).2 (.refl y))
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hdj, card_erase_of_mem hv] at hc
        exact hc
      have htot : 2 * (V.card * d) ≤ V.card * (V.card - 1) := by
        have h1 : ∑ v ∈ V, ((outN D V v).card + (inN D V v).card) ≤ ∑ _v ∈ V, (V.card - 1) :=
          Finset.sum_le_sum hpair
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
        omega
      have hVpos : 1 ≤ V.card := card_pos.mpr ne
      have h2d : 2 * d ≤ V.card - 1 := by
        by_contra hc
        have hlt : V.card * (V.card - 1) < V.card * (2 * d) := Nat.mul_lt_mul_of_pos_left (by omega) hVpos
        have hcomm : V.card * (2 * d) = 2 * (V.card * d) := by ring
        omega
      have : 2 * d + 1 ≤ V.card := by omega
      omega
    · -- `q = q' + 3 ≥ 3`: pick `u ∈ V` with `d ≤ |inN D V u|` and apply `cs_reduction_step`
      have hsum_in : V.card * (d - 1) < ∑ u ∈ V, (inN D V u).card := by
        rw [sum_inN_eq_sum_outN]
        have h1 : V.card * d ≤ ∑ v ∈ V, (outN D V v).card := by
          have := Finset.sum_le_sum (fun v hv => deg v hv)
          simpa [Finset.sum_const, smul_eq_mul] using this
        have hVpos : 1 ≤ V.card := card_pos.mpr ne
        have hlt : V.card * (d - 1) < V.card * d := Nat.mul_lt_mul_of_pos_left (by omega) hVpos
        omega
      obtain ⟨u, uV, hu_in⟩ := exists_ge_of_sum_gt ne hsum_in
      have hu_in' : d ≤ (inN D V u).card := by omega
      obtain ⟨D', V', hV'ne, hV'card, hdeg', hfree'⟩ :=
        cs_reduction_step (by omega) d1 free deg uV hu_in'
      have hih := ih (q' + 1) (by omega) D' V' d hV'ne d1 hdeg' (by simpa using hfree')
      have hmul : (q' + 1 + 1 + 1 + 1) * (d + 1) = (q' + 1 + 1) * (d + 1) + 2 * (d + 1) := by ring
      omega



/-! ## Multi-Step Weighted Chvátal–Szemerédi (`chvatal_szemeredi_weighted`) -/

/-- **Degree-preserving two-set reduction step (`cs_reduction_step_two_deg`):**
Running the Chvátal–Szemerédi deletion + shortcut at a high-degree vertex `u ∈ A` preserves
out-degree `≥ r` on `A' = A \ W_u`, preserves out-degree `≥ d` on `B' = B \ W_u`, keeps `B' ⊆ B`,
and satisfies `|W'| + s = |W|`, `|A| ≤ |A'| + s`, `M + 1 ≤ s`, and `QFree D' (A' ∪ B') (q - 2)`. -/
theorem cs_reduction_step_two_deg {D : CH.Digraph} {A B : Finset ℕ} {q r d M u : ℕ}
    (disj : Disjoint A B) (q3 : 3 ≤ q) (d1 : 1 ≤ d) (dr : d ≤ r)
    (free : QFree D (A ∪ B) q)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, d ≤ (outN D (A ∪ B) b).card)
    (uA : u ∈ A) (hu_in : M ≤ (inN D (A ∪ B) u).card) :
    ∃ (D' : CH.Digraph) (A' B' : Finset ℕ) (s : ℕ),
      Disjoint A' B' ∧ (A' ∪ B').Nonempty ∧ B' ⊆ B ∧
      M + 1 ≤ s ∧ (A' ∪ B').card + s = (A ∪ B).card ∧ A.card ≤ A'.card + s ∧
      (∀ a ∈ A', r ≤ (outN D' (A' ∪ B') a).card) ∧
      (∀ b ∈ B', d ≤ (outN D' (A' ∪ B') b).card) ∧
      QFree D' (A' ∪ B') (q - 2) := by
  classical
  set V := A ∪ B with hVdef
  have uV : u ∈ V := mem_union_left _ uA
  set W := insert u (inN D V u) with hWdef
  set V' := V \ W with hV'def
  set A' := A \ W with hA'def
  set B' := B \ W with hB'def
  have hAB' : A' ∪ B' = V' := by
    ext x; simp [hA'def, hB'def, hV'def, hVdef]; tauto
  have hdisj' : Disjoint A' B' := disj.mono sdiff_subset sdiff_subset
  have hWV : W ⊆ V := insert_subset uV (filter_subset _ _)
  have hu_not_in : u ∉ inN D V u := by
    intro hm
    exact free u 1 le_rfl (by omega) (.step uV (mem_inN.mp hm).2 (.refl u))
  have hWcard : M + 1 ≤ W.card := by
    rw [hWdef, card_insert_of_notMem hu_not_in]; omega
  have hV'card : V'.card + W.card = V.card := card_sdiff_add_card_eq_card hWV
  have hAcard : A.card ≤ A'.card + W.card := by
    have hsub : A ⊆ A' ∪ W := fun x hx => by
      by_cases hW : x ∈ W
      · exact mem_union_right _ hW
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hW⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hout_sub : outN D V u ⊆ V' := by
    intro y yo
    obtain ⟨yV, uy⟩ := mem_outN.mp yo
    refine mem_sdiff.mpr ⟨yV, ?_⟩
    rw [hWdef, mem_insert]
    rintro (rfl | yin)
    · exact free y 1 le_rfl (by omega) (.step yV uy (.refl y))
    · exact free u 2 (by omega) (by omega) (.step yV uy (.step uV (mem_inN.mp yin).2 (.refl u)))
  have hV'ne : V'.Nonempty := by
    have : r ≤ V'.card := (degA u uA).trans (card_le_card hout_sub)
    exact card_pos.mp (by omega)
  let hitW : ℕ → Prop := fun x => ∃ w ∈ inN D V u, D x w = true
  let D' : CH.Digraph := fun x y => decide (D x y = true ∨ (hitW x ∧ y ∈ outN D V u))
  have hdeg_step : ∀ x ∈ V', ∀ k, k ≤ (outN D V x).card → k ≤ r → k ≤ (outN D' V' x).card := by
    intro x xV' k hkx hkr
    have xV : x ∈ V := (mem_sdiff.mp xV').1
    have xW : x ∉ W := (mem_sdiff.mp xV').2
    by_cases hx : hitW x
    · refine hkr.trans ((degA u uA).trans (card_le_card ?_))
      intro y yo
      exact mem_outN.mpr ⟨hout_sub yo, by simp [D', hx, yo]⟩
    · refine hkx.trans (card_le_card ?_)
      intro y yo
      obtain ⟨yV, xy⟩ := mem_outN.mp yo
      have yW : y ∉ W := by
        rw [hWdef, mem_insert]
        rintro (rfl | yin)
        · exact xW (by rw [hWdef]; exact mem_insert_of_mem (mem_inN.mpr ⟨xV, xy⟩))
        · exact hx ⟨y, yin, xy⟩
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨yV, yW⟩, by simp [D', xy]⟩
  have hfree' : QFree D' V' (q - 2) := by
    by_contra hnot
    unfold QFree at hnot
    push Not at hnot
    obtain ⟨c0, ℓ0, hℓ0_1, hℓ0_q, wk0⟩ := hnot
    have hex : ∃ ℓ, 1 ≤ ℓ ∧ ∃ c, Walk D' V' c c ℓ := ⟨ℓ0, hℓ0_1, c0, wk0⟩
    let ℓ := Nat.find hex
    have hℓ_spec : 1 ≤ ℓ ∧ ∃ c, Walk D' V' c c ℓ := Nat.find_spec hex
    have hℓ_le : ℓ ≤ q - 2 := (Nat.find_min' hex ⟨hℓ0_1, c0, wk0⟩).trans hℓ0_q
    obtain ⟨c, wk⟩ := hℓ_spec.2
    have hcV' : c ∈ V' := walk_end_mem hℓ_spec.1 wk
    have hV'sub : V' ⊆ V := sdiff_subset
    rcases walk_split_new (D := D) (V' := V') (P := hitW) (U := outN D V u) hcV' wk with
      hold | ⟨p, s, x, y, hlen, hxV', hyV', w1, hx_hit, hy_out, w2⟩
    · exact free c ℓ hℓ_spec.1 (by omega) (walk_mono hV'sub (fun _ _ h => h) hold)
    · rcases walk_split_new (D := D) (V' := V') (P := hitW) (U := outN D V u) hyV' w2 with
        hrest | ⟨p', s', x', y', hlen', _hx'V', hy'V', _w2a, _hx'_hit, hy'_out, w2b⟩
      · obtain ⟨w, hw_in, hxw⟩ := hx_hit
        have wV : w ∈ V := (mem_inN.mp hw_in).1
        have wu : D w u = true := (mem_inN.mp hw_in).2
        have yV : y ∈ V := (mem_outN.mp hy_out).1
        have uy : D u y = true := (mem_outN.mp hy_out).2
        have wyx : Walk D V y x (s + p) :=
          (walk_mono hV'sub (fun _ _ h => h) hrest).append
            (walk_mono hV'sub (fun _ _ h => h) w1)
        have wloop : Walk D V u u (s + p + 3) :=
          .step yV uy (wyx.append (.step wV hxw (.step uV wu (.refl u))))
        exact free u (s + p + 3) (by omega) (by omega) wloop
      · have hxy' : D' x y' = true := by simp [D', hx_hit, hy'_out]
        have w1' : Walk D' V' c x p := walk_mono subset_rfl (fun _ _ h => by simp [D', h]) w1
        have wshort : Walk D' V' y' y' (s' + p + 1) :=
          (w2b.append w1').append (.step hy'V' hxy' (.refl y'))
        exact Nat.find_min hex (by omega) ⟨by omega, y', wshort⟩
  refine ⟨D', A', B', W.card, hdisj', hAB' ▸ hV'ne, sdiff_subset, hWcard, hAB' ▸ hV'card, hAcard,
    ?_, ?_, hAB' ▸ hfree'⟩
  · intro a ha
    rw [hAB']
    exact hdeg_step a (hAB' ▸ mem_union_left _ ha) r (degA a (mem_sdiff.mp ha).1) le_rfl
  · intro b hb
    rw [hAB']
    exact hdeg_step b (hAB' ▸ mem_union_right _ hb) d (degB b (mem_sdiff.mp hb).1) dr

/-! ## Exact-Base Weighted Chvátal–Szemerédi (`chvatal_szemeredi_weighted_exact`) -/

/-- **Exact-Base Multi-Step Weighted Chvátal–Szemerédi:**
Upgrades the `q` factor to `(q + 1)` via the oriented-graph (`QFree 2`) base case. -/
theorem chvatal_szemeredi_weighted_exact :
    ∀ (q : ℕ) (D : CH.Digraph) (A B : Finset ℕ) (r d M p m : ℕ),
      Disjoint A B → (A ∪ B).Nonempty → 1 ≤ q → 1 ≤ d → d ≤ r → 1 ≤ M → M ≤ r →
      1 ≤ m → p ≤ 2 * m →
      2 * m * (d + 1) ≤ (2 * m - p) * (M + 1) →
      p * B.card ≤ 2 * m * (r - M + 1) →
      (∀ v ∈ A, r ≤ (outN D (A ∪ B) v).card) →
      (∀ v ∈ B, d ≤ (outN D (A ∪ B) v).card) →
      QFree D (A ∪ B) q →
      m * (q + 1) * (d + 1) + p * A.card ≤ 2 * m * (A ∪ B).card := by
  classical
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro D A B r d M p m disj ne q1 d1 dr M1 Mr m1 pm hB1 hB2 degA degB free
    set W := A ∪ B with hWdef
    have degW : ∀ v ∈ W, d ≤ (outN D W v).card := by
      intro v hv
      rcases mem_union.mp hv with hA | hB
      · exact dr.trans (degA v hA)
      · exact degB v hB
    -- Case 0: `A = ∅` -> exact `chvatal_szemeredi` gives `(q + 1) * (d + 1) ≤ 2 * |W|` directly!
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · have hcs := chvatal_szemeredi q D W d ne d1 degW free
      have h1 : m * ((q + 1) * (d + 1)) ≤ m * (2 * W.card) :=
        Nat.mul_le_mul_left m hcs
      have h2 : m * (q + 1) * (d + 1) = m * ((q + 1) * (d + 1)) := by ring
      have h3 : 2 * m * W.card = m * (2 * W.card) := by ring
      simp only [card_empty, mul_zero, add_zero]
      omega
    -- Base case `q = 1`: `2 * m * (d + 1) + p * |A| ≤ 2 * m * |W|`
    by_cases hq1 : q = 1
    · subst hq1
      obtain ⟨a, ha⟩ := hAne
      have haW : a ∈ W := mem_union_left _ ha
      have hsub : outN D W a ⊆ W.erase a := by
        intro y yo
        obtain ⟨yW, ay⟩ := mem_outN.mp yo
        refine mem_erase.mpr ⟨?_, yW⟩
        rintro rfl
        exact free y 1 le_rfl le_rfl (.step yW ay (.refl y))
      have hrW : r + 1 ≤ W.card := by
        have c1 := (degA a ha).trans (card_le_card hsub)
        rw [card_erase_of_mem haW] at c1
        have c2 := card_pos.mpr ⟨a, haW⟩
        omega
      have hMW : M + 1 ≤ W.card := by omega
      have h2 : (2 * m - p) * (M + 1) ≤ (2 * m - p) * W.card :=
        Nat.mul_le_mul_left (2 * m - p) hMW
      have h3 : p * A.card ≤ p * W.card :=
        Nat.mul_le_mul_left p (card_le_card subset_union_left)
      have h4 : (2 * m - p) * W.card + p * W.card = 2 * m * W.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel pm]
      have h5 : m * (1 + 1) * (d + 1) = 2 * m * (d + 1) := by ring
      omega
    -- Base case `q = 2` (oriented graph: `outN u`, `inN u`, `{u}` are pairwise disjoint!):
    by_cases hq2 : q = 2
    · subst hq2
      have hdisj_io : ∀ u ∈ W, 1 + (outN D W u).card + (inN D W u).card ≤ W.card := by
        intro u hu
        have hdo : Disjoint (outN D W u) (inN D W u) := Finset.disjoint_left.mpr (fun y yo yi => by
          obtain ⟨yW, uy⟩ := mem_outN.mp yo
          obtain ⟨_, yu⟩ := mem_inN.mp yi
          exact free u 2 (by omega) le_rfl (.step yW uy (.step hu yu (.refl u))))
        have hsub : outN D W u ∪ inN D W u ⊆ W.erase u := by
          intro y hy
          rcases mem_union.mp hy with yo | yi
          · obtain ⟨yW, uy⟩ := mem_outN.mp yo
            refine mem_erase.mpr ⟨?_, yW⟩
            rintro rfl; exact free y 1 le_rfl (by omega) (.step yW uy (.refl y))
          · obtain ⟨yW, yu⟩ := mem_inN.mp yi
            refine mem_erase.mpr ⟨?_, yW⟩
            rintro rfl; exact free y 1 le_rfl (by omega) (.step yW yu (.refl y))
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hdo, card_erase_of_mem hu] at hle
        have hpos := card_pos.mpr ⟨u, hu⟩
        omega
      by_cases hbr1 : ∃ u ∈ A, M ≤ (inN D W u).card
      · obtain ⟨u, uA, hu_in⟩ := hbr1
        have hWlo : 2 * M + 1 ≤ W.card := by
          have := hdisj_io u (mem_union_left _ uA)
          have := degA u uA
          omega
        -- `3 * (M + 1) ≤ 2 * (2 * M + 1)` since `1 ≤ M`
        have h32 : 3 * (M + 1) ≤ 2 * (2 * M + 1) := by omega
        have hstep1 : 3 * (2 * m * (d + 1)) ≤ 3 * ((2 * m - p) * (M + 1)) :=
          Nat.mul_le_mul_left 3 hB1
        have hstep2 : (2 * m - p) * (3 * (M + 1)) ≤ (2 * m - p) * (2 * W.card) :=
          Nat.mul_le_mul_left (2 * m - p) (h32.trans (by omega))
        have h3 : p * A.card ≤ p * W.card :=
          Nat.mul_le_mul_left p (card_le_card subset_union_left)
        have h4 : (2 * m - p) * W.card + p * W.card = 2 * m * W.card := by
          rw [← Nat.add_mul, Nat.sub_add_cancel pm]
        have h5 : 3 * (2 * m * (d + 1)) = 2 * (m * (2 + 1) * (d + 1)) := by ring
        have h6 : 3 * ((2 * m - p) * (M + 1)) = (2 * m - p) * (3 * (M + 1)) := by ring
        have h7 : (2 * m - p) * (2 * W.card) = 2 * ((2 * m - p) * W.card) := by ring
        omega
      · push Not at hbr1
        have hsumA_in : ∑ u ∈ A, (inN D W u).card ≤ A.card * (M - 1) := by
          have := Finset.sum_le_sum (fun u hu => show (inN D W u).card ≤ M - 1 by
            have := hbr1 u hu; omega)
          simpa [Finset.sum_const, smul_eq_mul] using this
        have hsum_out : A.card * r + B.card * d ≤ ∑ v ∈ W, (outN D W v).card := by
          rw [hWdef, Finset.sum_union disj]
          have hA : A.card * r ≤ ∑ v ∈ A, (outN D (A ∪ B) v).card := by
            have := Finset.sum_le_sum (fun v hv => degA v hv)
            simpa [Finset.sum_const, smul_eq_mul] using this
          have hB : B.card * d ≤ ∑ v ∈ B, (outN D (A ∪ B) v).card := by
            have := Finset.sum_le_sum (fun v hv => degB v hv)
            simpa [Finset.sum_const, smul_eq_mul] using this
          omega
        have hsum_split : ∑ u ∈ A, (inN D W u).card + ∑ u ∈ B, (inN D W u).card =
            ∑ v ∈ W, (outN D W v).card := by
          rw [← Finset.sum_union disj, ← hWdef, sum_inN_eq_sum_outN]
        have hsumB_in : A.card * (r - M + 1) + B.card * d ≤ ∑ u ∈ B, (inN D W u).card := by
          have h1 : A.card * r = A.card * (r - M + 1) + A.card * (M - 1) := by
            rw [← Nat.mul_add]; congr 1; omega
          omega
        have hBne : B.Nonempty := by
          by_contra hBe
          rw [not_nonempty_iff_eq_empty] at hBe
          subst hBe
          simp only [card_empty, zero_mul, add_zero, sum_empty] at hsumB_in
          have : 1 ≤ A.card * (r - M + 1) := Nat.mul_pos (card_pos.mpr hAne) (by omega)
          omega
        obtain ⟨u, uB, humax⟩ := exists_max_image B (fun x => (inN D W x).card) hBne
        set d_in := (inN D W u).card
        have hB_din : A.card * (r - M + 1) + B.card * d ≤ B.card * d_in := by
          have h1 : ∑ x ∈ B, (inN D W x).card ≤ ∑ _x ∈ B, d_in := Finset.sum_le_sum humax
          simp only [Finset.sum_const, smul_eq_mul] at h1
          omega
        have hW_u : 1 + d + d_in ≤ W.card := by
          have := hdisj_io u (mem_union_right _ uB)
          have := degB u uB
          omega
        have hBpos : 0 < B.card := card_pos.mpr hBne
        have hmul1 : 2 * m * B.card * (1 + d + d_in) ≤ 2 * m * B.card * W.card :=
          Nat.mul_le_mul_left (2 * m * B.card) hW_u
        have hmul2 : 2 * m * (A.card * (r - M + 1) + B.card * d) ≤ 2 * m * (B.card * d_in) :=
          Nat.mul_le_mul_left (2 * m) hB_din
        have hmul3 : A.card * (p * B.card) ≤ A.card * (2 * m * (r - M + 1)) :=
          Nat.mul_le_mul_left A.card hB2
        -- Since `1 ≤ d`, `3 * (d + 1) ≤ 2 * (2 * d + 1)`
        have hd32 : 3 * (d + 1) ≤ 2 * (2 * d + 1) := by omega
        have hmul4 : B.card * (m * (3 * (d + 1))) ≤ B.card * (m * (2 * (2 * d + 1))) :=
          Nat.mul_le_mul_left B.card (Nat.mul_le_mul_left m hd32)
        have hFinal : B.card * (m * (2 + 1) * (d + 1) + p * A.card) ≤ B.card * (2 * m * W.card) := by
          have h1 : 2 * m * B.card * (1 + d + d_in) =
              2 * m * B.card * (1 + d) + 2 * m * (B.card * d_in) := by ring
          have h2 : 2 * m * B.card * (1 + d) + 2 * m * (A.card * (r - M + 1) + B.card * d) =
              B.card * (m * (2 * (2 * d + 1))) + A.card * (2 * m * (r - M + 1)) := by ring
          have h3 : B.card * (m * (2 + 1) * (d + 1) + p * A.card) =
              B.card * (m * (3 * (d + 1))) + A.card * (p * B.card) := by ring
          have h4 : 2 * m * B.card * W.card = B.card * (2 * m * W.card) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left hFinal hBpos
    -- Inductive step: `3 ≤ q`
    have q3 : 3 ≤ q := by omega
    by_cases hbr1 : ∃ u ∈ A, M ≤ (inN D W u).card
    · obtain ⟨u, uA, hu_in⟩ := hbr1
      obtain ⟨D', A', B', s, hdisj', hne', hB'sub, hsM, hW'card, hA'card, hdegA', hdegB', hfree'⟩ :=
        cs_reduction_step_two_deg disj q3 d1 dr free degA degB uA hu_in
      have hB2' : p * B'.card ≤ 2 * m * (r - M + 1) :=
        (Nat.mul_le_mul_left p (card_le_card hB'sub)).trans hB2
      have hih := ih (q - 2) (by omega) D' A' B' r d M p m hdisj' hne' (by omega) d1 dr M1 Mr m1 pm
        hB1 hB2' hdegA' hdegB' hfree'
      have hstep1 : 2 * m * (d + 1) ≤ (2 * m - p) * s :=
        hB1.trans (Nat.mul_le_mul_left (2 * m - p) hsM)
      have hstep2 : (2 * m - p) * s + p * s = 2 * m * s := by
        rw [← Nat.add_mul, Nat.sub_add_cancel pm]
      have hstep3 : p * A.card ≤ p * A'.card + p * s := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left p hA'card
      have hstep4 : m * (q + 1) * (d + 1) = m * (q - 2 + 1) * (d + 1) + 2 * m * (d + 1) := by
        have hqeq : q + 1 = (q - 2 + 1) + 2 := by omega
        conv_lhs => rw [hqeq]
        ring
      have hstep5 : 2 * m * W.card = 2 * m * (A' ∪ B').card + 2 * m * s := by
        rw [← hW'card]; ring
      omega
    · push Not at hbr1
      have hsumA_in : ∑ u ∈ A, (inN D W u).card ≤ A.card * (M - 1) := by
        have := Finset.sum_le_sum (fun u hu => show (inN D W u).card ≤ M - 1 by
          have := hbr1 u hu; omega)
        simpa [Finset.sum_const, smul_eq_mul] using this
      have hsum_out : A.card * r + B.card * d ≤ ∑ v ∈ W, (outN D W v).card := by
        rw [hWdef, Finset.sum_union disj]
        have hA : A.card * r ≤ ∑ v ∈ A, (outN D (A ∪ B) v).card := by
          have := Finset.sum_le_sum (fun v hv => degA v hv)
          simpa [Finset.sum_const, smul_eq_mul] using this
        have hB : B.card * d ≤ ∑ v ∈ B, (outN D (A ∪ B) v).card := by
          have := Finset.sum_le_sum (fun v hv => degB v hv)
          simpa [Finset.sum_const, smul_eq_mul] using this
        omega
      have hsum_split : ∑ u ∈ A, (inN D W u).card + ∑ u ∈ B, (inN D W u).card =
          ∑ v ∈ W, (outN D W v).card := by
        rw [← Finset.sum_union disj, ← hWdef, sum_inN_eq_sum_outN]
      have hsumB_in : A.card * (r - M + 1) + B.card * d ≤ ∑ u ∈ B, (inN D W u).card := by
        have h1 : A.card * r = A.card * (r - M + 1) + A.card * (M - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      have hBne : B.Nonempty := by
        by_contra hBe
        rw [not_nonempty_iff_eq_empty] at hBe
        subst hBe
        simp only [card_empty, zero_mul, add_zero, sum_empty] at hsumB_in
        have : 1 ≤ A.card * (r - M + 1) := Nat.mul_pos (card_pos.mpr hAne) (by omega)
        omega
      obtain ⟨u, uB, humax⟩ := exists_max_image B (fun x => (inN D W x).card) hBne
      set d_in := (inN D W u).card
      have hB_din : A.card * (r - M + 1) + B.card * d ≤ B.card * d_in := by
        have h1 : ∑ x ∈ B, (inN D W x).card ≤ ∑ _x ∈ B, d_in := Finset.sum_le_sum humax
        simp only [Finset.sum_const, smul_eq_mul] at h1
        omega
      obtain ⟨D', W', hW'ne, hW'card, hdeg', hfree'⟩ :=
        cs_reduction_step q3 d1 free degW (mem_union_right _ uB) le_rfl
      have hcs := chvatal_szemeredi (q - 2) D' W' d hW'ne d1 hdeg' hfree'
      have hcs' : (q - 1) * (d + 1) + 2 * (d_in + 1) ≤ 2 * W.card := by
        have hqeq : q - 2 + 1 = q - 1 := by omega
        rw [hqeq] at hcs
        omega
      have hBpos : 0 < B.card := card_pos.mpr hBne
      have hmul1 : m * B.card * ((q - 1) * (d + 1) + 2 * (d_in + 1)) ≤
          m * B.card * (2 * W.card) := Nat.mul_le_mul_left (m * B.card) hcs'
      have hmul2 : 2 * m * (A.card * (r - M + 1) + B.card * d) ≤ 2 * m * (B.card * d_in) :=
        Nat.mul_le_mul_left (2 * m) hB_din
      have hmul3 : A.card * (p * B.card) ≤ A.card * (2 * m * (r - M + 1)) :=
        Nat.mul_le_mul_left A.card hB2
      have hFinal : B.card * (m * (q + 1) * (d + 1) + p * A.card) ≤ B.card * (2 * m * W.card) := by
        have h1 : m * B.card * ((q - 1) * (d + 1) + 2 * (d_in + 1)) =
            B.card * (m * (q - 1) * (d + 1)) + 2 * m * (B.card * d_in) + 2 * m * B.card := by ring
        have h2 : 2 * m * (A.card * (r - M + 1) + B.card * d) + 2 * m * B.card =
            A.card * (2 * m * (r - M + 1)) + B.card * (2 * m * (d + 1)) := by ring
        have h3 : B.card * (m * (q - 1) * (d + 1)) + B.card * (2 * m * (d + 1)) =
            B.card * (m * (q + 1) * (d + 1)) := by
          have hqeq : q + 1 = (q - 1) + 2 := by omega
          conv_rhs => rw [hqeq]
          ring
        have h4 : A.card * (p * B.card) = B.card * (p * A.card) := by ring
        have h5 : m * B.card * (2 * W.card) = B.card * (2 * m * W.card) := by ring
        have h6 : B.card * (m * (q + 1) * (d + 1) + p * A.card) =
            B.card * (m * (q + 1) * (d + 1)) + B.card * (p * A.card) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hFinal hBpos

/-! ## Layered Exact-Base Weighted High-Excess Law (`hx_weighted_exact_floor` & `_no_dip`) -/

theorem hx_weighted_exact_floor {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k t M p m u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q)
    (tr : t + 1 ≤ r) (M1 : 1 ≤ M) (Mr : M ≤ r) (m1 : 1 ≤ m) (pm : p ≤ 2 * m)
    (hB1 : 2 * m * (t + 2) ≤ (2 * m - p) * (M + 1))
    (hB2 : p * (L k).card ≤ 2 * m * (r - M + 1))
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (ne : (L k).Nonempty)
    (hwin : 2 * m * (∑ i ∈ Icc 1 k, (L i).card) <
      m * (q + 1) * (t + 2) + p * (∑ i ∈ Icc 1 (k - 1), (L i).card)) :
    ∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t ∧ r ≤ (L (k + 1)).card + t := by
  classical
  set A := (Icc 1 (k - 1)).biUnion L with hAdef
  set B := L k with hBdef
  have hdisjAB : Disjoint A B := by
    rw [hAdef, Finset.disjoint_biUnion_left]
    intro i hi; obtain ⟨_, hik⟩ := mem_Icc.mp hi; exact disj i k (by omega)
  have hAcard : A.card = ∑ i ∈ Icc 1 (k - 1), (L i).card :=
    card_biUnion (fun i _ j _ hij => disj i j hij)
  have hWcard : (A ∪ B).card = ∑ i ∈ Icc 1 k, (L i).card := by
    rw [card_union_of_disjoint hdisjAB, hAcard, hBdef]
    have hmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨k1, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have her : (Icc 1 k).erase k = Icc 1 (k - 1) := by
      ext x; simp only [mem_erase, mem_Icc]; omega
    rw [her]; omega
  have hAV : A ⊆ V := fun v hv => by obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv; exact sub i hi
  have hnoRoot : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, x ∉ L 0 := by
    intro i i1 ik v vi x xo x0
    have e := walk_zero (depth 0 (by omega) x x0)
    have wk := depth i ik v vi
    rw [e] at wk
    exact free x (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
  have hdegA : ∀ v ∈ A, r ≤ (outN D (A ∪ B) v).card := by
    intro v hv
    obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
    obtain ⟨i1, ik1⟩ := mem_Icc.mp hi
    refine (quota i i1 (by omega) v vi).trans (card_le_card ?_)
    intro x xo
    obtain ⟨j, jle, xj⟩ := step i i1 (by omega) v vi x xo
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (hnoRoot i i1 (by omega) v vi x xo xj).elim
    · by_cases hjk : j = k
      · subst hjk; exact mem_outN.mpr ⟨mem_union_right _ xj, (mem_outN.mp xo).2⟩
      · exact mem_outN.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨jpos, by omega⟩, xj⟩),
          (mem_outN.mp xo).2⟩
  by_contra hno
  push Not at hno
  have hdegB : ∀ v ∈ B, t + 1 ≤ (outN D (A ∪ B) v).card := by
    intro v hv
    have hgt : t < (outN D V v \ L (k + 1)).card := by
      by_contra hle; push Not at hle
      have h1 := quota k k1 le_rfl v hv
      have h2 : (outN D V v).card ≤ (outN D V v \ L (k + 1)).card + (L (k + 1)).card := by
        have hsub : outN D V v ⊆ (outN D V v \ L (k + 1)) ∪ L (k + 1) := by
          intro x hx; by_cases h : x ∈ L (k + 1)
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hlt := hno v hv hle
      omega
    refine (show t + 1 ≤ (outN D V v \ L (k + 1)).card by omega).trans (card_le_card ?_)
    intro x hx
    obtain ⟨xo, xnot⟩ := mem_sdiff.mp hx
    obtain ⟨j, jle, xj⟩ := step k k1 le_rfl v hv x xo
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (hnoRoot k k1 le_rfl v hv x xo xj).elim
    · by_cases hjk1 : j = k + 1
      · subst hjk1; exact (xnot xj).elim
      · by_cases hjk : j = k
        · subst hjk; exact mem_outN.mpr ⟨mem_union_right _ xj, (mem_outN.mp xo).2⟩
        · exact mem_outN.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨jpos, by omega⟩, xj⟩),
            (mem_outN.mp xo).2⟩
  have hcs := chvatal_szemeredi_weighted_exact q D A B r (t + 1) M p m hdisjAB
    (ne.mono subset_union_right) (by omega) (by omega) tr M1 Mr m1 pm hB1 hB2 hdegA hdegB
    (free.mono_set (union_subset hAV (sub k)))
  have ht2 : t + 1 + 1 = t + 2 := by omega
  rw [hAcard, hWcard, ht2] at hcs
  omega

/-- Climb-ready `hx_weighted_exact_no_dip`: eliminates any `E_{k+1} < 0` when the exact-base
weighted CS inequality holds. -/
theorem hx_weighted_exact_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k M p m u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q)
    (M1 : 1 ≤ M) (Mr : M ≤ r) (m1 : 1 ≤ m) (pm : p ≤ 2 * m)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (ne : (L k).Nonempty)
    (hprev : r * k ≤ ∑ i ∈ Icc 1 k, (L i).card)
    (hB1 : 2 * m * ((∑ i ∈ Icc 1 k, (L i).card) - r * k + 2) ≤ (2 * m - p) * (M + 1))
    (hB2 : p * (L k).card ≤ 2 * m * (r - M + 1))
    (hwin : 2 * m * (∑ i ∈ Icc 1 k, (L i).card) <
      m * (q + 1) * ((∑ i ∈ Icc 1 k, (L i).card) - r * k + 2) +
      p * (∑ i ∈ Icc 1 (k - 1), (L i).card)) :
    r * (k + 1) ≤ ∑ i ∈ Icc 1 (k + 1), (L i).card := by
  have hStepSum : ∑ i ∈ Icc 1 (k + 1), (L i).card =
      (∑ i ∈ Icc 1 k, (L i).card) + (L (k + 1)).card := by
    rw [Finset.sum_Icc_succ_top (by omega)]
  set t := (∑ i ∈ Icc 1 k, (L i).card) - r * k with ht_def
  by_cases htr : t + 1 ≤ r
  · obtain ⟨_, _, _, hpay⟩ := hx_weighted_exact_floor free sub k1 kq htr M1 Mr m1 pm hB1 hB2
      depth disj quota step ne hwin
    have hmul : r * (k + 1) = r * k + r := by ring
    omega
  · have hmul : r * (k + 1) = r * k + r := by ring
    omega

/-- Plain exact CS helper for large `E`: `(q + 1) * (E + 2) > 2 * (r * k + E)` kills `E_{k+1} < 0`. -/
theorem hx_exact_plain_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (ne : (L k).Nonempty)
    (hprev : r * k ≤ ∑ i ∈ Icc 1 k, (L i).card)
    (hwin : 2 * (∑ i ∈ Icc 1 k, (L i).card) <
      (q + 1) * ((∑ i ∈ Icc 1 k, (L i).card) - r * k + 2)) :
    r * (k + 1) ≤ ∑ i ∈ Icc 1 (k + 1), (L i).card := by
  -- Apply `hx_weighted_exact_no_dip` with `p = 0, m = 1, M = r`!
  have hStepSum : ∑ i ∈ Icc 1 (k + 1), (L i).card =
      (∑ i ∈ Icc 1 k, (L i).card) + (L (k + 1)).card := by
    rw [Finset.sum_Icc_succ_top (by omega)]
  set t := (∑ i ∈ Icc 1 k, (L i).card) - r * k with ht_def
  by_cases htr : t + 1 ≤ r
  · exact hx_weighted_exact_no_dip (M := r) (p := 0) (m := 1) free sub k1 kq
      (by omega) le_rfl le_rfl (by omega) depth disj quota step ne hprev
      (by omega) (by simp) (by simpa using hwin)
  · have hmul : r * (k + 1) = r * k + r := by ring
    omega

/-! ## Sharp All-Depth Positive-Excess Theorem: `12 * (k - 1)² ≤ r ≤ q` (Brief 4 §G) -/

/-- **Universal Sharp All-Depth Positive-Excess Floor (`hx_weighted_exact_all_depths`):**
For EVERY depth `k ≥ 2`, EVERY `12 * (k - 1) ^ 2 ≤ r ≤ q` (diagonal `q = r` included, ZERO
additive constant!), EVERY `E_{k-1} ≥ 0` and EVERY positive excess `E_k ≥ 1`, proves
`r * (k + 1) ≤ ∑_{i=1}^{k+1} |L i|` (`E_{k+1} ≥ 0`)! -/
theorem hx_weighted_exact_all_depths {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (k2 : 2 ≤ k) (rk2 : 12 * (k - 1) ^ 2 ≤ r) (rq : r ≤ q) (kq : k + 1 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (ne : (L k).Nonempty)
    (hprev1 : r * (k - 1) ≤ ∑ i ∈ Icc 1 (k - 1), (L i).card)
    (hpos : r * k + 1 ≤ ∑ i ∈ Icc 1 k, (L i).card) :
    r * (k + 1) ≤ ∑ i ∈ Icc 1 (k + 1), (L i).card := by
  have hStepSum : ∑ i ∈ Icc 1 (k + 1), (L i).card =
      (∑ i ∈ Icc 1 k, (L i).card) + (L (k + 1)).card := by
    rw [Finset.sum_Icc_succ_top (by omega)]
  set S := ∑ i ∈ Icc 1 k, (L i).card with hSdef
  set A := ∑ i ∈ Icc 1 (k - 1), (L i).card with hAdef
  set E := S - r * k with hEdef
  have hE1 : 1 ≤ E := by omega
  have hSeq : S = r * k + E := by omega
  have hSk : S = A + (L k).card := by
    have hmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have h1 := Finset.add_sum_erase (Icc 1 k) (fun i => (L i).card) hmem
    have her : (Icc 1 k).erase k = Icc 1 (k - 1) := by
      ext x; simp only [mem_erase, mem_Icc]; omega
    rw [her] at h1; omega
  have hLk_le : (L k).card ≤ r + E := by
    have hrk : r * k = r * (k - 1) + r := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  -- If `E ≥ r`, done trivially
  by_cases hEr : r ≤ E
  · have : r * (k + 1) = r * k + r := by ring
    omega
  -- If plain exact CS kills `E`, done immediately
  by_cases hcs : 2 * S < (q + 1) * (E + 2)
  · exact hx_exact_plain_no_dip free sub (by omega) kq depth disj quota step ne (by omega) hcs
  -- Key size bounds from `12 * (k - 1)^2 ≤ r`
  have hkm1 : 1 ≤ k - 1 := by omega
  have hkm1_le_sq : k - 1 ≤ (k - 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_right (k - 1) hkm1
  have hr12 : 12 ≤ r := by omega
  -- Otherwise `(q + 1) * (E + 2) ≤ 2 * (r * k + E)`, forcing `E + 2 ≤ 2 * k`
  have hE_ub : E + 2 ≤ 2 * k := by
    rw [hSeq] at hcs
    by_contra hbig
    push Not at hbig
    have h1 : (r + 1) * (E + 2) ≤ (q + 1) * (E + 2) := Nat.mul_le_mul_right (E + 2) (by omega)
    have h2 : (r - 1) * (2 * k + 1) ≤ (r - 1) * (E + 2) := Nat.mul_le_mul_left (r - 1) (by omega)
    have h3 : (r + 1) * (E + 2) = (r - 1) * (E + 2) + 2 * (E + 2) := by
      have : r + 1 = (r - 1) + 2 := by omega
      conv_lhs => rw [this]
      ring
    have h4 : (r - 1) * (2 * k + 1) + 2 * (E + 2) = 2 * (r * k + E) + r - 2 * k + 3 := by
      have hr1 : r = (r - 1) + 1 := by omega
      have h2rk : 2 * (r * k) = (r - 1) * (2 * k) + 2 * k := by
        conv_lhs => rw [hr1]
        ring
      have hexp : (r - 1) * (2 * k + 1) = (r - 1) * (2 * k) + (r - 1) := by ring
      omega
    omega
  have hr_ge_E2 : E + 2 ≤ r := by omega
  -- Constructive `M = Nat.sqrt (r * (E + 2))`, `m = (M + 1) * (r + E)`,
  -- `p = min (2 * (M - (E + 1)) * (r + E)) (2 * (r - M + 1) * (M + 1))`
  set M := Nat.sqrt (r * (E + 2)) with hMdef
  have hM_sq_le : M * M ≤ r * (E + 2) := Nat.sqrt_le (r * (E + 2))
  have hM_sq_gt : r * (E + 2) < (M + 1) * (M + 1) := Nat.lt_succ_sqrt (r * (E + 2))
  have hM_ge : E + 2 ≤ M := by
    rw [hMdef, Nat.le_sqrt]
    exact Nat.mul_le_mul_right (E + 2) hr_ge_E2
  have hM_lt_r : M + 1 ≤ r := by
    have h1 : r * (E + 2) < r * r := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h2 : M * M < r * r := lt_of_le_of_lt hM_sq_le h1
    by_contra hc; push Not at hc
    have h3 : r * r ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    omega
  set m := (M + 1) * (r + E) with hmdef
  set p1 := 2 * (M - (E + 1)) * (r + E) with hp1def
  set p2 := 2 * (r - M + 1) * (M + 1) with hp2def
  set p := min p1 p2 with hpdef
  have hm1 : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
  have hp1_le : p1 ≤ 2 * m := by
    have h1 : M - (E + 1) ≤ M + 1 := by omega
    have h2 : 2 * (M - (E + 1)) * (r + E) ≤ 2 * (M + 1) * (r + E) :=
      Nat.mul_le_mul_right (r + E) (by omega)
    have h3 : 2 * m = 2 * (M + 1) * (r + E) := by rw [hmdef]; ring
    omega
  have hpm : p ≤ 2 * m := (min_le_left p1 p2).trans hp1_le
  -- Check `hB1`: `2 * m * (E + 2) ≤ (2 * m - p) * (M + 1)`
  have hB1 : 2 * m * (E + 2) ≤ (2 * m - p) * (M + 1) := by
    have h1 : p ≤ p1 := min_le_left p1 p2
    have h2 : 2 * (E + 2) * (r + E) ≤ 2 * m - p := by
      have hsub : 2 * m - p1 = 2 * (E + 2) * (r + E) := by
        have hmeq : 2 * m = 2 * (M + 1) * (r + E) := by rw [hmdef]; ring
        have hpeq : p1 = 2 * (M - (E + 1)) * (r + E) := rfl
        have hadd : 2 * (M - (E + 1)) + 2 * (E + 2) = 2 * (M + 1) := by omega
        have hmul : 2 * (M - (E + 1)) * (r + E) + 2 * (E + 2) * (r + E) = 2 * (M + 1) * (r + E) := by
          rw [← Nat.add_mul, hadd]
        omega
      omega
    have h3 : 2 * (E + 2) * (r + E) * (M + 1) = 2 * m * (E + 2) := by rw [hmdef]; ring
    rw [← h3]
    exact Nat.mul_le_mul_right (M + 1) h2
  -- Check `hB2`: `p * (L k).card ≤ 2 * m * (r - M + 1)`
  have hB2 : p * (L k).card ≤ 2 * m * (r - M + 1) := by
    have h1 : p * (L k).card ≤ p2 * (r + E) := Nat.mul_le_mul (min_le_right p1 p2) hLk_le
    have h2 : p2 * (r + E) = 2 * m * (r - M + 1) := by rw [hp2def, hmdef]; ring
    omega
  -- Check `hwin`: `2 * m * S < m * (q + 1) * (E + 2) + p * A`
  -- Stronger with `q ≥ r` and `A ≥ r * (k - 1)`:
  -- `(2 * m - p) * (r * (k - 1)) + 2 * m * (r + E) < m * (r + 1) * (E + 2)`
  have hwin_core : (2 * m - p) * (r * (k - 1)) + 2 * m * (r + E) < m * (r + 1) * (E + 2) := by
    -- Split on which branch achieves `p = min p1 p2`
    rcases le_total p1 p2 with h12 | h21
    · -- Branch A: `p = p1`, `2 * m - p = 2 * (E + 2) * (r + E)`
      have hp_eq : p = p1 := min_eq_left h12
      have h2mp : 2 * m - p = 2 * (E + 2) * (r + E) := by
        rw [hp_eq]
        have hmeq : 2 * m = 2 * (M + 1) * (r + E) := by rw [hmdef]; ring
        have hadd : 2 * (M - (E + 1)) + 2 * (E + 2) = 2 * (M + 1) := by omega
        have hmul : 2 * (M - (E + 1)) * (r + E) + 2 * (E + 2) * (r + E) = 2 * (M + 1) * (r + E) := by
          rw [← Nat.add_mul, hadd]
        omega
      -- Factor `(r + E)` out of the strict inequality!
      -- Want: `2 * (E + 2) * (r * (k - 1)) < (M + 1) * (E * r + 2 - E)`?
      -- Check: `(r + 1)*(E + 2) - 2*(r + E) = E*r + 2 - E`!
      -- Wait: `E ≤ 2*k - 3 < r`, so `E * r + 2 > E`!
      have hkeyA : 2 * (E + 2) * (r * (k - 1)) < (M + 1) * (E * r - E + 2) := by
        -- Square both sides: need `4 * (E + 2)^2 * r^2 * (k - 1)^2 < (M + 1)^2 * (E * r - E + 2)^2`
        -- Since `r * (E + 2) < (M + 1)^2`, enough to show
        -- `4 * (E + 2) * r * (k - 1)^2 ≤ (E * r - E + 2)^2`!
        -- Wait: check `E = 1`: `E * r - E + 2 = r + 1`, LHS = `12 * r * (k - 1)^2 ≤ r^2 < (r + 1)^2`!
        -- Check `E ≥ 2`: `4 * (E + 2) ≤ 4 * E^2`, `E * r - E + 2 ≥ E * (r - 1)`,
        -- `4 * E^2 * r * (k - 1)^2 ≤ (1/3) * E^2 * r^2 ≤ E^2 * (r - 1)^2` since `r ≥ 12`!
        have hsq : (2 * (E + 2) * (r * (k - 1))) ^ 2 < ((M + 1) * (E * r - E + 2)) ^ 2 := by
          have hE2_le : 4 * (E + 2) * r * (k - 1) ^ 2 ≤ (E * r - E + 2) ^ 2 := by
            by_cases hEeq1 : E = 1
            · rw [hEeq1]
              have h1 : 4 * (1 + 2) * r * (k - 1) ^ 2 = r * (12 * (k - 1) ^ 2) := by ring
              have h2 : r * (12 * (k - 1) ^ 2) ≤ r * r := Nat.mul_le_mul_left r rk2
              have h3 : 1 * r - 1 + 2 = r + 1 := by omega
              have h4 : r * r ≤ (r + 1) ^ 2 := by
                rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
              rw [h1, h3]; omega
            · have hE2 : 2 ≤ E := by omega
              have h4E : 4 * (E + 2) ≤ 4 * E ^ 2 := by
                have h2E : 2 * E ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right E hE2
                omega
              have h1 : 4 * (E + 2) * r * (k - 1) ^ 2 ≤ 4 * E ^ 2 * r * (k - 1) ^ 2 := by
                have h := Nat.mul_le_mul_right (r * (k - 1) ^ 2) h4E
                have ha : 4 * (E + 2) * (r * (k - 1) ^ 2) = 4 * (E + 2) * r * (k - 1) ^ 2 := by ring
                have hb : 4 * E ^ 2 * (r * (k - 1) ^ 2) = 4 * E ^ 2 * r * (k - 1) ^ 2 := by ring
                omega
              have h2 : 3 * (4 * E ^ 2 * r * (k - 1) ^ 2) = E ^ 2 * r * (12 * (k - 1) ^ 2) := by ring
              have h3 : E ^ 2 * r * (12 * (k - 1) ^ 2) ≤ E ^ 2 * r * r :=
                Nat.mul_le_mul_left (E ^ 2 * r) rk2
              have h4 : E * (r - 1) ≤ E * r - E + 2 := by
                rw [Nat.mul_sub, Nat.mul_one]
                have : E ≤ E * r := Nat.le_mul_of_pos_right E (by omega)
                omega
              have h5 : (E * (r - 1)) ^ 2 ≤ (E * r - E + 2) ^ 2 := Nat.pow_le_pow_left h4 2
              have h6 : r ^ 2 ≤ 3 * (r - 1) ^ 2 := by
                have hr1 : r = (r - 1) + 1 := by omega
                have hr1_ge : 11 ≤ r - 1 := by omega
                have hsq1 : r ^ 2 = (r - 1) ^ 2 + 2 * (r - 1) + 1 := by
                  conv_lhs => rw [hr1]
                  ring
                have hsq2 : 2 * (r - 1) + 1 ≤ 2 * (r - 1) ^ 2 := by
                  have : 2 * (r - 1) ≤ (r - 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right (r - 1) (by omega)
                  omega
                omega
              have h7 : E ^ 2 * r ^ 2 ≤ 3 * (E * (r - 1)) ^ 2 := by
                have heq : (E * (r - 1)) ^ 2 = E ^ 2 * (r - 1) ^ 2 := by ring
                rw [heq]
                have h := Nat.mul_le_mul_left (E ^ 2) h6
                have hc : E ^ 2 * (3 * (r - 1) ^ 2) = 3 * (E ^ 2 * (r - 1) ^ 2) := by ring
                omega
              have hrr : E ^ 2 * r * r = E ^ 2 * r ^ 2 := by ring
              omega
          have hpos_er : 1 ≤ (E * r - E + 2) ^ 2 := by
            have h1 : 1 ≤ E * r - E + 2 := by
              have : E ≤ E * r := Nat.le_mul_of_pos_right E (by omega)
              omega
            rw [sq]; exact Nat.mul_pos h1 h1
          have hmul_lt : (r * (E + 2)) * (E * r - E + 2) ^ 2 <
              ((M + 1) * (M + 1)) * (E * r - E + 2) ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hM_sq_gt hpos_er
          have hmul_le : (r * (E + 2)) * (4 * (E + 2) * r * (k - 1) ^ 2) ≤
              (r * (E + 2)) * (E * r - E + 2) ^ 2 :=
            Nat.mul_le_mul_left (r * (E + 2)) hE2_le
          have hlhs : (2 * (E + 2) * (r * (k - 1))) ^ 2 =
              (r * (E + 2)) * (4 * (E + 2) * r * (k - 1) ^ 2) := by ring
          have hrhs : ((M + 1) * (E * r - E + 2)) ^ 2 =
              ((M + 1) * (M + 1)) * (E * r - E + 2) ^ 2 := by ring
          omega
        by_contra hc; push Not at hc
        have := Nat.pow_le_pow_left hc 2; omega
      have hmulA := Nat.mul_lt_mul_of_pos_right hkeyA (show 0 < r + E by omega)
      have hER : (E * r - E + 2) + 2 * (r + E) = (r + 1) * (E + 2) := by
        have : E ≤ E * r := Nat.le_mul_of_pos_right E (by omega)
        have : (r + 1) * (E + 2) = E * r + 2 * r + E + 2 := by ring
        omega
      have h1 : (2 * m - p) * (r * (k - 1)) = 2 * (E + 2) * (r * (k - 1)) * (r + E) := by
        rw [h2mp]; ring
      have h2 : (M + 1) * (E * r - E + 2) * (r + E) + 2 * m * (r + E) =
          m * (r + 1) * (E + 2) := by
        rw [hmdef]
        have : (M + 1) * (E * r - E + 2) * (r + E) + 2 * ((M + 1) * (r + E)) * (r + E) =
            (M + 1) * (r + E) * ((E * r - E + 2) + 2 * (r + E)) := by ring
        rw [this, hER]; ring
      omega
    · -- Branch B: `p = p2`, `2 * m - p = 2 * (M + 1) * (M + E - 1)`
      have hp_eq : p = p2 := min_eq_right h21
      have h2mp : 2 * m - p = 2 * (M + 1) * (M + E - 1) := by
        rw [hp_eq, hp2def, hmdef]
        have hadd : (r - M + 1) + (M + E - 1) = r + E := by omega
        have hmul : 2 * (r - M + 1) * (M + 1) + 2 * (M + 1) * (M + E - 1) =
            2 * ((M + 1) * (r + E)) := by
          have : 2 * (r - M + 1) * (M + 1) + 2 * (M + 1) * (M + E - 1) =
              2 * (M + 1) * ((r - M + 1) + (M + E - 1)) := by ring
          rw [this, hadd]; ring
        omega
      -- Factor `(M + 1)` out! Want:
      -- `2 * (M + E - 1) * (r * (k - 1)) < (r + E) * (E * r - E + 2)`
      have hkeyB : 2 * (M + E - 1) * (r * (k - 1)) < (r + E) * (E * r - E + 2) := by
        by_cases hEeq1 : E = 1
        · rw [hEeq1]
          have hM_sq_le1 : M * M ≤ r * (1 + 2) := by rwa [← hEeq1]
          have hE1eq : M + 1 - 1 = M := by omega
          rw [hE1eq]
          have h1 : (2 * M * (r * (k - 1))) ^ 2 ≤ (r ^ 2) ^ 2 := by
            have hsq : (2 * M * (r * (k - 1))) ^ 2 = 4 * (M * M) * r ^ 2 * (k - 1) ^ 2 := by ring
            rw [hsq]
            have hle1 : 4 * (M * M) * r ^ 2 * (k - 1) ^ 2 ≤
                4 * (r * (1 + 2)) * r ^ 2 * (k - 1) ^ 2 :=
              Nat.mul_le_mul_right ((k - 1) ^ 2) (Nat.mul_le_mul_right (r ^ 2)
                (Nat.mul_le_mul_left 4 hM_sq_le1))
            have hle2 : 4 * (r * (1 + 2)) * r ^ 2 * (k - 1) ^ 2 =
                r ^ 3 * (12 * (k - 1) ^ 2) := by ring
            have hle3 : r ^ 3 * (12 * (k - 1) ^ 2) ≤ r ^ 3 * r := Nat.mul_le_mul_left (r ^ 3) rk2
            have hle4 : r ^ 3 * r = (r ^ 2) ^ 2 := by ring
            omega
          have h2 : 2 * M * (r * (k - 1)) ≤ r ^ 2 := by
            by_contra hc; push Not at hc
            have hlt : (r ^ 2) * (r ^ 2) < (2 * M * (r * (k - 1))) * (2 * M * (r * (k - 1))) :=
              Nat.mul_lt_mul'' hc hc
            have hs1 : (r ^ 2) ^ 2 = (r ^ 2) * (r ^ 2) := sq (r ^ 2)
            have hs2 : (2 * M * (r * (k - 1))) ^ 2 =
                (2 * M * (r * (k - 1))) * (2 * M * (r * (k - 1))) := sq _
            omega
          have h3 : (r + 1) * (1 * r - 1 + 2) = (r + 1) * (r + 1) := by
            have : 1 * r - 1 + 2 = r + 1 := by omega
            rw [this]
          have h4 : r ^ 2 < (r + 1) * (r + 1) := by
            have : (r + 1) * (r + 1) = r ^ 2 + 2 * r + 1 := by ring
            omega
          rw [h3]; omega
        · have hE2 : 2 ≤ E := by omega
          have hMterm : 3 * (2 * M * (r * (k - 1))) ≤ 2 * (E * r ^ 2) := by
            have h4E : 4 * (E + 2) ≤ 4 * E ^ 2 := by
              have h2E : 2 * E ≤ E ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right E hE2
              omega
            have hsq : (3 * (2 * M * (r * (k - 1)))) ^ 2 ≤ (2 * (E * r ^ 2)) ^ 2 := by
              have h1 : (3 * (2 * M * (r * (k - 1)))) ^ 2 =
                  36 * (M * M) * r ^ 2 * (k - 1) ^ 2 := by ring
              rw [h1]
              have h2 : 36 * (M * M) * r ^ 2 * (k - 1) ^ 2 ≤
                  36 * (r * (E + 2)) * r ^ 2 * (k - 1) ^ 2 :=
                Nat.mul_le_mul_right ((k - 1) ^ 2) (Nat.mul_le_mul_right (r ^ 2)
                  (Nat.mul_le_mul_left 36 hM_sq_le))
              have h3 : 36 * (r * (E + 2)) * r ^ 2 * (k - 1) ^ 2 =
                  9 * (4 * (E + 2)) * r ^ 3 * (k - 1) ^ 2 := by ring
              have h4 : 9 * (4 * (E + 2)) * r ^ 3 * (k - 1) ^ 2 ≤
                  9 * (4 * E ^ 2) * r ^ 3 * (k - 1) ^ 2 :=
                Nat.mul_le_mul_right ((k - 1) ^ 2) (Nat.mul_le_mul_right (r ^ 3)
                  (Nat.mul_le_mul_left 9 h4E))
              have h5 : 9 * (4 * E ^ 2) * r ^ 3 * (k - 1) ^ 2 =
                  3 * E ^ 2 * r ^ 3 * (12 * (k - 1) ^ 2) := by ring
              have h6 : 3 * E ^ 2 * r ^ 3 * (12 * (k - 1) ^ 2) ≤ 3 * E ^ 2 * r ^ 3 * r :=
                Nat.mul_le_mul_left (3 * E ^ 2 * r ^ 3) rk2
              have h67 : 3 * E ^ 2 * r ^ 3 * r ≤ 4 * E ^ 2 * r ^ 3 * r := by
                have : 4 * E ^ 2 * r ^ 3 * r = 3 * E ^ 2 * r ^ 3 * r + E ^ 2 * r ^ 3 * r := by ring
                omega
              have h7 : (2 * (E * r ^ 2)) ^ 2 = 4 * E ^ 2 * r ^ 3 * r := by ring
              omega
            by_contra hc; push Not at hc
            have hlt : (2 * (E * r ^ 2)) * (2 * (E * r ^ 2)) <
                (3 * (2 * M * (r * (k - 1)))) * (3 * (2 * M * (r * (k - 1)))) :=
              Nat.mul_lt_mul'' hc hc
            have hs1 : (2 * (E * r ^ 2)) ^ 2 = (2 * (E * r ^ 2)) * (2 * (E * r ^ 2)) := sq _
            have hs2 : (3 * (2 * M * (r * (k - 1)))) ^ 2 =
                (3 * (2 * M * (r * (k - 1)))) * (3 * (2 * M * (r * (k - 1)))) := sq _
            omega
          have hEterm : 3 * (2 * (E - 1) * (r * (k - 1))) ≤ E * r ^ 2 := by
            have h6k : 6 * (k - 1) ≤ r := by omega
            have h1 : 3 * (2 * (E - 1) * (r * (k - 1))) = (E - 1) * r * (6 * (k - 1)) := by ring
            have h2 : (E - 1) * r * (6 * (k - 1)) ≤ E * r * r :=
              Nat.mul_le_mul (Nat.mul_le_mul_right r (by omega)) h6k
            have h3 : E * r * r = E * r ^ 2 := by ring
            omega
          have hsum_le : 2 * (M + E - 1) * (r * (k - 1)) ≤ E * r ^ 2 := by
            have h1 : 2 * (M + E - 1) * (r * (k - 1)) =
                2 * M * (r * (k - 1)) + 2 * (E - 1) * (r * (k - 1)) := by
              have : M + E - 1 = M + (E - 1) := by omega
              rw [this]; ring
            omega
          have hrhs_gt : E * r ^ 2 < (r + E) * (E * r - E + 2) := by
            have hE_le_r : E ≤ r := by omega
            have hER : E ≤ E * r := Nat.le_mul_of_pos_right E (by omega)
            have h1 : (r + E) * (E * r - E + 2) + (r + E) * E = (r + E) * (E * r + 2) := by
              rw [← Nat.mul_add]; congr 1; omega
            have h2 : (r + E) * (E * r + 2) = E * r ^ 2 + E ^ 2 * r + 2 * r + 2 * E := by ring
            have h3 : (r + E) * E = E * r + E ^ 2 := by ring
            have h4 : E * r + E ^ 2 < E ^ 2 * r + 2 * r + 2 * E := by
              have hEE : E ≤ E ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right E (by omega)
              have hEr1 : E * r ≤ E ^ 2 * r := Nat.mul_le_mul_right r hEE
              have hEsq : E ^ 2 ≤ r := by
                have h1' : E ≤ 2 * (k - 1) := by omega
                have h2' : E ^ 2 ≤ (2 * (k - 1)) ^ 2 := Nat.pow_le_pow_left h1' 2
                have h3' : (2 * (k - 1)) ^ 2 = 4 * (k - 1) ^ 2 := by ring
                omega
              omega
            omega
          omega
      have hmulB := Nat.mul_lt_mul_of_pos_left hkeyB (show 0 < M + 1 by omega)
      have hER : (E * r - E + 2) + 2 * (r + E) = (r + 1) * (E + 2) := by
        have : E ≤ E * r := Nat.le_mul_of_pos_right E (by omega)
        have : (r + 1) * (E + 2) = E * r + 2 * r + E + 2 := by ring
        omega
      have h1 : (2 * m - p) * (r * (k - 1)) = (M + 1) * (2 * (M + E - 1) * (r * (k - 1))) := by
        rw [h2mp]; ring
      have h2 : (M + 1) * ((r + E) * (E * r - E + 2)) + 2 * m * (r + E) =
          m * (r + 1) * (E + 2) := by
        rw [hmdef]
        have : (M + 1) * ((r + E) * (E * r - E + 2)) + 2 * ((M + 1) * (r + E)) * (r + E) =
            (M + 1) * (r + E) * ((E * r - E + 2) + 2 * (r + E)) := by ring
        rw [this, hER]; ring
      omega
  -- Deduce `hwin` from `hwin_core`, `A ≥ r * (k - 1)`, and `q ≥ r`
  have hwin : 2 * m * S < m * (q + 1) * (E + 2) + p * A := by
    have h1 : p * (r * (k - 1)) ≤ p * A := Nat.mul_le_mul_left p hprev1
    have h2 : m * (r + 1) * (E + 2) ≤ m * (q + 1) * (E + 2) :=
      Nat.mul_le_mul_right (E + 2) (Nat.mul_le_mul_left m (by omega))
    have h3 : (2 * m - p) * (r * (k - 1)) + p * (r * (k - 1)) = 2 * m * (r * (k - 1)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpm]
    have h4 : 2 * m * S = 2 * m * (r * (k - 1)) + 2 * m * (r + E) := by
      have hrk : r * k = r * (k - 1) + r := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1]
        rw [Nat.mul_add, Nat.mul_one]
      rw [hSeq, hrk]; ring
    omega
  exact hx_weighted_exact_no_dip free sub (by omega) kq (by omega) (by omega) hm1 hpm
    depth disj quota step ne (by omega) hB1 hB2 hwin

/-! ## Sharp Small-Depth Corollaries (`r ≥ 8` at `k = 2`, ALL `r ≥ 2` at `s ≥ 1`, `r ≥ 42` at `k = 3`) -/

/-- **Radius-3 Positive-Excess Floor for ALL `8 ≤ r ≤ q` (diagonal included!):**
Drops the diagonal threshold from `15` (`ext_weighted_cs_hx.lean`) all the way to **`8`**! -/
theorem radius3_floor_e2_pos_r8 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r8 : 8 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 2 → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (h1 : (L 1).card = r) (ne2 : (L 2).Nonempty)
    (hE2 : r + 1 ≤ (L 2).card) :
    2 * r ≤ (L 2).card + (L 3).card := by
  have hsum1 : ∑ i ∈ Icc 1 1, (L i).card = r := by
    have : Icc 1 1 = {1} := by decide
    rw [this, sum_singleton, h1]
  have hsum2 : ∑ i ∈ Icc 1 2, (L i).card = r + (L 2).card := by
    have : Icc 1 2 = {1, 2} := by decide
    rw [this, sum_pair (by omega : (1 : ℕ) ≠ 2), h1]
  have hsum3 : ∑ i ∈ Icc 1 3, (L i).card = r + (L 2).card + (L 3).card := by
    rw [Finset.sum_Icc_succ_top (by omega), hsum2]
  by_cases h12 : 12 ≤ r
  · have h := hx_weighted_exact_all_depths (k := 2) free sub le_rfl (by omega) rq (by omega)
      depth disj quota step ne2 (by rw [hsum1]; omega) (by rw [hsum2]; omega)
    change r * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
    omega
  · set E := (L 2).card - r
    by_cases hE3 : 3 ≤ E
    · have hcs : 2 * (∑ i ∈ Icc 1 2, (L i).card) <
          (q + 1) * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) := by
        rw [hsum2]
        have h1' : (r + (L 2).card) - r * 2 + 2 = E + 2 := by omega
        rw [h1']
        have h2' : (r + 1) * (E + 2) ≤ (q + 1) * (E + 2) := Nat.mul_le_mul_right (E + 2) (by omega)
        have h3' : 2 * (r + (L 2).card) = 4 * r + 2 * E := by omega
        have hexp : (r + 1) * (E + 2) = r * E + 2 * r + E + 2 := by ring
        have hrm1 : 3 * (r - 1) ≤ (r - 1) * E := by
          rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left (r - 1) hE3
        have hadd : (r - 1) * E + E = r * E := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      have h := hx_exact_plain_no_dip free sub (by omega) (by omega) depth disj quota step ne2
        (by rw [hsum2]; omega) hcs
      change r * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
      omega
    by_cases hE2eq : E = 2
    · have hLk : (L 2).card = r + 2 := by omega
      have hB1 : 2 * 3 * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) ≤ (2 * 3 - 1) * (5 + 1) := by
        rw [hsum2, hLk]; omega
      have hB2 : 1 * (L 2).card ≤ 2 * 3 * (r - 5 + 1) := by rw [hLk]; omega
      have hwin : 2 * 3 * (∑ i ∈ Icc 1 2, (L i).card) <
          3 * (q + 1) * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) +
          1 * (∑ i ∈ Icc 1 (2 - 1), (L i).card) := by
        rw [hsum2, hLk]
        change 2 * 3 * (r + (r + 2)) < 3 * (q + 1) * (r + (r + 2) - r * 2 + 2) + 1 * (∑ i ∈ Icc 1 1, (L i).card)
        rw [hsum1, show r + (r + 2) - r * 2 + 2 = 4 by omega]; omega
      have h := hx_weighted_exact_no_dip (M := 5) (p := 1) (m := 3) free sub (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) depth disj quota step ne2
        (by rw [hsum2]; omega) hB1 hB2 hwin
      change r * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
      omega
    · have hE1 : E = 1 := by omega
      have hLk : (L 2).card = r + 1 := by omega
      by_cases hr8 : r = 8
      · subst hr8
        have hB1 : 2 * 9 * ((∑ i ∈ Icc 1 2, (L i).card) - 8 * 2 + 2) ≤ (2 * 9 - 8) * (5 + 1) := by
          rw [hsum2, hLk]; omega
        have hB2 : 8 * (L 2).card ≤ 2 * 9 * (8 - 5 + 1) := by rw [hLk]
        have hwin : 2 * 9 * (∑ i ∈ Icc 1 2, (L i).card) <
            9 * (q + 1) * ((∑ i ∈ Icc 1 2, (L i).card) - 8 * 2 + 2) +
            8 * (∑ i ∈ Icc 1 (2 - 1), (L i).card) := by
          rw [hsum2, hLk]
          change 2 * 9 * (8 + (8 + 1)) < 9 * (q + 1) * (8 + (8 + 1) - 8 * 2 + 2) + 8 * (∑ i ∈ Icc 1 1, (L i).card)
          rw [hsum1, show 8 + (8 + 1) - 8 * 2 + 2 = 3 by omega]; omega
        have h := hx_weighted_exact_no_dip (M := 5) (p := 8) (m := 9) free sub (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) depth disj quota step ne2
          (by rw [hsum2]; omega) hB1 hB2 hwin
        change 8 * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
        omega
      · have hB1 : 2 * 1 * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) ≤ (2 * 1 - 1) * (5 + 1) := by
          rw [hsum2, hLk]; omega
        have hB2 : 1 * (L 2).card ≤ 2 * 1 * (r - 5 + 1) := by rw [hLk]; omega
        have hwin : 2 * 1 * (∑ i ∈ Icc 1 2, (L i).card) <
            1 * (q + 1) * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) +
            1 * (∑ i ∈ Icc 1 (2 - 1), (L i).card) := by
          rw [hsum2, hLk]
          change 2 * 1 * (r + (r + 1)) < 1 * (q + 1) * (r + (r + 1) - r * 2 + 2) + 1 * (∑ i ∈ Icc 1 1, (L i).card)
          rw [hsum1, show r + (r + 1) - r * 2 + 2 = 3 by omega]; omega
        have h := hx_weighted_exact_no_dip (M := 5) (p := 1) (m := 1) free sub (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) depth disj quota step ne2
          (by rw [hsum2]; omega) hB1 hB2 hwin
        change r * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
        omega

/-- **Radius-3 Positive-Excess Floor for ALL `2 ≤ r` at Slack `≥ 1` (`r + 1 ≤ q`):**
Zero small-`r` exceptions anywhere above the diagonal! -/
theorem radius3_floor_e2_pos_s1_all_r {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r2 : 2 ≤ r) (rq1 : r + 1 ≤ q)
    (depth : ∀ i, i ≤ 2 → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (h1 : (L 1).card = r) (ne2 : (L 2).Nonempty)
    (hE2 : r + 1 ≤ (L 2).card) :
    2 * r ≤ (L 2).card + (L 3).card := by
  have hsum1 : ∑ i ∈ Icc 1 1, (L i).card = r := by
    have : Icc 1 1 = {1} := by decide
    rw [this, sum_singleton, h1]
  have hsum2 : ∑ i ∈ Icc 1 2, (L i).card = r + (L 2).card := by
    have : Icc 1 2 = {1, 2} := by decide
    rw [this, sum_pair (by omega : (1 : ℕ) ≠ 2), h1]
  have hsum3 : ∑ i ∈ Icc 1 3, (L i).card = r + (L 2).card + (L 3).card := by
    rw [Finset.sum_Icc_succ_top (by omega), hsum2]
  by_cases hr8 : 8 ≤ r
  · exact radius3_floor_e2_pos_r8 free sub hr8 (by omega) depth disj quota step h1 ne2 hE2
  · set E := (L 2).card - r
    by_cases hE2_ge : 2 ≤ E
    · have hcs : 2 * (∑ i ∈ Icc 1 2, (L i).card) <
          (q + 1) * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) := by
        rw [hsum2]
        have h1' : (r + (L 2).card) - r * 2 + 2 = E + 2 := by omega
        rw [h1']
        have h2' : (r + 2) * (E + 2) ≤ (q + 1) * (E + 2) := Nat.mul_le_mul_right (E + 2) (by omega)
        have h3' : 2 * (r + (L 2).card) = 4 * r + 2 * E := by omega
        have hexp : (r + 2) * (E + 2) = r * E + 2 * r + 2 * E + 4 := by ring
        have hrE : 2 * r ≤ r * E := by rw [Nat.mul_comm 2 r]; exact Nat.mul_le_mul_left r hE2_ge
        omega
      have h := hx_exact_plain_no_dip free sub (by omega) (by omega) depth disj quota step ne2
        (by rw [hsum2]; omega) hcs
      change r * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
      omega
    · have hE1 : E = 1 := by omega
      have hLk : (L 2).card = r + 1 := by omega
      by_cases hr2 : r = 2
      · subst hr2
        have hcs : 2 * (∑ i ∈ Icc 1 2, (L i).card) <
            (q + 1) * ((∑ i ∈ Icc 1 2, (L i).card) - 2 * 2 + 2) := by
          rw [hsum2, hLk, show 2 + (2 + 1) - 2 * 2 + 2 = 3 by omega]; omega
        have h := hx_exact_plain_no_dip free sub (by omega) (by omega) depth disj quota step ne2
          (by rw [hsum2]; omega) hcs
        change 2 * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
        omega
      · have hB1 : 2 * 2 * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) ≤ (2 * 2 - 1) * (3 + 1) := by
          rw [hsum2, hLk]; omega
        have hB2 : 1 * (L 2).card ≤ 2 * 2 * (r - 3 + 1) := by rw [hLk]; omega
        have hwin : 2 * 2 * (∑ i ∈ Icc 1 2, (L i).card) <
            2 * (q + 1) * ((∑ i ∈ Icc 1 2, (L i).card) - r * 2 + 2) +
            1 * (∑ i ∈ Icc 1 (2 - 1), (L i).card) := by
          rw [hsum2, hLk]
          change 2 * 2 * (r + (r + 1)) < 2 * (q + 1) * (r + (r + 1) - r * 2 + 2) + 1 * (∑ i ∈ Icc 1 1, (L i).card)
          rw [hsum1, show r + (r + 1) - r * 2 + 2 = 3 by omega]; omega
        have h := hx_weighted_exact_no_dip (M := 3) (p := 1) (m := 2) free sub (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) depth disj quota step ne2
          (by rw [hsum2]; omega) hB1 hB2 hwin
        change r * 3 ≤ ∑ i ∈ Icc 1 3, (L i).card at h
        omega

/-- **Radius-4 Positive-Excess Floor for ALL `42 ≤ r ≤ q` (diagonal included!):**
Drops the diagonal threshold from `51` (`ext_weighted_cs_hx.lean`) all the way to **`42`**! -/
theorem radius4_floor_e3_pos_r42 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V)
    (r42 : 42 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 3 → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (h1 : (L 1).card = r) (ne3 : (L 3).Nonempty)
    (hE2 : r ≤ (L 2).card) (hE3 : 2 * r + 1 ≤ (L 2).card + (L 3).card) :
    3 * r ≤ (L 2).card + (L 3).card + (L 4).card := by
  have hsum2 : ∑ i ∈ Icc 1 2, (L i).card = r + (L 2).card := by
    have : Icc 1 2 = {1, 2} := by decide
    rw [this, sum_pair (by omega : (1 : ℕ) ≠ 2), h1]
  have hsum3 : ∑ i ∈ Icc 1 3, (L i).card = r + (L 2).card + (L 3).card := by
    rw [Finset.sum_Icc_succ_top (by omega), hsum2]
  have hsum4 : ∑ i ∈ Icc 1 4, (L i).card = r + (L 2).card + (L 3).card + (L 4).card := by
    rw [Finset.sum_Icc_succ_top (by omega), hsum3]
  by_cases h48 : 48 ≤ r
  · have h := hx_weighted_exact_all_depths (k := 3) free sub (by omega) (by omega) rq (by omega)
      depth disj quota step ne3 (by rw [hsum2]; omega) (by rw [hsum3]; omega)
    change r * 4 ≤ ∑ i ∈ Icc 1 4, (L i).card at h
    omega
  · set E := (L 2).card + (L 3).card - 2 * r
    have hL3_le : (L 3).card ≤ r + E := by omega
    by_cases hE5 : 5 ≤ E
    · have hcs : 2 * (∑ i ∈ Icc 1 3, (L i).card) <
          (q + 1) * ((∑ i ∈ Icc 1 3, (L i).card) - r * 3 + 2) := by
        rw [hsum3]
        have h1' : r + (L 2).card + (L 3).card - r * 3 + 2 = E + 2 := by omega
        rw [h1']
        have h2' : (r + 1) * (E + 2) ≤ (q + 1) * (E + 2) := Nat.mul_le_mul_right (E + 2) (by omega)
        have h3' : 2 * (r + (L 2).card + (L 3).card) = 6 * r + 2 * E := by omega
        have hexp : (r + 1) * (E + 2) = r * E + 2 * r + E + 2 := by ring
        have hrm1 : 5 * (r - 1) ≤ (r - 1) * E := by
          rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left (r - 1) hE5
        have hadd : (r - 1) * E + E = r * E := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      have h := hx_exact_plain_no_dip free sub (by omega) (by omega) depth disj quota step ne3
        (by rw [hsum3]; omega) hcs
      change r * 4 ≤ ∑ i ∈ Icc 1 4, (L i).card at h
      omega
    by_cases hE1 : E = 1
    · by_cases hr42 : r = 42
      · subst hr42
        have hB1 : 2 * 43 * ((∑ i ∈ Icc 1 3, (L i).card) - 42 * 3 + 2) ≤ (2 * 43 - 64) * (11 + 1) := by
          rw [hsum3]; omega
        have hB2 : 64 * (L 3).card ≤ 2 * 43 * (42 - 11 + 1) := by omega
        have hwin : 2 * 43 * (∑ i ∈ Icc 1 3, (L i).card) <
            43 * (q + 1) * ((∑ i ∈ Icc 1 3, (L i).card) - 42 * 3 + 2) +
            64 * (∑ i ∈ Icc 1 (3 - 1), (L i).card) := by
          rw [hsum3]
          change 2 * 43 * (42 + (L 2).card + (L 3).card) <
            43 * (q + 1) * (42 + (L 2).card + (L 3).card - 42 * 3 + 2) + 64 * (∑ i ∈ Icc 1 2, (L i).card)
          rw [hsum2, show 42 + (L 2).card + (L 3).card - 42 * 3 + 2 = 3 by omega]; omega
        have h := hx_weighted_exact_no_dip (M := 11) (p := 64) (m := 43) free sub (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) depth disj quota step ne3
          (by rw [hsum3]; omega) hB1 hB2 hwin
        change 42 * 4 ≤ ∑ i ∈ Icc 1 4, (L i).card at h
        omega
      · have hB1 : 2 * 2 * ((∑ i ∈ Icc 1 3, (L i).card) - r * 3 + 2) ≤ (2 * 2 - 3) * (11 + 1) := by
          rw [hsum3]; omega
        have hB2 : 3 * (L 3).card ≤ 2 * 2 * (r - 11 + 1) := by omega
        have hwin : 2 * 2 * (∑ i ∈ Icc 1 3, (L i).card) <
            2 * (q + 1) * ((∑ i ∈ Icc 1 3, (L i).card) - r * 3 + 2) +
            3 * (∑ i ∈ Icc 1 (3 - 1), (L i).card) := by
          rw [hsum3]
          change 2 * 2 * (r + (L 2).card + (L 3).card) <
            2 * (q + 1) * (r + (L 2).card + (L 3).card - r * 3 + 2) + 3 * (∑ i ∈ Icc 1 2, (L i).card)
          rw [hsum2, show r + (L 2).card + (L 3).card - r * 3 + 2 = 3 by omega]; omega
        have h := hx_weighted_exact_no_dip (M := 11) (p := 3) (m := 2) free sub (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) depth disj quota step ne3
          (by rw [hsum3]; omega) hB1 hB2 hwin
        change r * 4 ≤ ∑ i ∈ Icc 1 4, (L i).card at h
        omega
    · have hE234 : E = 2 ∨ E = 3 ∨ E = 4 := by omega
      have hB1 : 2 * 5 * ((∑ i ∈ Icc 1 3, (L i).card) - r * 3 + 2) ≤ (2 * 5 - 6) * (14 + 1) := by
        rw [hsum3]; omega
      have hB2 : 6 * (L 3).card ≤ 2 * 5 * (r - 14 + 1) := by omega
      have hwin : 2 * 5 * (∑ i ∈ Icc 1 3, (L i).card) <
          5 * (q + 1) * ((∑ i ∈ Icc 1 3, (L i).card) - r * 3 + 2) +
          6 * (∑ i ∈ Icc 1 (3 - 1), (L i).card) := by
        rw [hsum3]
        change 2 * 5 * (r + (L 2).card + (L 3).card) <
          5 * (q + 1) * (r + (L 2).card + (L 3).card - r * 3 + 2) + 6 * (∑ i ∈ Icc 1 2, (L i).card)
        rw [hsum2]
        rcases hE234 with hE2' | hE3' | hE4'
        · rw [show r + (L 2).card + (L 3).card - r * 3 + 2 = 4 by omega]; omega
        · rw [show r + (L 2).card + (L 3).card - r * 3 + 2 = 5 by omega]; omega
        · rw [show r + (L 2).card + (L 3).card - r * 3 + 2 = 6 by omega]; omega
      have h := hx_weighted_exact_no_dip (M := 14) (p := 6) (m := 5) free sub (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) depth disj quota step ne3
        (by rw [hsum3]; omega) hB1 hB2 hwin
      change r * 4 ≤ ∑ i ∈ Icc 1 4, (L i).card at h
      omega

#print axioms chvatal_szemeredi_weighted_exact
#print axioms hx_weighted_exact_floor
#print axioms hx_weighted_exact_no_dip
#print axioms hx_weighted_exact_all_depths
#print axioms radius3_floor_e2_pos_r8
#print axioms radius3_floor_e2_pos_s1_all_r
#print axioms radius4_floor_e3_pos_r42

end LeanCH.BR.ExtWeightedCSExact
