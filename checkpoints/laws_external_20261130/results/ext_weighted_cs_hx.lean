import checkpoints.shen_extension.EqualLayerTransit

/-!
# Multi-Step Weighted Chvátal–Szemerédi & Weighted High-Excess Law (`chvatal_szemeredi_weighted`)
## Pushing the `q ≥ r` Frontier: Collapsing the Open Excess Window from `O(k)` to `O(k² / r)`

Generic in `q`, `r`, `k`, `d`, `t`, `M`, `p`, `m`, `D`, `V`, `L`. Self-contained (imports only
`checkpoints.shen_extension.EqualLayerTransit`), zero `sorry`, zero `native_decide`, pure `ℕ`
arithmetic (no `ℚ` or `ℝ`).

## Main results

1. **Degree-preserving reduction step (`cs_reduction_step_two_deg`):**
   When `u ∈ A` (so `|outN(u)| ≥ r`), deleting `W_u = {u} ∪ inN_W(u)` and shortcutting to `outN(u)`
   preserves `out-deg ≥ r` on ALL of `A' = A \ W_u`, preserves `out-deg ≥ d` on `B' = B \ W_u`,
   and shrinks `B' ⊆ B` without ever moving vertices from `A` into `B`.

2. **Multi-Step Weighted Chvátal–Szemerédi (`chvatal_szemeredi_weighted`):**
   For disjoint `A, B` (`(A ∪ B).Nonempty`), `QFree D (A ∪ B) q` (`1 ≤ q`), out-degree `≥ r` on `A`
   and `≥ d` on `B` (`1 ≤ d ≤ r`), and ANY integers `M ≤ r`, `1 ≤ m`, `p ≤ 2 * m` satisfying:
   - Branch 1 & base: `2 * m * (d + 1) ≤ (2 * m - p) * (M + 1)`
   - Branch 2 stop:   `p * B.card ≤ 2 * m * (r - M + 1)`
   proves:
   **`m * q * (d + 1) + p * A.card ≤ 2 * m * (A ∪ B).card`**.
   Asymptotically with `α = p / m ≈ 2 - 2 √(2(d + 1) / r)`, this beats plain Chvátal–Szemerédi
   (`E < 2k`) and even inductive CH (`E < k`) whenever `k ≪ √r`, collapsing the open excess
   window to **`E_k ≲ 16 k² / r`** (completely empty for fixed `k` and large `r`, even on the
   diagonal `q = r`!).

3. **Weighted High-Excess Law (`hx_weighted_floor`, climb-ready `hx_weighted_no_dip`):**
   Shape-free, `keep`-free, range-free layered theorem in the vocabulary of `CumFloorLaw`.

4. **Non-trivial no-`keep` BFS instance (`hx_weighted_k2_diag_r15`):**
   Instantiates `hx_weighted_floor` directly on raw BFS layers at `k = 2` on the diagonal `q = r`,
   killing `|L 2| = r + 1, |L 3| ≤ r - 2` (`E_2 = 1`) for ALL `r ≥ 15` (and every `E_2 ≥ 1`)
   in one shot without invoking `lcv2` or `lcv3`!
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ExtWeightedCS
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

/-- **Multi-Step Weighted Chvátal–Szemerédi (`chvatal_szemeredi_weighted`):**
For disjoint `A, B` (`(A ∪ B).Nonempty`), `QFree D (A ∪ B) q` (`1 ≤ q`), out-degree `≥ r` on `A`
and `≥ d` on `B` (`1 ≤ d ≤ r`), and ANY integers `M ≤ r`, `1 ≤ m`, `p ≤ 2 * m` satisfying:
- Branch 1 & base: `2 * m * (d + 1) ≤ (2 * m - p) * (M + 1)`
- Branch 2 stop:   `p * B.card ≤ 2 * m * (r - M + 1)`
we have:
**`m * q * (d + 1) + p * A.card ≤ 2 * m * (A ∪ B).card`**. -/
theorem chvatal_szemeredi_weighted :
    ∀ q (D : CH.Digraph) (A B : Finset ℕ) (r d M p m : ℕ),
      Disjoint A B → (A ∪ B).Nonempty →
      1 ≤ q → 1 ≤ d → d ≤ r → M ≤ r → 1 ≤ m → p ≤ 2 * m →
      2 * m * (d + 1) ≤ (2 * m - p) * (M + 1) →
      p * B.card ≤ 2 * m * (r - M + 1) →
      (∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card) →
      (∀ b ∈ B, d ≤ (outN D (A ∪ B) b).card) →
      QFree D (A ∪ B) q →
      m * q * (d + 1) + p * A.card ≤ 2 * m * (A ∪ B).card := by
  classical
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro D A B r d M p m disj ne q1 d1 dr Mr m1 pm hB1 hB2 degA degB free
    set W := A ∪ B with hWdef
    have degW : ∀ v ∈ W, d ≤ (outN D W v).card := by
      intro v hv
      rcases mem_union.mp hv with hA | hB
      · exact dr.trans (degA v hA)
      · exact degB v hB
    -- Case 0: `A = ∅` -> plain `chvatal_szemeredi`
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · have hcs := chvatal_szemeredi q D W d ne d1 degW free
      have h1 : m * (q * (d + 1)) ≤ m * (2 * W.card) :=
        Nat.mul_le_mul_left m (by
          have : (q + 1) * (d + 1) = q * (d + 1) + (d + 1) := by ring
          omega)
      have h2 : m * q * (d + 1) = m * (q * (d + 1)) := by ring
      have h3 : 2 * m * W.card = m * (2 * W.card) := by ring
      simp only [card_empty, mul_zero, add_zero]
      omega
    -- Now `A.Nonempty`. Check base `q ≤ 2`:
    by_cases hq2 : q ≤ 2
    · obtain ⟨a, ha⟩ := hAne
      have haW : a ∈ W := mem_union_left _ ha
      have hsub : outN D W a ⊆ W.erase a := by
        intro y yo
        obtain ⟨yW, ay⟩ := mem_outN.mp yo
        refine mem_erase.mpr ⟨?_, yW⟩
        rintro rfl
        exact free y 1 le_rfl q1 (.step yW ay (.refl y))
      have hrW : r + 1 ≤ W.card := by
        have c1 := (degA a ha).trans (card_le_card hsub)
        rw [card_erase_of_mem haW] at c1
        have c2 := card_pos.mpr ⟨a, haW⟩
        omega
      have hMW : M + 1 ≤ W.card := by omega
      have h1 : m * q * (d + 1) ≤ 2 * m * (d + 1) := by
        have hqle : m * q ≤ 2 * m := by
          rw [Nat.mul_comm 2 m]; exact Nat.mul_le_mul_left m hq2
        exact Nat.mul_le_mul_right (d + 1) hqle
      have h2 : (2 * m - p) * (M + 1) ≤ (2 * m - p) * W.card :=
        Nat.mul_le_mul_left (2 * m - p) hMW
      have h3 : p * A.card ≤ p * W.card :=
        Nat.mul_le_mul_left p (card_le_card subset_union_left)
      have h4 : (2 * m - p) * W.card + p * W.card = 2 * m * W.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel pm]
      omega
    -- Inductive step: `3 ≤ q`
    have q3 : 3 ≤ q := by omega
    by_cases hbr1 : ∃ u ∈ A, M ≤ (inN D W u).card
    · -- Branch 1: `u ∈ A` with `|inN_W(u)| ≥ M` -> preserve high-degree set `A'`!
      obtain ⟨u, uA, hu_in⟩ := hbr1
      obtain ⟨D', A', B', s, hdisj', hne', hB'sub, hsM, hW'card, hA'card, hdegA', hdegB', hfree'⟩ :=
        cs_reduction_step_two_deg disj q3 d1 dr free degA degB uA hu_in
      have hB2' : p * B'.card ≤ 2 * m * (r - M + 1) :=
        (Nat.mul_le_mul_left p (card_le_card hB'sub)).trans hB2
      have hih := ih (q - 2) (by omega) D' A' B' r d M p m hdisj' hne' (by omega) d1 dr Mr m1 pm
        hB1 hB2' hdegA' hdegB' hfree'
      have hstep1 : 2 * m * (d + 1) ≤ (2 * m - p) * s :=
        hB1.trans (Nat.mul_le_mul_left (2 * m - p) hsM)
      have hstep2 : (2 * m - p) * s + p * s = 2 * m * s := by
        rw [← Nat.add_mul, Nat.sub_add_cancel pm]
      have hstep3 : p * A.card ≤ p * A'.card + p * s := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left p hA'card
      have hstep4 : m * q * (d + 1) = m * (q - 2) * (d + 1) + 2 * m * (d + 1) := by
        have hqeq : q = (q - 2) + 2 := by omega
        conv_lhs => rw [hqeq]
        ring
      have hstep5 : 2 * m * W.card = 2 * m * (A' ∪ B').card + 2 * m * s := by
        rw [← hW'card]; ring
      omega
    · -- Branch 2: every `u ∈ A` has `|inN_W(u)| < M` -> heavy in-degree vertex `u ∈ B`!
      push Not at hbr1
      have hM1 : 1 ≤ M := by
        obtain ⟨a, ha⟩ := hAne
        have := hbr1 a ha
        omega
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
        have hApos : 1 ≤ A.card := card_pos.mpr hAne
        have hrm1 : 1 ≤ r - M + 1 := by omega
        have : 1 ≤ A.card * (r - M + 1) := Nat.mul_pos hApos hrm1
        omega
      obtain ⟨u, uB, humax⟩ := exists_max_image B (fun x => (inN D W x).card) hBne
      set d_in := (inN D W u).card with hdin_def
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
      -- Multiply `hcs'` by `m * B.card` and cancel `B.card ≥ 1`
      have hBpos : 0 < B.card := card_pos.mpr hBne
      have hmul1 : m * B.card * ((q - 1) * (d + 1) + 2 * (d_in + 1)) ≤
          m * B.card * (2 * W.card) := Nat.mul_le_mul_left (m * B.card) hcs'
      have hmul2 : 2 * m * (A.card * (r - M + 1) + B.card * d) ≤ 2 * m * (B.card * d_in) :=
        Nat.mul_le_mul_left (2 * m) hB_din
      have hmul3 : A.card * (p * B.card) ≤ A.card * (2 * m * (r - M + 1)) :=
        Nat.mul_le_mul_left A.card hB2
      have hFinal : B.card * (m * q * (d + 1) + p * A.card) ≤ B.card * (2 * m * W.card) := by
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
        have h6 : B.card * (m * q * (d + 1)) ≤ B.card * (m * (q + 1) * (d + 1)) :=
          Nat.mul_le_mul_left B.card (Nat.mul_le_mul_right (d + 1) (Nat.mul_le_mul_left m (by omega)))
        have h7 : B.card * (m * q * (d + 1) + p * A.card) =
            B.card * (m * q * (d + 1)) + B.card * (p * A.card) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left hFinal hBpos

/-! ## Layered Weighted High-Excess Law (`hx_weighted_floor` & `hx_weighted_no_dip`) -/

/-- **Weighted High-Excess Law (`hx_weighted_floor`):**
No flatness, no shape, no `keep`, no range condition, works on the diagonal!
Given `k + 1 ≤ q`, `t + 1 ≤ r`, and ANY parameters `M ≤ r`, `1 ≤ m`, `p ≤ 2 * m` with
`2 * m * (t + 2) ≤ (2 * m - p) * (M + 1)` and `p * (L k).card ≤ 2 * m * (r - M + 1)`:
if `2 * m * (∑_{i=1}^k |L i|) < m * q * (t + 2) + p * (∑_{i=1}^{k-1} |L i|)`,
then `∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t ∧ r ≤ (L (k + 1)).card + t`. -/
theorem hx_weighted_floor {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k t M p m u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q)
    (tr : t + 1 ≤ r) (Mr : M ≤ r) (m1 : 1 ≤ m) (pm : p ≤ 2 * m)
    (hB1 : 2 * m * (t + 2) ≤ (2 * m - p) * (M + 1))
    (hB2 : p * (L k).card ≤ 2 * m * (r - M + 1))
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (ne : (L k).Nonempty)
    (hwin : 2 * m * (∑ i ∈ Icc 1 k, (L i).card) <
      m * q * (t + 2) + p * (∑ i ∈ Icc 1 (k - 1), (L i).card)) :
    ∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t ∧ r ≤ (L (k + 1)).card + t := by
  classical
  set A := (Icc 1 (k - 1)).biUnion L with hAdef
  set B := L k with hBdef
  have hdisjAB : Disjoint A B := by
    rw [hAdef, Finset.disjoint_biUnion_left]
    intro i hi
    obtain ⟨_, hik⟩ := mem_Icc.mp hi
    exact disj i k (by omega)
  have hAcard : A.card = ∑ i ∈ Icc 1 (k - 1), (L i).card :=
    card_biUnion (fun i _ j _ hij => disj i j hij)
  have hWcard : (A ∪ B).card = ∑ i ∈ Icc 1 k, (L i).card := by
    rw [card_union_of_disjoint hdisjAB, hAcard, hBdef]
    have hmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨k1, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have her : (Icc 1 k).erase k = Icc 1 (k - 1) := by
      ext x; simp only [mem_erase, mem_Icc]; omega
    rw [her]; omega
  have hAV : A ⊆ V := by
    intro v hv; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv; exact sub i hi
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
    intro y yo
    obtain ⟨j, jle, yj⟩ := step i i1 (by omega) v vi y yo
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exact (hnoRoot i i1 (by omega) v vi y yo yj).elim
    · refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
      by_cases hjk : j = k
      · subst hjk; exact mem_union_right _ yj
      · exact mem_union_left _ (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨jpos, by omega⟩, yj⟩)
  have hex : ∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t := by
    by_contra h
    push Not at h
    have hdegB : ∀ v ∈ B, t + 1 ≤ (outN D (A ∪ B) v).card := by
      intro v vi
      refine (Nat.succ_le_of_lt (h v vi)).trans (card_le_card ?_)
      intro y hy
      obtain ⟨yo, ynot⟩ := mem_sdiff.mp hy
      obtain ⟨j, jle, yj⟩ := step k k1 le_rfl v vi y yo
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · exact (hnoRoot k k1 le_rfl v vi y yo yj).elim
      · have hjk1 : j ≤ k := by
          by_contra hc
          have : j = k + 1 := by omega
          subst this; exact ynot yj
        refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
        by_cases hjk : j = k
        · subst hjk; exact mem_union_right _ yj
        · exact mem_union_left _ (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨jpos, by omega⟩, yj⟩)
    have hne : (A ∪ B).Nonempty := by obtain ⟨z, zm⟩ := ne; exact ⟨z, mem_union_right _ zm⟩
    have hcs := chvatal_szemeredi_weighted q D A B r (t + 1) M p m hdisjAB hne (by omega)
      (by omega) tr Mr m1 pm (by simpa [Nat.add_assoc] using hB1) hB2 hdegA hdegB
      (free.mono_set (union_subset hAV (sub k)))
    rw [hWcard, hAcard] at hcs
    have ht2 : t + 1 + 1 = t + 2 := by omega
    rw [ht2] at hcs
    omega
  obtain ⟨z, zm, hz⟩ := hex
  have hpay : r ≤ (L (k + 1)).card + t := by
    have hq := quota k k1 le_rfl z zm
    have hsp : outN D V z ⊆ (outN D V z \ L (k + 1)) ∪ L (k + 1) := fun w hw => by
      by_cases h1 : w ∈ L (k + 1)
      · exact mem_union_right _ h1
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, h1⟩)
    have c1 := card_le_card hsp
    have c2 := card_union_le (outN D V z \ L (k + 1)) (L (k + 1))
    omega
  exact ⟨z, zm, hz, hpay⟩

/-- **Climb-ready Weighted High-Excess Law (`hx_weighted_no_dip`).** -/
theorem hx_weighted_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k t M p m u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q)
    (tr : t + 1 ≤ r) (Mr : M ≤ r) (m1 : 1 ≤ m) (pm : p ≤ 2 * m)
    (hB1 : 2 * m * (t + 2) ≤ (2 * m - p) * (M + 1))
    (hB2 : p * (L k).card ≤ 2 * m * (r - M + 1))
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (ne : (L k).Nonempty)
    (hwin : 2 * m * (∑ i ∈ Icc 1 k, (L i).card) <
      m * q * (t + 2) + p * (∑ i ∈ Icc 1 (k - 1), (L i).card))
    (hdip : (L (k + 1)).card + t + 1 ≤ r) : False := by
  obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor free sub k1 kq tr Mr m1 pm hB1 hB2 depth disj quota
    step ne hwin
  omega

/-! ## Concrete Non-Trivial No-`keep` BFS Instance (`hx_weighted_k2_diag_r15`) -/

/-- **Non-trivial no-`keep` diagonal BFS instance (`hx_weighted_k2_diag_r15`):**
At depth `k = 2` on the diagonal `r ≤ q` with `15 ≤ r`, `|L 1| = r`, `|L 2| = r + 1` (`E_2 = 1`),
`hx_weighted_floor` proves `∃ z ∈ L 2, (outN D V z \ L 3).card ≤ 1 ∧ r ≤ (L 3).card + 1`
in ONE shot — without `lcv2` or `lcv3`! (Uses `M = 6, m = 7, p = 8`, i.e., `α = 8/7`.) -/
theorem hx_weighted_k2_diag_r15 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r15 : 15 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 2 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2 : (L 2).card = r + 1)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    ∃ z ∈ L 2, (outN D V z \ L 3).card ≤ 1 ∧ r ≤ (L 3).card + 1 := by
  have hsum2 : ∑ i ∈ Icc 1 2, (L i).card = 2 * r + 1 := by
    have h12 : Icc 1 2 = {1, 2} := by decide
    rw [h12, sum_pair (by omega), h1, h2]; omega
  have hsum1 : ∑ i ∈ Icc 1 (2 - 1), (L i).card = r := by
    have h11 : Icc 1 (2 - 1) = {1} := by decide
    rw [h11, sum_singleton, h1]
  have hne : (L 2).Nonempty := card_pos.mp (by omega)
  refine hx_weighted_floor (k := 2) (t := 1) (M := 6) (p := 8) (m := 7)
    free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by rw [h2]; omega) depth disj quota step hne ?_
  rw [hsum2, hsum1]
  omega

/-- **Unconditional Radius-3 Floor for ALL Positive Excess `E_2 ≥ 1` on `15 ≤ r ≤ q`
(`radius3_floor_e2_pos_r15`):**
Purely from `chvatal_szemeredi_weighted` + `chvatal_szemeredi` (no `lcv2`, no `lcv3`, no `keep`,
works on the diagonal `q = r`!): for all `15 ≤ r ≤ q`, `|L 1| = r`, `r + 1 ≤ |L 2|`,
we have **`2 * r ≤ (L 2).card + (L 3).card`**. -/
theorem radius3_floor_e2_pos_r15 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r15 : 15 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 2 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2pos : r + 1 ≤ (L 2).card)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    2 * r ≤ (L 2).card + (L 3).card := by
  by_cases hbig : 2 * r ≤ (L 2).card
  · omega
  set E := (L 2).card - r with hEdef
  have hL2_eq : (L 2).card = r + E := by omega
  have hne : (L 2).Nonempty := card_pos.mp (by omega)
  have hsum2 : ∑ i ∈ Icc 1 2, (L i).card = 2 * r + E := by
    have h12 : Icc 1 2 = {1, 2} := by decide
    rw [h12, sum_pair (by omega), h1]; omega
  have hsum1 : ∑ i ∈ Icc 1 (2 - 1), (L i).card = r := by
    have h11 : Icc 1 (2 - 1) = {1} := by decide
    rw [h11, sum_singleton, h1]
  by_cases hE1 : E = 1
  · obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 2) (t := 1) (M := 6) (p := 8) (m := 7)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) depth disj quota step hne (by rw [hsum2, hsum1]; omega)
    change r ≤ (L 3).card + 1 at hpay; omega
  by_cases hE2 : E = 2
  · obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 2) (t := 2) (M := 5) (p := 4) (m := 6)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) depth disj quota step hne (by rw [hsum2, hsum1]; omega)
    change r ≤ (L 3).card + 2 at hpay; omega
  · -- `3 ≤ E ≤ r - 1`: plain `chvatal_szemeredi` via `hx_weighted_floor` with `p = 0, m = 1, M = E + 1`!
    have hE3 : 3 ≤ E := by omega
    obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 2) (t := E) (M := E + 1) (p := 0) (m := 1)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp) depth disj quota step hne (by
        rw [hsum2, hsum1]; simp only [one_mul, zero_mul, add_zero]
        have h1 : r * (E + 2) ≤ q * (E + 2) := Nat.mul_le_mul_right (E + 2) rq
        have h2 : 3 * (r - 2) ≤ E * (r - 2) := Nat.mul_le_mul_right (r - 2) hE3
        have h3 : E * r = E * (r - 2) + 2 * E := by
          have : r = (r - 2) + 2 := by omega
          conv_lhs => rw [this]
          ring
        have h4 : r * (E + 2) = E * r + 2 * r := by ring
        omega)
    change r ≤ (L 3).card + E at hpay; omega

/-- **Unconditional Radius-4 Floor for ALL Positive Excess `E_3 ≥ 1` on `51 ≤ r ≤ q`
(`radius4_floor_e3_pos_r51` — Diagonal `q = r` Included!):**
For ALL `51 ≤ r ≤ q`, ANY shape `(r, |L 2|, |L 3|)` with `r ≤ |L 2|` and positive cumulative
excess `2 * r + 1 ≤ |L 2| + |L 3|` (`E_3 ≥ 1`), NO flatness, NO `keep`, NO `nodeep`:
proves **`3 * r ≤ (L 2).card + (L 3).card + (L 4).card`** (`|B_4(u)| ≥ 1 + 4r`)!

Every single positive excess `E_3 ∈ [1, r - 1]` is closed unconditionally by `hx_weighted_floor`
using four explicit constant tuples `(M, p, m)` for `E_3 ∈ {1, 2, 3, 4}` and plain
Chvátal–Szemerédi (`p = 0, m = 1`) for `E_3 ≥ 5`. -/
theorem radius4_floor_e3_pos_r51 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r51 : 51 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 3 → ∀ x ∈ L i, Walk D V u x i)
    (h1 : (L 1).card = r) (h2ge : r ≤ (L 2).card)
    (hE3pos : 2 * r + 1 ≤ (L 2).card + (L 3).card)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 3 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j) :
    3 * r ≤ (L 2).card + (L 3).card + (L 4).card := by
  classical
  by_cases hbig : 3 * r ≤ (L 2).card + (L 3).card
  · omega
  -- First rule out `L 3 = ∅`: then `L 1 ∪ L 2` is closed of size `< 4 * r` with out-deg `≥ r`,
  -- contradicting `chvatal_szemeredi` (`(q + 1)(r + 1) ≤ 8 * r`).
  rcases (L 3).eq_empty_or_nonempty with hL3e | hne
  · exfalso
    set W := L 1 ∪ L 2 with hWdef
    have hWV : W ⊆ V := union_subset (sub 1) (sub 2)
    have hWne : W.Nonempty := card_pos.mp (by rw [hWdef, card_union_of_disjoint (disj 1 2 (by omega)), h1]; omega)
    have hWcard : W.card < 4 * r := by
      rw [hWdef, card_union_of_disjoint (disj 1 2 (by omega)), h1]
      rw [hL3e, card_empty] at hbig; omega
    have hdegW : ∀ v ∈ W, r ≤ (outN D W v).card := by
      intro v hv
      have hno0 : ∀ i, 1 ≤ i → i ≤ 2 → v ∈ L i → ∀ x ∈ outN D V v, x ∉ L 0 := by
        intro i i1 i2 vi x xo x0
        have e := walk_zero (depth 0 (by omega) x x0)
        have wk := depth i (by omega) v vi
        rw [e] at wk
        exact free x (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
      rcases mem_union.mp hv with v1 | v2
      · refine (quota 1 le_rfl (by omega) v v1).trans (card_le_card ?_)
        intro x xo
        obtain ⟨j, jle, xj⟩ := step 1 le_rfl (by omega) v v1 x xo
        rcases Nat.eq_zero_or_pos j with rfl | jpos
        · exact (hno0 1 le_rfl (by omega) v1 x xo xj).elim
        · refine mem_outN.mpr ⟨?_, (mem_outN.mp xo).2⟩
          rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
          · exact mem_union_left _ xj
          · exact mem_union_right _ xj
      · refine (quota 2 (by omega) (by omega) v v2).trans (card_le_card ?_)
        intro x xo
        obtain ⟨j, jle, xj⟩ := step 2 (by omega) (by omega) v v2 x xo
        rcases Nat.eq_zero_or_pos j with rfl | jpos
        · exact (hno0 2 (by omega) (by omega) v2 x xo xj).elim
        · rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
          · exact mem_outN.mpr ⟨mem_union_left _ xj, (mem_outN.mp xo).2⟩
          · exact mem_outN.mpr ⟨mem_union_right _ xj, (mem_outN.mp xo).2⟩
          · rw [hL3e] at xj; exact (notMem_empty x xj).elim
    have hcs := chvatal_szemeredi q D W r hWne (by omega) hdegW (free.mono_set hWV)
    have h10 : 52 * (r + 1) ≤ (q + 1) * (r + 1) := Nat.mul_le_mul_right (r + 1) (by omega)
    omega
  -- Now `(L 3).Nonempty` and `1 ≤ E ≤ r - 1`
  set E := (L 2).card + (L 3).card - 2 * r with hEdef
  have hL3_le : (L 3).card ≤ r + E := by omega
  have hsum3 : ∑ i ∈ Icc 1 3, (L i).card = 3 * r + E := by
    have h13 : Icc 1 3 = {1, 2, 3} := by decide
    rw [h13, sum_insert (by decide), sum_pair (by decide : (2 : ℕ) ≠ 3), h1]
    omega
  have hsum2 : 2 * r ≤ ∑ i ∈ Icc 1 (3 - 1), (L i).card := by
    have h12 : Icc 1 (3 - 1) = {1, 2} := by decide
    rw [h12, sum_pair (by decide : (1 : ℕ) ≠ 2), h1]
    omega
  by_cases hE1 : E = 1
  · obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 3) (t := 1) (M := 12) (p := 20) (m := 13)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) depth disj quota step hne (by rw [hsum3]; omega)
    change r ≤ (L 4).card + 1 at hpay; omega
  by_cases hE2 : E = 2
  · obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 3) (t := 2) (M := 8) (p := 10) (m := 9)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) depth disj quota step hne (by rw [hsum3]; omega)
    change r ≤ (L 4).card + 2 at hpay; omega
  by_cases hE3 : E = 3
  · obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 3) (t := 3) (M := 6) (p := 4) (m := 7)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) depth disj quota step hne (by rw [hsum3]; omega)
    change r ≤ (L 4).card + 3 at hpay; omega
  by_cases hE4 : E = 4
  · obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 3) (t := 4) (M := 6) (p := 2) (m := 7)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) depth disj quota step hne (by rw [hsum3]; omega)
    change r ≤ (L 4).card + 4 at hpay; omega
  · -- `5 ≤ E ≤ r - 1`: plain `chvatal_szemeredi` (`M = E + 1, p = 0, m = 1`)!
    have hE5 : 5 ≤ E := by omega
    obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := 3) (t := E) (M := E + 1) (p := 0) (m := 1)
      free sub (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp) depth disj quota step hne (by
        rw [hsum3]; simp only [one_mul, zero_mul, add_zero]
        have h1 : r * (E + 2) ≤ q * (E + 2) := Nat.mul_le_mul_right (E + 2) rq
        have h2 : 5 * (r - 2) ≤ E * (r - 2) := Nat.mul_le_mul_right (r - 2) hE5
        have h3 : E * r = E * (r - 2) + 2 * E := by
          have : r = (r - 2) + 2 := by omega
          conv_lhs => rw [this]
          ring
        have h4 : r * (E + 2) = E * r + 2 * r := by ring
        omega)
    change r ≤ (L 4).card + E at hpay; omega

/-- **Universal All-Depth Positive-Excess Theorem (`hx_weighted_all_depths_pos_excess`):**
For **EVERY depth `k ≥ 2`**, **EVERY `r, q`** with **`16 * k * k ≤ r ≤ q`** (including the
**diagonal `q = r`**!), and **EVERY BFS layer sequence `L 1 … L k`** (NO flatness, NO shape,
NO `keep`, NO `nodeep`!) satisfying `r * (k - 1) ≤ ∑_{i=1}^{k-1} |L i|` (`E_{k-1} ≥ 0`) and
positive cumulative excess `r * k + 1 ≤ ∑_{i=1}^k |L i|` (`E_k ≥ 1`):
**`r * (k + 1) ≤ ∑_{i=1}^{k+1} (L i).card`** (i.e., **`E_{k+1} ≥ 0`**)!

Thus for all depths `k ≤ √r / 4` (even on the diagonal `q = r`!), the entire positive-excess
regime `E_k ≥ 1` is completely annihilated in one uniform theorem. -/
theorem hx_weighted_all_depths_pos_excess {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k2 : 2 ≤ k)
    (hrk : 16 * k * k ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (hPrev : r * (k - 1) ≤ ∑ i ∈ Icc 1 (k - 1), (L i).card)
    (hPos : r * k + 1 ≤ ∑ i ∈ Icc 1 k, (L i).card) :
    r * (k + 1) ≤ ∑ i ∈ Icc 1 (k + 1), (L i).card := by
  classical
  have hsum_k1 : ∑ i ∈ Icc 1 (k + 1), (L i).card = (∑ i ∈ Icc 1 k, (L i).card) + (L (k + 1)).card := by
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hsum_k : ∑ i ∈ Icc 1 k, (L i).card = (∑ i ∈ Icc 1 (k - 1), (L i).card) + (L k).card := by
    have hmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have her : (Icc 1 k).erase k = Icc 1 (k - 1) := by
      ext x; simp only [mem_erase, mem_Icc]; omega
    rw [her]; omega
  by_cases hbig : r * (k + 1) ≤ ∑ i ∈ Icc 1 k, (L i).card
  · omega
  -- Rule out `L k = ∅`: then `L 1 ∪ … ∪ L (k - 1)` is closed of size `< r * (k + 1)` with out-deg `≥ r`,
  -- contradicting `chvatal_szemeredi` (`(q + 1)(r + 1) ≤ 2 * r * (k + 1)` vs `16 k² ≤ r ≤ q`).
  rcases (L k).eq_empty_or_nonempty with hLke | hne
  · exfalso
    set W := (Icc 1 (k - 1)).biUnion L with hWdef
    have hWV : W ⊆ V := fun v hv => by
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv; exact sub i hi
    have hWcard : W.card = ∑ i ∈ Icc 1 (k - 1), (L i).card :=
      card_biUnion (fun i _ j _ hij => disj i j hij)
    have hWlt : W.card < r * (k + 1) := by
      rw [hWcard]; rw [hLke, card_empty] at hsum_k; omega
    have hWne : W.Nonempty := card_pos.mp (by
      rw [hWcard]
      have : 1 ≤ r * (k - 1) := Nat.mul_pos (by nlinarith) (by omega)
      omega)
    have hdegW : ∀ v ∈ W, r ≤ (outN D W v).card := by
      intro v hv
      obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
      obtain ⟨i1, ik1⟩ := mem_Icc.mp hi
      refine (quota i i1 (by omega) v vi).trans (card_le_card ?_)
      intro x xo
      obtain ⟨j, jle, xj⟩ := step i i1 (by omega) v vi x xo
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · have e := walk_zero (depth 0 (by omega) x xj)
        have wk := depth i (by omega) v vi
        rw [e] at wk
        have hk1q : k + 1 ≤ q := by nlinarith
        exact (free x (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)).elim
      · by_cases hjk : j = k
        · subst hjk; rw [hLke] at xj; exact (notMem_empty x xj).elim
        · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨jpos, by omega⟩, xj⟩, (mem_outN.mp xo).2⟩
    have hcs := chvatal_szemeredi q D W r hWne (by nlinarith) hdegW (free.mono_set hWV)
    have hqbig : 2 * (k + 1) ≤ q + 1 := by nlinarith
    have hmul : 2 * (k + 1) * r ≤ (q + 1) * (r + 1) :=
      Nat.mul_le_mul hqbig (by omega)
    have hcomm : 2 * (k + 1) * r = 2 * (r * (k + 1)) := by ring
    omega
  -- Now `(L k).Nonempty` and `1 ≤ t ≤ r - 1`, `|L k| ≤ r + t`.
  set t := (∑ i ∈ Icc 1 k, (L i).card) - r * k with htdef
  have hSumEq : ∑ i ∈ Icc 1 k, (L i).card = r * k + t := by omega
  have ht1 : 1 ≤ t := by omega
  have htr : t + 1 ≤ r := by
    have : r * (k + 1) = r * k + r := by ring
    omega
  have hrk1 : r * (k + 1) = r * k + r := by ring
  have hLk_le : (L k).card ≤ r + t := by
    have : r * k = r * (k - 1) + r := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      ring
    omega
  have hk1q : k + 1 ≤ q := by nlinarith
  have h6kr : 6 * k ≤ r := by nlinarith
  by_cases hbigt : 2 * k ≤ t
  · -- Case 1: `2 * k ≤ t` -> plain Chvátal–Szemerédi (`M = t + 1, p = 0, m = 1`)
    obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := k) (t := t) (M := t + 1) (p := 0) (m := 1)
      free sub (by omega) hk1q htr (by omega) le_rfl (by omega) (by omega) (by simp)
      depth disj quota step hne (by
        rw [hSumEq]; simp only [one_mul, zero_mul, add_zero]
        have h1 : r * (t + 2) ≤ q * (t + 2) := Nat.mul_le_mul_right (t + 2) rq
        have h2 : (2 * k) * r ≤ t * r := Nat.mul_le_mul_right r hbigt
        have h3 : r * (t + 2) = t * r + 2 * r := by ring
        have h4 : (2 * k) * r = 2 * (r * k) := by ring
        omega)
    omega
  · -- Case 2: `1 ≤ t ≤ 2 * k - 1` -> `M = 6 * k - 5, m = 6 * k - 4, p = 2 * (6 * k - 6 - t)`!
    set M := 6 * k - 5 with hMdef
    set m := 6 * k - 4 with hmdef
    set p := 2 * (6 * k - 6 - t) with hpdef
    have hMr : M ≤ r := by omega
    have hmr : m < r := by omega
    have hB1 : 2 * m * (t + 2) ≤ (2 * m - p) * (M + 1) := by
      have h1 : 2 * m - p = 2 * (t + 2) := by omega
      have h2 : M + 1 = m := by omega
      rw [h1, h2]; ring_nf; omega
    have hB2 : p * (L k).card ≤ 2 * m * (r - M + 1) := by
      have hsub1 : p * (L k).card ≤ p * (r + t) := Nat.mul_le_mul_left p hLk_le
      have hM_mul : M * (M + t) ≤ 48 * k * k := by
        have h1 : M ≤ 6 * k := by omega
        have h2 : M + t ≤ 8 * k := by omega
        have h3 := Nat.mul_le_mul h1 h2
        have h4 : 6 * k * (8 * k) = 48 * k * k := by ring
        omega
      have h3r : 48 * k * k ≤ r * (t + 2) := by
        have h1 : 3 * (16 * k * k) ≤ 3 * r := Nat.mul_le_mul_left 3 hrk
        have h2 : 3 * r ≤ (t + 2) * r := Nat.mul_le_mul_right r (by omega)
        have h3 : (t + 2) * r = r * (t + 2) := by ring
        have h4 : 3 * (16 * k * k) = 48 * k * k := by ring
        omega
      have hid : 2 * m * (r - M + 1) + 2 * (M * (M + t)) =
          p * (r + t) + 2 * (r * (t + 2)) + 2 * (t * (t + 1) + 1) := by
        rw [hMdef, hmdef, hpdef]
        zify [show 6 * k - 5 ≤ r by omega, show 5 ≤ 6 * k by omega,
              show 4 ≤ 6 * k by omega, show 6 ≤ 6 * k by omega, show t ≤ 6 * k - 6 by omega]
        ring
      omega
    have hWin : 2 * m * (∑ i ∈ Icc 1 k, (L i).card) <
        m * q * (t + 2) + p * (∑ i ∈ Icc 1 (k - 1), (L i).card) := by
      rw [hSumEq]
      have hq1 : m * r * (t + 2) ≤ m * q * (t + 2) :=
        Nat.mul_le_mul_right (t + 2) (Nat.mul_le_mul_left m rq)
      have hp1 : p * (r * (k - 1)) ≤ p * (∑ i ∈ Icc 1 (k - 1), (L i).card) :=
        Nat.mul_le_mul_left p hPrev
      have hcoeff : 2 * m * (r * k + t) + 2 * t * (r - m) + 4 * (k - 1) * (t - 1) * r =
          m * r * (t + 2) + p * (r * (k - 1)) := by
        rw [hmdef, hpdef]
        zify [show 6 * k - 4 ≤ r by omega, show 1 ≤ k by omega, show 1 ≤ t by omega,
              show 4 ≤ 6 * k by omega, show 6 ≤ 6 * k by omega, show t ≤ 6 * k - 6 by omega]
        ring
      have hpos : 0 < 2 * t * (r - m) := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨_, _, _, hpay⟩ := hx_weighted_floor (k := k) (t := t) (M := M) (p := p) (m := m)
      free sub (by omega) hk1q htr hMr (by omega) (by omega) hB1 hB2 depth disj quota step hne hWin
    omega

#print axioms cs_reduction_step_two_deg
#print axioms chvatal_szemeredi_weighted
#print axioms hx_weighted_floor
#print axioms hx_weighted_no_dip
#print axioms hx_weighted_k2_diag_r15
#print axioms radius3_floor_e2_pos_r15
#print axioms radius4_floor_e3_pos_r51
#print axioms hx_weighted_all_depths_pos_excess

end LeanCH.BR.ExtWeightedCS
