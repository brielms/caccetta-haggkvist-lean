import checkpoints.laws_external_20261130.results.ext_uniform_far_engine
-- claude: module-path copy of claude_LawS6.lean (the original imports bare oleans).

/-!
# Law S, part 8 (claude, 1 Dec): general widths, tail closures, the reduction.

Arbitrary prefix widths `≥ r` with prefix excess `E_{k-1} ≤ q - r - 1`. The core of a layer is
`L ℓ` minus the **tail closure** `Tl ℓ` (vertices of `L ℓ` that reach, inside `L ℓ`, a tail = a vertex
with a head outside `L ℓ ∪ L (ℓ+1)`). Such a core is closed with no invariant (`Yc_closed`).

`cvS_reduce`: clean vertex in `L k` from two layer facts:
* `noLow` (no arc from a tail of `L m` into the closure `Tl ℓ` of a lower layer, `m ≤ k-1`);
* `floor` (`r + |Tl ℓ| ≤ |L ℓ| + 1`, core `≥ r - 1`) and `tq` (`|Tl ℓ| + r + 1 ≤ q`),
plus the range condition. Escapes run through the tail closure: length `≤ |Tl ℓ| + 1 ≤ q - r`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS6
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar

/-- Tail closure of `L ℓ`: vertices that reach, inside `L ℓ`, a vertex with a head off `L ℓ ∪ L (ℓ+1)`. -/
noncomputable def Tl (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (ℓ : ℕ) : Finset ℕ := by
  classical exact (L ℓ).filter (fun v => ∃ x ∈ L ℓ, ∃ n, Walk D (L ℓ) v x n ∧ ¬ outN D V x ⊆ L ℓ ∪ L (ℓ+1))

/-- Closure core of `L ℓ`. -/
noncomputable def Yc (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (ℓ : ℕ) : Finset ℕ :=
  L ℓ \ Tl D V L ℓ

theorem mem_Tl {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {ℓ v : ℕ} :
    v ∈ Tl D V L ℓ ↔ v ∈ L ℓ ∧ ∃ x ∈ L ℓ, ∃ n, Walk D (L ℓ) v x n ∧ ¬ outN D V x ⊆ L ℓ ∪ L (ℓ+1) := by
  classical unfold Tl; exact mem_filter

theorem Tl_sub {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {ℓ : ℕ} : Tl D V L ℓ ⊆ L ℓ :=
  fun _ h => (mem_Tl.mp h).1

/-- The closure core is closed: heads in the core or the next layer. -/
theorem Yc_closed {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {ℓ v : ℕ}
    (vY : v ∈ Yc D V L ℓ) : outN D V v ⊆ Yc D V L ℓ ∪ L (ℓ+1) := by
  obtain ⟨vL, vT⟩ := mem_sdiff.mp vY
  have nt : outN D V v ⊆ L ℓ ∪ L (ℓ+1) := by
    by_contra h
    exact vT (mem_Tl.mpr ⟨vL, v, vL, 0, .refl v, h⟩)
  intro x xo
  rcases mem_union.mp (nt xo) with xL | xL
  · refine mem_union_left _ (mem_sdiff.mpr ⟨xL, fun xT => vT ?_⟩)
    obtain ⟨-, y, yL, n, wk, yt⟩ := mem_Tl.mp xT
    exact mem_Tl.mpr ⟨vL, y, yL, n+1, .step xL (mem_outN.mp xo).2 wk, yt⟩
  · exact mem_union_right _ xL

/-- A walk inside `L ℓ` ending at a tail stays in the tail closure. -/
theorem walk_Tl {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {ℓ : ℕ} {a c n : ℕ}
    (wk : Walk D (L ℓ) a c n) (cL : c ∈ L ℓ) (ct : ¬ outN D V c ⊆ L ℓ ∪ L (ℓ+1)) :
    Walk D (Tl D V L ℓ) a c n := by
  induction wk with
  | refl a => exact .refl a
  | step hb hab w ih =>
    exact .step (mem_Tl.mpr ⟨hb, _, cL, _, w, ct⟩) hab (ih cL ct)

/-- General-width BFS prefix: `L 1 … L (k-1)` of width `≥ r`, excess `E_{k-1} ≤ q - r - 1`, top `≤ r`. -/
structure GP (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  kq : k + 1 ≤ q
  k2 : 2 ≤ k
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  lo : ∀ i, 1 ≤ i → i ≤ k - 1 → r ≤ (L i).card
  budget : suffixExcess L r 0 k + r + 1 ≤ q
  narrow : (L k).card ≤ r
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)

namespace GP
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem suffix_nonneg (H : GP D V L q r k u) {m t : ℕ} (tk : t ≤ k) :
    0 ≤ suffixExcess L r m t := by
  unfold suffixExcess
  apply sum_nonneg
  intro i hi
  rw [mem_Icc] at hi
  have := H.lo i (by omega) (by omega)
  omega

theorem suffix_le (H : GP D V L q r k u) {m t : ℕ} (tk : t ≤ k) :
    suffixExcess L r m t ≤ suffixExcess L r 0 k := by
  unfold suffixExcess
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi; rw [mem_Icc] at hi ⊢; omega
  · intro i hi _
    rw [mem_Icc] at hi
    have := H.lo i (by omega) (by omega)
    omega

/-- One layer's excess is at most the prefix excess. -/
theorem excess_le (H : GP D V L q r k u) {j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 1) :
    ((L j).card : ℤ) - r ≤ suffixExcess L r 0 k := by
  unfold suffixExcess
  refine single_le_sum (f := fun m => ((L m).card : ℤ) - (r : ℤ)) ?_ (mem_Icc.mpr ⟨by omega, jk⟩)
  intro i hi
  rw [mem_Icc] at hi
  have := H.lo i (by omega) (by omega)
  omega

theorem width_le (H : GP D V L q r k u) {j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 1) :
    (L j).card + 1 ≤ q := by
  have := H.excess_le j1 jk; have := H.budget; omega

theorem noRoot (H : GP D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := BRq3.walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- A tail of `L ℓ` has a back head in `L 1 … L (ℓ-1)`. -/
theorem tail_back (H : GP D V L q r k u) {ℓ c : ℕ} (l1 : 1 ≤ ℓ) (lk : ℓ ≤ k)
    (cm : c ∈ L ℓ) (ct : ¬ outN D V c ⊆ L ℓ ∪ L (ℓ+1)) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j < ℓ ∧ w ∈ L j := by
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step ℓ l1 lk c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.noRoot l1 lk cm wo)
    · exact e
  · by_contra hc
    rcases (show j = ℓ ∨ j = ℓ + 1 by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- **Closure escape.** Under `noLow`, a closure vertex `y ∈ Tl j` (`1 ≤ j ≤ k-1`) walks in
`n + 1 ≤ |Tl j|` steps... precisely: `y ⇝ x → w` with `x` a tail, `w` a core vertex of a lower layer. -/
theorem escape (H : GP D V L q r k u)
    (noLow : ∀ ℓ m, 1 ≤ ℓ → ℓ < m → m ≤ k - 1 → ∀ x ∈ L m, ∀ c ∈ Tl D V L ℓ, ¬ D x c = true)
    {j y : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 1) (yT : y ∈ Tl D V L j) :
    ∃ w j' n, 1 ≤ j' ∧ j' < j ∧ w ∈ Yc D V L j' ∧ n + 1 ≤ (Tl D V L j).card ∧ Walk D V y w (n + 1) := by
  classical
  obtain ⟨yL, x, xL, n0, wk0, xt⟩ := mem_Tl.mp yT
  have wkT := walk_Tl wk0 xL xt
  have TV : Tl D V L j ⊆ V := Tl_sub.trans (H.sub j)
  obtain ⟨h, hh⟩ := exists_rank (D := D) (Tl D V L j) (H.free.mono_set TV)
    (by have := card_le_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := j)); have := H.width_le j1 jk; omega)
  have xR : x ∈ Rch D (Tl D V L j) y := mem_Rch.mpr ⟨mem_Tl.mpr ⟨xL, x, xL, 0, .refl x, xt⟩, n0, wkT⟩
  obtain ⟨n, hn, wk⟩ := Rch_short hh yT xR
  obtain ⟨w, wo, j', j'1, j'j, wj⟩ := H.tail_back j1 (by omega) xL xt
  have wY : w ∈ Yc D V L j' := by
    refine mem_sdiff.mpr ⟨wj, fun wT => noLow j' j j'1 j'j jk x xL w wT (mem_outN.mp wo).2⟩
  exact ⟨w, j', n, j'1, j'j, wY, hn, (wk.mono TV).snoc (mem_outN.mp wo).1 (mem_outN.mp wo).2⟩

/-- One escape certificate (budget `β = r`) for `uniform_cv_step`. -/
theorem esc (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (floor : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → r + (Tl D V L ℓ).card ≤ (L ℓ).card + 1)
    {a y' d j' : ℕ} (j1 : 1 ≤ j') (jk : j' ≤ k - 2) (ym : y' ∈ Yc D V L j')
    (wk : Walk D V a y' d) (d1 : 1 ≤ d) (dq : d + r ≤ q) :
    ∃ (j'' y'' d' β C' : ℕ), 1 ≤ j'' ∧ j'' ≤ k - 2 ∧ y'' ∈ Yc D V L j'' ∧
      Walk D V a y'' d' ∧ 1 ≤ d' ∧ d' + β ≤ q ∧
      (∀ m, j'' < m → m ≤ k - 1 →
        (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Yc D V L m).card : ℤ)) ∧
      (C' : ℤ) ≤ (β : ℤ) - ((k - 1 - j'' : ℕ) : ℤ) - suffixExcess L r j'' k ∧
      2 * (Yc D V L j'').card ≤ C' * (C' + 1) := by
  refine ⟨j', y', d, r, C, j1, jk, ym, wk, d1, dq, ?_, ?_, ?_⟩
  · intro m a b
    have := H.suffix_nonneg (m := m) (t := k) le_rfl
    have hf := floor m (by omega) b
    have hc : (Yc D V L m).card = (L m).card - (Tl D V L m).card := card_sdiff_of_subset Tl_sub
    have := card_le_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := m))
    have : 1 ≤ k - m := by omega
    rw [hc]
    push_cast [Nat.cast_sub (show (Tl D V L m).card ≤ (L m).card by omega)]
    omega
  · have := H.suffix_le (m := j') (t := k) le_rfl
    have : k - 1 - j' ≤ k - 2 := by omega
    omega
  · have := card_le_card (sdiff_subset (s := L j') (t := Tl D V L j'))
    have := big j' j1 (by omega)
    unfold Yc
    omega

end GP

/-- **CV-S reduction for general widths.** A general-width prefix (`GP`: widths `≥ r` on `L 1 … L (k-1)`,
`E_{k-1} + r + 1 ≤ q`, top `≤ r`), the range condition (`C + (k-2) + E_{k-1} ≤ r`, `2 |L ℓ| ≤ C (C+1)`), and the
closure facts `noLow`, `floor` (core `≥ r - 1`), `tq` (`|Tl ℓ| + r + 1 ≤ q`). Then some `z ∈ L k` has all heads in `L (k+1)`, so `|L (k+1)| ≥ r`. -/
theorem cvS_reduce {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : GP D V L q r k u)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (noLow : ∀ ℓ m, 1 ≤ ℓ → ℓ < m → m ≤ k - 1 → ∀ x ∈ L m, ∀ c ∈ Tl D V L ℓ, ¬ D x c = true)
    (floor : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → r + (Tl D V L ℓ).card ≤ (L ℓ).card + 1)
    (tq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (Tl D V L ℓ).card + r + 1 ≤ q)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have k2 := H.k2; have kq := H.kq; have r3 := H.r3; have bud := H.budget
  have P : ClosedCorePrefix D V L (Yc D V L) q r k u :=
    { free := H.free, sub := H.sub, r3 := H.r3, rq := by have := H.suffix_nonneg (m := 0) (t := k) le_rfl; omega,
      k2 := k2, kq := by omega
      depth := H.depth
      topPrevLo := H.lo (k-1) (by omega) le_rfl
      topPrevHi := by have := H.width_le (j := k-1) (by omega) le_rfl; omega
      narrow := H.narrow
      disj := H.disj (k-1) k (by omega)
      quota := H.quota
      step := H.step
      YL := fun ℓ _ _ => sdiff_subset
      Ysmall := fun ℓ l1 lk => by
        have := card_le_card (sdiff_subset (s := L ℓ) (t := Tl D V L ℓ))
        have := H.width_le l1 lk; unfold Yc; omega
      Ycl := fun ℓ _ _ v vY => Yc_closed vY }
  -- the escape from a closure vertex `y ∈ Tl j` entered from `a` by one arc
  have viaT : ∀ a y j, 1 ≤ j → j ≤ k - 1 → y ∈ Tl D V L j → y ∈ outN D V a →
      ∃ (j'' y'' d' β C' : ℕ), 1 ≤ j'' ∧ j'' ≤ k - 2 ∧ y'' ∈ Yc D V L j'' ∧
      Walk D V a y'' d' ∧ 1 ≤ d' ∧ d' + β ≤ q ∧
      (∀ m, j'' < m → m ≤ k - 1 →
        (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Yc D V L m).card : ℤ)) ∧
      (C' : ℤ) ≤ (β : ℤ) - ((k - 1 - j'' : ℕ) : ℤ) - suffixExcess L r j'' k ∧
      2 * (Yc D V L j'').card ≤ C' * (C' + 1) := by
    intro a y j j1 jk yT yo
    obtain ⟨w, j', n, j'1, j'j, wY, hn, wk⟩ := H.escape noLow j1 jk yT
    have hf := tq j j1 jk
    exact H.esc rng big floor j'1 (by omega) wY (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk)
      (by omega) (by omega)
  exact ExtUniformFar.uniform_cv_step P ne
    (by
      intro z zm y yo j j1 jk yj
      by_cases yT : y ∈ Tl D V L j
      · exact viaT z y j j1 (by omega) yT yo
      · exact H.esc rng big floor j1 jk (mem_sdiff.mpr ⟨yj, yT⟩)
          (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.refl y)) le_rfl
          (by have := H.suffix_nonneg (m := 0) (t := k) le_rfl; omega))
    (by
      intro x xm s sm arc
      obtain ⟨sW, sc⟩ := mem_sdiff.mp sm
      have sT : s ∈ Tl D V L (k-1) := by
        by_contra h; exact sc (mem_sdiff.mpr ⟨sW, h⟩)
      exact viaT x s (k-1) (by omega) le_rfl sT (mem_outN.mpr ⟨H.sub _ sW, arc⟩))

#print axioms GP.escape
#print axioms cvS_reduce

end LeanCH.BR.ClaudeLawS6
