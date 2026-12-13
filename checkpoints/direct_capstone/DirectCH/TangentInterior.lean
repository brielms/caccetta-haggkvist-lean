import checkpoints.direct_capstone.DirectCH.TangentThree

/-! # Interior Reduction of `Tangent.Critical`: Eliminating `s = 0`, All-`r` Rigidity, and `det M_r ≠ 0`

Upgrades [TangentThree](DirectCH/TangentThree.lean) by proving five structural theorems
closing both the `s = 0` boundary and the identically-singular pencil branch (`det M_r ≡ 0`):

1. **`Pair.perturb_single_neg` (Lemma P):** For any `P : Pair D s x y` (`0 ≤ s < 1`) and any
   vertex `k`, perturbing `x` along `(loads D s)⁻¹ *ᵥ b` yields strictly positive probability
   vectors `z = x + ε • h` (`0 < ε ≤ ε₀`) with `(game D s *ᵥ z) i > 0` for all `i ≠ k` and
   `(game D s *ᵥ z) k < 0`.
2. **`Pair.no_nonzero_base_zero` (Theorem T13):** On a prime, strongly connected, `Skew.First`
   digraph, `Pair D 0 x y` excludes every nonzero nonnegative `Base D w` (`F w ≥ 0`), via
   `Contact.locate` and exact equality in `Contact.tally` forcing either a proper module or a
   tight interval circulant (`x = y`).
3. **`necessary_interior` (Corollary T14 + Global `OccursAny` Descent):** Every `ShiftFailure 3 n`
   descends to `CriticalAll G s u v` with strictly interior `0 < s < 1`, global open-interval
   minimality `∀ r ∈ (0, 1), ∀ m < |V|, ¬Occurs r m`, and all-`r` rigidity
   `∀ r ∈ (0, 1), RigidBelow r |V|`. Gives `literal_CH3_of_inverse_symmetry_open` on `(0, 1)`.
4. **`CriticalAll.no_interior_boundary_null` (T15a) & `CriticalAll.no_boundary_superharmonic_above` (T15b):**
   Rules out every boundary null vector on `(0, 1)` (left and right) and every boundary
   superharmonic vector `game D r *ᵥ z ≥ 0` on `[s, 1)`.
5. **`CriticalAll.det_pencil_ne_zero` (T16):** Proves `∃ r : ℝ, (game D r).det ≠ 0` via
   connectedness of `(0, 1)` + compactness of `Δ_V × Δ_V` + T15a + `RowChoice.full_zero` + T13.
6. **`CriticalAll.no_vertex_deletion_superharmonic` (T17):** Rules out positive superharmonic
   vectors on every single-vertex deletion `D - a` at `s`.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Tangent

open Finset UnitLoads Skew RowChoice Contact TiedNeighborhoods SeymourCuts Filter Topology
open LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open scoped Matrix

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

/-! ## Part 1: Single-Row Negative Perturbation (Lemma P) -/

private lemma Pair.exists_ne (P : Pair D s x y) (k : V) : ∃ j : V, j ≠ k := by
  by_contra! all
  apply P.ne
  ext i
  have h1 : x k = 1 := by
    have hs := P.xm
    rw [show (univ : Finset V) = {k} from by ext j; simp [all j], sum_singleton] at hs
    exact hs
  have h2 : y k = 1 := by
    have hs := P.ym
    rw [show (univ : Finset V) = {k} from by ext j; simp [all j], sum_singleton] at hs
    exact hs
  rw [all i, h1, h2]

/-- Perturb `x` along `(loads D s)⁻¹ *ᵥ b` to make `(game D s *ᵥ z) i > 0` at every `i ≠ k`
and strictly negative at `k`, keeping `z > 0` and `∑ z = 1`. -/
theorem Pair.perturb_single_neg (P : Pair D s x y) (k : V) :
    ∃ (ε₀ : ℝ) (h : V → ℝ), 0 < ε₀ ∧ (∑ i, h i) = 0 ∧
      (∀ i, i ≠ k → (game D s *ᵥ h) i = 1) ∧
      (game D s *ᵥ h) k < 0 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let z := x + ε • h
        (∀ i, 0 < z i) ∧ (∑ i, z i) = 1 ∧
        (∀ i, i ≠ k → 0 < (game D s *ᵥ z) i) ∧ (game D s *ᵥ z) k < 0 := by
  obtain ⟨j₀, hj₀⟩ := P.exists_ne k
  have hyk_lt : y k < 1 := by
    have hsum : y k + y j₀ ≤ ∑ i, y i := by
      have hsub : ({k, j₀} : Finset V) ⊆ univ := subset_univ _
      have hle := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (P.yp i).le)
      rwa [sum_pair hj₀.symm] at hle
    linarith only [hsum, P.ym, P.yp j₀]
  let b : V → ℝ := fun i => if i = k then -(1 - y k) / y k else 1
  have hyb : y ⬝ᵥ b = 0 := by
    unfold dotProduct
    rw [← add_sum_erase univ (fun i => y i * b i) (mem_univ k)]
    have hk_term : y k * b k = -(1 - y k) := by
      simp only [b, ↓reduceIte]
      exact mul_div_cancel₀ _ (P.yp k).ne'
    have hrest : (∑ i ∈ univ.erase k, y i * b i) = 1 - y k := by
      have hcongr : (∑ i ∈ univ.erase k, y i * b i) = ∑ i ∈ univ.erase k, y i := by
        refine sum_congr rfl fun i hi => ?_
        have hne : i ≠ k := (mem_erase.mp hi).1
        simp [b, hne]
      rw [hcongr]
      have hadd := add_sum_erase univ y (mem_univ k)
      linarith only [hadd, P.ym]
    linarith only [hk_term, hrest]
  let h : V → ℝ := (loads D s)⁻¹ *ᵥ b
  have hsolve : loads D s *ᵥ h = b := P.solve b
  have hsum_h : ∑ i, h i = 0 := by
    rw [← P.load_sum h, hsolve, hyb]
  have hgame_h : game D s *ᵥ h = b := by
    have ha := loads_apply D s h
    rw [hsolve, hsum_h, zero_smul, add_zero] at ha
    exact ha.symm
  obtain ⟨imin, _, hmin⟩ := exists_min_image univ x ⟨k, mem_univ k⟩
  obtain ⟨imax, _, hmax⟩ := exists_max_image univ (fun i => |h i|) ⟨k, mem_univ k⟩
  let ε₀ : ℝ := x imin / (2 * (|h imax| + 1))
  have hden_pos : 0 < 2 * (|h imax| + 1) := by
    have : 0 ≤ |h imax| := abs_nonneg _
    linarith only [this]
  have hε₀ : 0 < ε₀ := div_pos (P.xp imin) hden_pos
  have hbk_neg : b k < 0 := by
    simp only [b, ↓reduceIte]
    exact div_neg_of_neg_of_pos (by linarith only [hyk_lt]) (P.yp k)
  refine ⟨ε₀, h, hε₀, hsum_h,
    fun i hi => by rw [hgame_h]; simp [b, hi],
    by rw [hgame_h]; exact hbk_neg,
    fun ε hε_pos hε_le => ?_⟩
  dsimp only
  have hpos : ∀ i, 0 < (x + ε • h) i := by
    intro i
    change 0 < x i + ε * h i
    have h1 : |h i| ≤ |h imax| := hmax i (mem_univ i)
    have h2 : ε * |h i| ≤ ε₀ * (|h imax| + 1) := by
      have hle1 : ε * |h i| ≤ ε * (|h imax| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1]) hε_pos.le
      have hle2 : ε * (|h imax| + 1) ≤ ε₀ * (|h imax| + 1) :=
        mul_le_mul_of_nonneg_right hε_le (by linarith only [abs_nonneg (h imax)])
      exact hle1.trans hle2
    have h3 : ε₀ * (|h imax| + 1) = x imin / 2 := by
      dsimp only [ε₀]
      field_simp [show |h imax| + 1 ≠ 0 by linarith only [abs_nonneg (h imax)]]
    have h4 : -|h i| ≤ h i := neg_abs_le (h i)
    have h5 : -(ε * |h i|) ≤ ε * h i := by
      have := mul_le_mul_of_nonneg_left h4 hε_pos.le
      linarith only [this]
    have h6 : x imin ≤ x i := hmin i (mem_univ i)
    linarith only [h2, h3, h5, h6, P.xp imin]
  have hsum_z : ∑ i, (x + ε • h) i = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      P.xm, hsum_h, mul_zero, add_zero]
  have hgame_z : game D s *ᵥ (x + ε • h) = ε • b := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, P.right, hgame_h, zero_add]
  refine ⟨hpos, hsum_z, fun i hi => ?_, ?_⟩
  · rw [hgame_z, Pi.smul_apply, smul_eq_mul]
    simp only [b, hi, ↓reduceIte, mul_one]
    exact hε_pos
  · rw [hgame_z, Pi.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hε_pos hbk_neg

/-! ## Part 2: Theorem T13 — No Nonzero `Base D w` at `s = 0` -/

private lemma below_of_skewFirst (F : Skew.First D) {S : Finset V} {z : V → ℝ}
    (zp : ∀ i, 0 < z i) : Contact.Below D z S univ := by
  intro i hi T ne sub
  let y : V → ℝ := fun j => if j ∈ T then z j else 0
  have nn : ∀ j, 0 ≤ y j := fun j => by
    dsimp only [y]
    split_ifs
    · exact (zp j).le
    · exact le_rfl
  obtain ⟨j, hj⟩ := ne
  have yj : 0 < y j := by simp [y, hj, zp j]
  have yi : y i = 0 := by
    have hni : i ∉ T := fun h => (mem_sdiff.mp (sub h)).2 hi
    simp [y, hni]
  obtain ⟨u, hu, price⟩ := small_row F ⟨le_rfl, zero_le_one⟩ nn ⟨j, yj⟩ ⟨i, yi⟩
  have tu : u ∈ T := by
    by_contra no
    simp [y, no] at hu
  have part : (∑ v ∈ outN D u, y v) = ∑ v ∈ children D T u, z v := by
    have heq : children D T u = (outN D u).filter (· ∈ T) := by
      ext v; simp [mem_outN, and_comm]
    rw [heq, sum_filter]
  have whole : (∑ v, y v) = ∑ v ∈ T, z v := by
    dsimp only [y]
    rw [← sum_filter (s := univ) (p := fun v => v ∈ T) (f := z), filter_mem_eq_inter, univ_inter]
  have hload : (game D 0 *ᵥ y) u = y u + 3 * (∑ v ∈ outN D u, y v) - ∑ v, y v := by
    rw [Skew.load]; ring
  rw [hload, part, whole, show y u = z u by simp [y, tu]] at price
  exact ⟨u, tu, by linarith only [price]⟩

omit [DecidableEq V] [DecidableRel D] in
private lemma exists_arc_into_of_strong (strong : StronglyConnected D) {A : Finset V}
    (ha : A.Nonempty) (hne : A ≠ univ) : ∃ i, i ∉ A ∧ ∃ j ∈ A, D i j := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨u, hu⟩ : ∃ u, u ∉ A := by
    by_contra! all
    exact hne (eq_univ_iff_forall.mpr all)
  obtain ⟨n, walk⟩ := strong u j
  suffices ∀ (m : ℕ) (a b : V), hasWalk D m a b → a ∉ A → b ∈ A →
      ∃ i, i ∉ A ∧ ∃ k ∈ A, D i k from this n u j walk hu hj
  intro m
  induction m with
  | zero =>
      intro a b hab ha0 hb0
      change a = b at hab
      subst hab
      exact absurd hb0 ha0
  | succ _ ih =>
      intro a b ⟨c, hac, hcb⟩ ha0 hb0
      by_cases hc : c ∈ A
      · exact ⟨a, ha0, c, hc, hac⟩
      · exact ih c b hcb hc hb0

private lemma label_before_card {d : ℕ} (a : Label d) :
    (univ.filter fun i : Label d => step i a).card = d := by
  refine le_antisymm (Contact.before_count a) ?_
  let f : Fin d → Label d := fun k => a - ⟨k.val + 1, by have := k.isLt; omega⟩
  have hle := card_le_card_of_injOn (s := (univ : Finset (Fin d)))
    (t := univ.filter fun i : Label d => step i a) f ?_ ?_
  · simpa using hle
  · intro k _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Contact.ahead]
    have hdiff : a - f k = (⟨k.val + 1, by have := k.isLt; omega⟩ : Label d) := sub_sub_cancel a _
    change 0 < (a - f k).val ∧ (a - f k).val ≤ d
    rw [hdiff]
    exact ⟨by dsimp only; omega, by dsimp only; have := k.isLt; omega⟩
  · intro k₁ _ k₂ _ heq
    have hsub : a - f k₁ = a - f k₂ := congrArg (a - ·) heq
    have h1' : a - f k₁ = (⟨k₁.val + 1, by have := k₁.isLt; omega⟩ : Label d) := sub_sub_cancel a _
    have h2' : a - f k₂ = (⟨k₂.val + 1, by have := k₂.isLt; omega⟩ : Label d) := sub_sub_cancel a _
    rw [h1', h2'] at hsub
    have hval := congrArg Fin.val hsub
    dsimp only at hval
    exact Fin.ext (by omega)

private lemma label_after_card {d : ℕ} (a : Label d) :
    (univ.filter fun j : Label d => step a j).card = d := by
  have hbij : (univ.filter fun j : Label d => step a j).card =
      (univ.filter fun i : Label d => step i a).card := by
    refine card_bij (fun j _ => a - (j - a)) ?_ ?_ ?_
    · intro j hj
      have hst : step a j := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [Contact.ahead] at hst ⊢
      change 0 < (a - (a - (j - a))).val ∧ (a - (a - (j - a))).val ≤ d
      rw [sub_sub_cancel]
      exact hst
    · intro j₁ _ j₂ _ heq
      have h1 : j₁ - a = j₂ - a := by
        have := congrArg (a - ·) heq
        simpa [sub_sub_cancel] using this
      simpa using congrArg (· + a) h1
    · intro i hi
      refine ⟨a + (a - i), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · have hst : step i a := (mem_filter.mp hi).2
        rw [Contact.ahead] at hst ⊢
        change 0 < (a + (a - i) - a).val ∧ (a + (a - i) - a).val ≤ d
        rw [add_sub_cancel_left]
        exact hst
      · rw [add_sub_cancel_left, sub_sub_cancel]
  rw [hbij, label_before_card a]

/-- **Theorem T13:** On a prime, strongly connected, `Skew.First` digraph, a `Pair D 0 x y`
excludes every nonzero nonnegative `Base D w` (`∀ i, w(holes i) ≤ w(outN i)`). -/
theorem Pair.no_nonzero_base_zero [Nonempty V] (P : Pair D 0 x y)
    (prime : Prime D) (strong : StronglyConnected D) (F : Skew.First D)
    {w : V → ℝ} (wn : ∀ i, 0 ≤ w i) (nz : ∃ i, 0 < w i) (base : Base D w) : False := by
  classical
  let S : Finset V := active w
  obtain ⟨w₀, hw₀⟩ := nz
  have sn : S.Nonempty := ⟨w₀, mem_active.mpr hw₀⟩
  have pos : ∀ i ∈ S, 0 < w i := fun i hi => mem_active.mp hi
  have hadv : ∀ i ∈ (univ : Finset V), 0 ≤ advantage D w S i := by
    intro i _
    rw [Contact.active_advantage wn]
    exact sub_nonneg.mpr (base i)
  have hstrict_of_ne : ∀ (k : V) (z : V → ℝ),
      (∀ i, i ≠ k → 0 < (game D 0 *ᵥ z) i) →
      ∀ i, z i + 3 * (∑ j ∈ children D univ i, z j) ≤ ∑ j, z j → i = k := by
    intro k z hgt i hle
    by_contra hne
    have hpos := hgt i hne
    rw [Skew.load] at hpos
    have hout : children D univ i = outN D i := by ext j; simp [mem_outN]
    rw [hout] at hle
    linarith only [hpos, hle]
  -- Case 1: Some outside vertex has no exit into S
  by_cases exits : ∀ i ∈ (univ : Finset V), i ∉ S → (children D S i).Nonempty
  case neg =>
    push Not at exits
    obtain ⟨r₀, _, roff, rno⟩ := exits
    obtain ⟨ε₀, h, hε₀, _, _, _, hpert⟩ := P.perturb_single_neg w₀
    obtain ⟨pz, _, hgt, _⟩ := hpert ε₀ hε₀ le_rfl
    let z := x + ε₀ • h
    let Y := (univ : Finset V).filter fun u => u ∉ S ∧ ¬(children D S u).Nonempty
    have hy_all : ∀ u ∈ Y, ∀ i ∈ S, D i u := by
      intro u hu i si
      obtain ⟨_, uoff, uno⟩ := mem_filter.mp hu
      have hnil : missing D S u = ∅ := by
        by_contra hne
        have hsum_pos := sum_pos (s := missing D S u) (f := w)
          (fun j hj => pos j (mem_missing.mp hj).1) (nonempty_iff_ne_empty.mpr hne)
        have ha := hadv u (mem_univ u)
        rw [advantage, not_nonempty_iff_eq_empty.mp uno, sum_empty] at ha
        linarith only [ha, hsum_pos]
      by_contra hnd
      have hne_iu : i ≠ u := fun e => uoff (e ▸ si)
      have hnu : ¬D u i := fun e => uno ⟨i, mem_children.mpr ⟨si, e⟩⟩
      have hm : i ∈ missing D S u := mem_missing.mpr ⟨si, hne_iu, hnd, hnu⟩
      rw [hnil] at hm
      exact notMem_empty i hm
    have hYne : Y.Nonempty := ⟨r₀, mem_filter.mpr ⟨mem_univ _, roff, not_nonempty_iff_eq_empty.mpr rno⟩⟩
    have hYsub : Y ⊆ children D univ w₀ \ S := fun u hu =>
      mem_sdiff.mpr ⟨mem_children.mpr ⟨mem_univ _, hy_all u hu w₀ (mem_active.mpr hw₀)⟩,
        (mem_filter.mp hu).2.1⟩
    obtain ⟨u, huY, hsmall⟩ := below_of_skewFirst F pz w₀ (mem_active.mpr hw₀) Y hYne hYsub
    have hkeep : ∀ j ∈ (univ : Finset V), D u j → j ∈ Y := by
      intro j _ huj
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · exact fun sj => asym F.free huj (hy_all u huY j sj)
      · rintro ⟨t, ht⟩
        obtain ⟨st, jt⟩ := mem_children.mp ht
        exact isQFree_no_tri le_rfl F.free huj jt (hy_all u huY t st)
    have hch : children D univ u = children D Y u := by
      ext j; simp only [mem_children]
      exact ⟨fun h => ⟨hkeep j h.1 h.2, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    have hle : z u + 3 * (∑ j ∈ children D univ u, z j) ≤ ∑ j, z j := by
      rw [hch]
      exact hsmall.trans (sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun j _ _ => (pz j).le))
    have heq := hstrict_of_ne w₀ z hgt u hle
    exact (mem_filter.mp huY).2.1 (heq.symm ▸ mem_active.mpr hw₀)
  -- Case 2: |S| = 1
  by_cases one : S.card = 1
  · obtain ⟨a, hSa⟩ := card_eq_one.mp one
    have hno_out : ∀ j : V, ¬D a j := by
      intro j haj
      have hne : j ≠ a := fun e => isQFree_irrefl (by decide) F.free a (e ▸ haj)
      have hjoff : j ∉ S := by rw [hSa]; simpa using hne
      obtain ⟨t, ht⟩ := exits j (mem_univ j) hjoff
      obtain ⟨st, hjt⟩ := mem_children.mp ht
      rw [hSa, mem_singleton] at st
      exact asym F.free haj (st ▸ hjt)
    obtain ⟨b, hba⟩ := P.exists_ne a
    obtain ⟨n, walk⟩ := strong a b
    cases n with
    | zero => exact hba.symm walk
    | succ _ =>
        obtain ⟨c, hac, _⟩ := walk
        exact hno_out c hac
  -- Case 3: S is not strongly connected
  by_cases strongS : ∀ T : Finset V, T.Nonempty → T ⊂ S →
      ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ D i j
  case neg =>
    push Not at strongS
    obtain ⟨T, nt, lt, closed⟩ := strongS
    let Y := (univ : Finset V).filter fun i => ¬(children D (S \ T) i).Nonempty
    have hST_ne : (S \ T).Nonempty := by
      obtain ⟨j, hjS, hjT⟩ := exists_of_ssubset lt
      exact ⟨j, mem_sdiff.mpr ⟨hjS, hjT⟩⟩
    have hST_ne_univ : S \ T ≠ univ := by
      intro h
      obtain ⟨t, ht⟩ := nt
      have htST : t ∈ S \ T := h.symm ▸ mem_univ t
      exact (mem_sdiff.mp htST).2 ht
    obtain ⟨k, _, j₀, hj₀ST, hkj₀⟩ := exists_arc_into_of_strong strong hST_ne hST_ne_univ
    have hkY : k ∉ Y := by
      simp only [Y, mem_filter, mem_univ, true_and, not_not]
      exact ⟨j₀, mem_children.mpr ⟨hj₀ST, hkj₀⟩⟩
    obtain ⟨ε₀, h, hε₀, _, _, _, hpert⟩ := P.perturb_single_neg k
    obtain ⟨pz, _, hgt, _⟩ := hpert ε₀ hε₀ le_rfl
    let z := x + ε₀ • h
    have hTY : T ⊆ Y := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rintro ⟨j, hj⟩
      obtain ⟨hjST, hij⟩ := mem_children.mp hj
      exact closed i hi j (mem_sdiff.mp hjST).1 (mem_sdiff.mp hjST).2 hij
    have hcompare : ∀ i ∈ Y, 0 ≤ advantage D w S i ∧ advantage D w S i ≤ advantage D w T i := by
      intro i hi
      have hnil := (mem_filter.mp hi).2
      refine ⟨hadv i (mem_univ i), ?_⟩
      rw [advantage_split lt.1]
      apply add_le_of_nonpos_right
      rw [advantage, not_nonempty_iff_eq_empty.mp hnil, sum_empty]
      exact sub_nonpos.mpr (sum_nonneg fun j hj => (pos j (mem_sdiff.mp (mem_missing.mp hj).1).1).le)
    have hbelowT : Contact.Below D z T Y := by
      intro i hi U nu cut
      exact below_of_skewFirst F pz i (lt.1 hi) U nu (fun j hj => by
        obtain ⟨sj, off⟩ := mem_sdiff.mp (cut hj)
        obtain ⟨_, ij⟩ := mem_children.mp sj
        exact mem_sdiff.mpr ⟨mem_children.mpr ⟨mem_univ _, ij⟩,
          fun hS => closed i hi j hS off ij⟩)
    obtain ⟨u, huY, hueq, _, husmall⟩ := Contact.locate F.free hbelowT nt
      (fun i hi => pos i (lt.1 hi)) hTY (fun i _ => (pz i).le)
      (fun i hi => (hcompare i hi).1.trans (hcompare i hi).2)
    have htie : advantage D w S u = 0 := le_antisymm ((hcompare u huY).2.trans hueq.le) (hcompare u huY).1
    have hreach : ∀ t ∈ S \ T, t = u ∨ D t u := by
      have hadvST : 0 ≤ advantage D w (S \ T) u := by
        rw [advantage_split lt.1] at htie
        linarith only [htie, hueq]
      have hnil := (mem_filter.mp huY).2
      have hmiss_emp : missing D (S \ T) u = ∅ := by
        by_contra hne
        have hsp := sum_pos (s := missing D (S \ T) u) (f := w)
          (fun j hj => pos j (mem_sdiff.mp (mem_missing.mp hj).1).1) (nonempty_iff_ne_empty.mpr hne)
        rw [advantage, not_nonempty_iff_eq_empty.mp hnil, sum_empty] at hadvST
        linarith only [hadvST, hsp]
      intro t ht
      by_contra! hbad
      have hnt : ¬D u t := fun e => hnil ⟨t, mem_children.mpr ⟨ht, e⟩⟩
      have hm : t ∈ missing D (S \ T) u := mem_missing.mpr ⟨ht, hbad.1, hbad.2, hnt⟩
      rw [hmiss_emp] at hm
      exact notMem_empty t hm
    have hkeep : ∀ j ∈ (univ : Finset V), D u j → j ∈ Y := by
      intro j _ huj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rintro ⟨t, ht⟩
      obtain ⟨htST, hjt⟩ := mem_children.mp ht
      rcases hreach t htST with rfl | htu
      · exact asym F.free huj hjt
      · exact isQFree_no_tri le_rfl F.free huj hjt htu
    have hch : children D univ u = children D Y u := by
      ext j; simp only [mem_children]
      exact ⟨fun h => ⟨hkeep j h.1 h.2, h.2⟩, fun h => ⟨mem_univ _, h.2⟩⟩
    have hle : z u + 3 * (∑ j ∈ children D univ u, z j) ≤ ∑ j, z j := by
      rw [hch]
      exact husmall.trans (sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun j _ _ => (pz j).le))
    have heq := hstrict_of_ne k z hgt u hle
    exact hkY (heq ▸ huY)
  -- Case 4: |S| ≥ 2, S strongly connected, every vertex has an exit into S
  have many : 2 ≤ S.card := by have := card_pos.mpr sn; omega
  obtain ⟨d, f, m, B⟩ := Contact.exists_block many F.free strongS pos
    (fun i _ => sub_nonneg.mp (hadv i (mem_univ i)))
  let U : Label d → Finset V := district D univ S f
  have hrows : ∀ i ∈ (univ : Finset V), (children D S i).Nonempty := by
    intro i _
    by_cases si : i ∈ S
    · obtain ⟨j, hj, _⟩ := (B.ends si).last
      exact ⟨j, hj⟩
    · exact exits i (mem_univ i) si
  -- For every positive z, Block.combine produces a witness k_z ∈ U a with Represents and local bound
  have hcell_locate : ∀ (z : V → ℝ), (∀ i, 0 < z i) →
      ∀ a : Label d, ∃ g ∈ U a, Represents D S f a g ∧
        z g + 3 * (∑ j ∈ children D (U a) g, z j) ≤ ∑ j ∈ U a, z j := by
    intro z pz a
    have hchild_a : Contact.Below D z (cell S f a) (U a) := by
      intro i hi W nw cut
      exact below_of_skewFirst F pz i (mem_filter.mp hi).1 W nw (fun j hj => by
        obtain ⟨sj, off⟩ := mem_sdiff.mp (cut hj)
        obtain ⟨yj, ij⟩ := mem_children.mp sj
        obtain ⟨rj, mark⟩ := district_iff.mp yj
        exact mem_sdiff.mpr ⟨mem_children.mpr ⟨rj, ij⟩,
          fun hS => off (mem_filter.mpr ⟨hS, (B.ends hS).unique mark⟩)⟩)
    obtain ⟨g, hg, eq, own, price⟩ := Contact.locate F.free hchild_a (B.onto a)
      (fun i hi => pos i (mem_filter.mp hi).1) (B.included (subset_univ S) a)
      (fun i _ => (pz i).le) (fun i hi => by
        obtain ⟨ri, mark⟩ := district_iff.mp hi
        exact (hadv i ri).trans (B.restrict_advantage F.free (fun j _ => hadv j (mem_univ j)) mark))
    obtain ⟨rg, mark⟩ := district_iff.mp hg
    obtain ⟨_, _, prev⟩ := B.exact_contacts F.free (fun i _ => hadv i (mem_univ i)) mark
      (hadv g rg) eq.le
    exact ⟨g, hg, ⟨prev, own⟩, price⟩
  have hcost : ∀ (g : Label d → V), (∀ a, Represents D S f a (g a)) →
      ∀ v : V, (univ.filter fun a : Label d => D (g a) v ∧ v ∉ U a).card ≤ d := by
    intro g hrep v
    by_contra! hmany
    obtain ⟨a, hall⟩ := B.external_parents F.free (fun i _ => hadv i (mem_univ i))
      (hadv v (mem_univ v)) (hrows v (mem_univ v)) (mem_univ v) hrep
      (fun _ hi => (mem_filter.mp hi).2) hmany
    have hle := (card_le_card (t := univ.filter fun j : Label d => step j a)
      (fun j hj => mem_filter.mpr ⟨mem_univ _, hall j hj⟩)).trans (Contact.before_count a)
    exact hmany.not_ge hle
  -- Every vertex k belongs to some U a, satisfies Represents D S f a k, and obeys the local x-bound
  have hevery : ∀ k : V, ∃ a : Label d, k ∈ U a ∧ Represents D S f a k ∧
      x k + 3 * (∑ j ∈ children D (U a) k, x j) ≤ ∑ j ∈ U a, x j := by
    intro k
    obtain ⟨ε₀, h, hε₀, _, _, _, hpert⟩ := P.perturb_single_neg k
    have hstep : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ a : Label d, k ∈ U a ∧ Represents D S f a k ∧
          (x + ε • h) k + 3 * (∑ j ∈ children D (U a) k, (x + ε • h) j) ≤
            ∑ j ∈ U a, (x + ε • h) j := by
      intro ε hε_pos hε_le
      obtain ⟨pz, _, hgt, _⟩ := hpert ε hε_pos hε_le
      let z := x + ε • h
      choose g hg hrep hsmall using hcell_locate z pz
      obtain ⟨a, hga⟩ := Contact.tally (fun i _ => (pz i).le) (U := U)
        (fun _ => subset_univ _) (fun _ _ ne => district_disjoint ne) hsmall
        (fun v _ => hcost g hrep v)
      have heq : g a = k := hstrict_of_ne k z hgt (g a) hga
      exact ⟨a, heq ▸ hg a, heq ▸ hrep a, heq ▸ hsmall a⟩
    obtain ⟨a₀, hkUa, hrepk, _⟩ := hstep ε₀ hε₀ le_rfl
    refine ⟨a₀, hkUa, hrepk, ?_⟩
    by_contra! hbad
    let Δ := x k + 3 * (∑ j ∈ children D (U a₀) k, x j) - ∑ j ∈ U a₀, x j
    let C := |h k + 3 * (∑ j ∈ children D (U a₀) k, h j) - ∑ j ∈ U a₀, h j| + 1
    have hΔ : 0 < Δ := sub_pos.mpr hbad
    have hC : 0 < C := by linarith only [abs_nonneg (h k + 3 * (∑ j ∈ children D (U a₀) k, h j) - ∑ j ∈ U a₀, h j)]
    let ε := min ε₀ (Δ / (2 * C))
    have hε_pos : 0 < ε := lt_min hε₀ (div_pos hΔ (by linarith only [hC]))
    obtain ⟨a₁, hkU1, _, hle1⟩ := hstep ε hε_pos (min_le_left _ _)
    have ha_eq : a₁ = a₀ := by
      by_contra hne
      exact disjoint_left.mp (district_disjoint hne) hkU1 hkUa
    rw [ha_eq] at hle1
    have hexp : (x + ε • h) k + 3 * (∑ j ∈ children D (U a₀) k, (x + ε • h) j) -
        ∑ j ∈ U a₀, (x + ε • h) j =
        Δ + ε * (h k + 3 * (∑ j ∈ children D (U a₀) k, h j) - ∑ j ∈ U a₀, h j) := by
      simp only [Δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      ring
    have hneg : Δ + ε * (h k + 3 * (∑ j ∈ children D (U a₀) k, h j) - ∑ j ∈ U a₀, h j) ≤ 0 := by
      linarith only [hle1, hexp]
    have hbound : -(ε * C) ≤ ε * (h k + 3 * (∑ j ∈ children D (U a₀) k, h j) - ∑ j ∈ U a₀, h j) := by
      have habs := neg_abs_le (h k + 3 * (∑ j ∈ children D (U a₀) k, h j) - ∑ j ∈ U a₀, h j)
      have hnegC : -C ≤ h k + 3 * (∑ j ∈ children D (U a₀) k, h j) - ∑ j ∈ U a₀, h j := by
        dsimp only [C]
        linarith only [habs]
      have := mul_le_mul_of_nonneg_left hnegC hε_pos.le
      linarith only [this]
    have hεC : ε * C ≤ Δ / 2 := by
      have hle2 : ε ≤ Δ / (2 * C) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hle2 hC.le
      have hsimp : Δ / (2 * C) * C = Δ / 2 := by field_simp [hC.ne']
      linarith only [this, hsimp]
    linarith only [hneg, hbound, hεC, hΔ]
  -- Exact partition of univ by U a
  have hpart_sum : (∑ a : Label d, ∑ j ∈ U a, x j) = 1 := by
    rw [← sum_biUnion (fun a _ b _ h => district_disjoint h)]
    have hunion : univ.biUnion U = univ := by
      ext k
      simp only [mem_biUnion, mem_univ, true_and, iff_true]
      obtain ⟨a, ha, _⟩ := hevery k
      exact ⟨a, ha⟩
    rw [hunion, P.xm]
  -- Exact equality in tally for EVERY choice function g with g a ∈ U a
  have hcost_eq : ∀ (g : Label d → V), (∀ a, g a ∈ U a) →
      ∀ v : V, (univ.filter fun a : Label d => D (g a) v ∧ v ∉ U a).card = d := by
    intro g hg
    have hrep_g : ∀ a, Represents D S f a (g a) := by
      intro a
      obtain ⟨b, hb, hrb, _⟩ := hevery (g a)
      have hab : b = a := by
        by_contra hne
        exact disjoint_left.mp (district_disjoint hne) hb (hg a)
      exact hab ▸ hrb
    have hsmall_g : ∀ a, x (g a) + 3 * (∑ j ∈ children D (U a) (g a), x j) ≤ ∑ j ∈ U a, x j := by
      intro a
      obtain ⟨b, hb, _, hsb⟩ := hevery (g a)
      have hab : b = a := by
        by_contra hne
        exact disjoint_left.mp (district_disjoint hne) hb (hg a)
      exact hab ▸ hsb
    let extra (a : Label d) := (univ : Finset V).filter fun v => D (g a) v ∧ v ∉ U a
    have hrow_ge : ∀ a, (1 : ℝ) ≤ (∑ j ∈ U a, x j) + 3 * ∑ j ∈ extra a, x j := by
      intro a
      have hzero : (game D 0 *ᵥ x) (g a) = 0 := congrFun P.right (g a)
      rw [Skew.load, P.xm] at hzero
      have hsplit : outN D (g a) = children D (U a) (g a) ∪ extra a := by
        ext v; simp only [mem_outN, mem_children, extra, mem_union, mem_filter, mem_univ, true_and]
        by_cases hv : v ∈ U a <;> simp [hv]
      have hdisj : Disjoint (children D (U a) (g a)) (extra a) :=
        disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2.2 (mem_children.mp h1).1
      rw [hsplit, sum_union hdisj] at hzero
      linarith only [hzero, hsmall_g a]
    have hsum_ge : ((3 * d + 1 : ℕ) : ℝ) ≤
        (∑ a : Label d, ∑ j ∈ U a, x j) + 3 * ∑ a : Label d, ∑ j ∈ extra a, x j := by
      have h := sum_le_sum fun a (_ : a ∈ univ) => hrow_ge a
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        sum_add_distrib, ← mul_sum] at h
      exact h
    have hextra_eq : (∑ a : Label d, ∑ v ∈ extra a, x v) =
        ∑ v : V, ((univ.filter fun a : Label d => D (g a) v ∧ v ∉ U a).card : ℝ) * x v := by
      simp only [extra, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hdiff_zero : (∑ v : V, ((d : ℝ) - ((univ.filter fun a : Label d => D (g a) v ∧ v ∉ U a).card : ℝ)) * x v) = 0 := by
      have hnn : ∀ v ∈ (univ : Finset V),
          0 ≤ ((d : ℝ) - ((univ.filter fun a : Label d => D (g a) v ∧ v ∉ U a).card : ℝ)) * x v := by
        intro v _
        refine mul_nonneg ?_ (P.xp v).le
        have := hcost g hrep_g v
        exact sub_nonneg.mpr (by exact_mod_cast this)
      have hle0 : (∑ v : V, ((d : ℝ) - ((univ.filter fun a : Label d => D (g a) v ∧ v ∉ U a).card : ℝ)) * x v) ≤ 0 := by
        simp only [sub_mul, sum_sub_distrib, ← mul_sum, P.xm, mul_one]
        rw [← hextra_eq]
        rw [hpart_sum] at hsum_ge
        push_cast at hsum_ge
        linarith only [hsum_ge]
      exact le_antisymm hle0 (sum_nonneg hnn)
    intro v
    have hterm := (sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast hcost g hrep_g u)) (P.xp u).le)).mp hdiff_zero v (mem_univ v)
    have hsub0 : (d : ℝ) - ((univ.filter fun a : Label d => D (g a) v ∧ v ∉ U a).card : ℝ) = 0 :=
      (mul_eq_zero.mp hterm).resolve_right (P.xp v).ne'
    exact_mod_cast (sub_eq_zero.mp hsub0).symm
  -- Pick a canonical representative g₀ a ∈ cell S f a ⊆ U a
  choose g₀ hg₀_cell using fun a : Label d => B.onto a
  have hg₀U : ∀ a, g₀ a ∈ U a := fun a => B.included (subset_univ S) a (hg₀_cell a)
  -- For every a ≠ b, x₁, x₂ ∈ U a, and v ∈ U b, D x₁ v ↔ D x₂ v
  have hsame_out : ∀ a b : Label d, a ≠ b → ∀ x₁ ∈ U a, ∀ x₂ ∈ U a, ∀ v ∈ U b,
      D x₁ v ↔ D x₂ v := by
    intro a b hab x₁ hx₁ x₂ hx₂ v hv
    let g₁ : Label d → V := fun c => if c = a then x₁ else g₀ c
    let g₂ : Label d → V := fun c => if c = a then x₂ else g₀ c
    have hg₁ : ∀ c, g₁ c ∈ U c := fun c => by
      dsimp only [g₁]
      split_ifs with hc
      · exact hc ▸ hx₁
      · exact hg₀U c
    have hg₂ : ∀ c, g₂ c ∈ U c := fun c => by
      dsimp only [g₂]
      split_ifs with hc
      · exact hc ▸ hx₂
      · exact hg₀U c
    let F₁ := univ.filter fun c : Label d => D (g₁ c) v ∧ v ∉ U c
    let F₂ := univ.filter fun c : Label d => D (g₂ c) v ∧ v ∉ U c
    have hc₁ : F₁.card = d := hcost_eq g₁ hg₁ v
    have hc₂ : F₂.card = d := hcost_eq g₂ hg₂ v
    have hvna : v ∉ U a := disjoint_left.mp (district_disjoint hab.symm) hv
    have hother : ∀ c : Label d, c ≠ a → (c ∈ F₁ ↔ c ∈ F₂) := by
      intro c hc; simp [F₁, F₂, g₁, g₂, hc]
    constructor
    · intro h1
      by_contra h2
      have hsub : F₂ ⊆ F₁ := by
        intro c hc
        by_cases hca : c = a
        · subst hca
          exfalso; exact h2 (by simpa [g₂] using (mem_filter.mp hc).2.1)
        · exact (hother c hca).mpr hc
      have ha1 : a ∈ F₁ := mem_filter.mpr ⟨mem_univ _, by simpa [g₁] using h1, hvna⟩
      have ha2 : a ∉ F₂ := by simp [F₂, g₂, h2]
      have hlt : F₂.card < F₁.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => ha2 (e ▸ ha1)⟩)
      omega
    · intro h2
      by_contra h1
      have hsub : F₁ ⊆ F₂ := by
        intro c hc
        by_cases hca : c = a
        · subst hca
          exfalso; exact h1 (by simpa [g₁] using (mem_filter.mp hc).2.1)
        · exact (hother c hca).mp hc
      have ha2 : a ∈ F₂ := mem_filter.mpr ⟨mem_univ _, by simpa [g₂] using h2, hvna⟩
      have ha1 : a ∉ F₁ := by simp [F₁, g₁, h1]
      have hlt : F₁.card < F₂.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => ha1 (e ▸ ha2)⟩)
      omega
  -- Exact cross-incidence: for every a ≠ b, u ∈ U a, v ∈ U b, D u v ↔ step a b
  have hcross : ∀ a b : Label d, a ≠ b → ∀ u ∈ U a, ∀ v ∈ U b, D u v ↔ step a b := by
    intro a b hab u hu v hv
    obtain ⟨b', hvb', hrep_v, _⟩ := hevery v
    have hbb' : b' = b := by
      by_contra hne
      exact disjoint_left.mp (district_disjoint hne) hvb' hv
    rw [hbb'] at hrep_v
    let P_b := univ.filter fun c : Label d => step c b
    let Q_b := univ.filter fun c : Label d => D (g₀ c) v ∧ v ∉ U c
    have hPQ : P_b ⊆ Q_b := by
      intro c hc
      have hcb : step c b := (mem_filter.mp hc).2
      have hne_cb : c ≠ b := distinct (Interval.free d) hcb
      have hvnc : v ∉ U c := disjoint_left.mp (district_disjoint hne_cb.symm) hv
      have hgcS : g₀ c ∈ S := (mem_filter.mp (hg₀_cell c)).1
      have hfgc : f (g₀ c) = c := (mem_filter.mp (hg₀_cell c)).2
      have hed : D (g₀ c) v := hrep_v.before (g₀ c) hgcS (by rw [hfgc]; exact hcb)
      exact mem_filter.mpr ⟨mem_univ _, hed, hvnc⟩
    have hPcard : P_b.card = d := label_before_card b
    have hQcard : Q_b.card = d := hcost_eq g₀ hg₀U v
    have hPeqQ : P_b = Q_b := Finset.eq_of_subset_of_card_le hPQ (by omega)
    have hvna : v ∉ U a := disjoint_left.mp (district_disjoint hab.symm) hv
    rw [hsame_out a b hab u hu (g₀ a) (hg₀U a) v hv]
    have hmemQ : D (g₀ a) v ↔ a ∈ Q_b := by simp [Q_b, hvna]
    have hmemP : a ∈ P_b ↔ step a b := by simp [P_b]
    rw [hmemQ, ← hPeqQ, hmemP]
  -- Either some U a has size ≥ 2 (proper module, contradicting Prime D), or all |U a| = 1 (tight circulant, forcing x = y)
  by_cases hbig : ∃ a : Label d, 2 ≤ (U a).card
  · obtain ⟨a, ha_big⟩ := hbig
    have ha_lt : (U a).card < Fintype.card V := by
      have hcard_all : ∑ c : Label d, (U c).card = Fintype.card V := by
        rw [← card_biUnion (fun c₁ _ c₂ _ h => district_disjoint h)]
        have hunion : univ.biUnion U = univ := by
          ext k
          simp only [mem_biUnion, mem_univ, true_and, iff_true]
          obtain ⟨c, hc, _⟩ := hevery k
          exact ⟨c, hc⟩
        rw [hunion, card_univ]
      have hne_a : ∃ b : Label d, b ≠ a := by
        have hhd := B.hd
        refine ⟨a + ⟨1, by omega⟩, fun heq => ?_⟩
        have h0 : (⟨1, by omega⟩ : Label d) = 0 := by
          rw [← add_sub_cancel_left a ⟨1, by omega⟩, heq, sub_self]
        have hval := congrArg Fin.val h0
        change 1 = (0 : Label d).val at hval
        rw [Fin.val_zero] at hval
        omega
      obtain ⟨b, hba⟩ := hne_a
      have hb_pos : 0 < (U b).card := card_pos.mpr ⟨g₀ b, hg₀U b⟩
      have hpair : (U a).card + (U b).card ≤ ∑ c : Label d, (U c).card := by
        have := sum_le_sum_of_subset (f := fun c => (U c).card) (subset_univ ({a, b} : Finset (Label d)))
        rwa [sum_pair hba.symm] at this
      omega
    exact prime (U a) ha_big ha_lt (g₀ a) (hg₀U a)
      (fun i hi j hj => by
        obtain ⟨b, hjb, _⟩ := hevery j
        have hab : a ≠ b := fun e => hj (e ▸ hjb)
        rw [hcross a b hab i hi j hjb, hcross a b hab (g₀ a) (hg₀U a) j hjb])
      (fun i hi j hj => by
        obtain ⟨b, hib, _⟩ := hevery i
        have hba : b ≠ a := fun e => hi (e ▸ hib)
        rw [hcross b a hba i hib j hj, hcross b a hba i hib (g₀ a) (hg₀U a)])
  · push Not at hbig
    have hcard_one : ∀ a : Label d, (U a).card = 1 := fun a =>
      le_antisymm (Nat.lt_succ_iff.mp (hbig a)) (card_pos.mpr ⟨g₀ a, hg₀U a⟩)
    have hU_eq : ∀ a : Label d, U a = {g₀ a} := fun a => by
      obtain ⟨v, hv⟩ := card_eq_one.mp (hcard_one a)
      have : g₀ a = v := mem_singleton.mp (hv ▸ hg₀U a)
      rwa [this]
    have hg₀_inj : Function.Injective g₀ := by
      intro a b heq
      by_contra hne
      exact disjoint_left.mp (district_disjoint hne) (hg₀U a) (heq ▸ hg₀U b)
    have hg₀_surj : Function.Surjective g₀ := by
      intro v
      obtain ⟨a, hva, _⟩ := hevery v
      rw [hU_eq a, mem_singleton] at hva
      exact ⟨a, hva.symm⟩
    let e : Label d ≃ V := Equiv.ofBijective g₀ ⟨hg₀_inj, hg₀_surj⟩
    have hcardV : Fintype.card V = 3 * d + 1 := by
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have hedge : ∀ a b : Label d, D (g₀ a) (g₀ b) ↔ step a b := by
      intro a b
      by_cases hab : a = b
      · subst hab
        exact ⟨fun h => (isQFree_irrefl (by decide) F.free _ h).elim,
          fun h => (no_self (Interval.free d) _ h).elim⟩
      · exact hcross a b hab (g₀ a) (hg₀U a) (g₀ b) (hg₀U b)
    have hout_card : ∀ v : V, (outN D v).card = d := by
      intro v
      obtain ⟨a, rfl⟩ := hg₀_surj v
      have hbij : (outN D (g₀ a)).card = (univ.filter fun b : Label d => step a b).card := by
        refine card_bij (fun u _ => e.symm u) ?_ ?_ ?_
        · intro u hu
          have hD : D (g₀ a) u := mem_outN.mp hu
          have hgu : g₀ (e.symm u) = u := e.apply_symm_apply u
          exact mem_filter.mpr ⟨mem_univ _, (hedge a (e.symm u)).mp (hgu.symm ▸ hD)⟩
        · intro u₁ _ u₂ _ heq; exact e.symm.injective heq
        · intro b hb
          exact ⟨g₀ b, mem_outN.mpr ((hedge a b).mpr (mem_filter.mp hb).2), e.symm_apply_apply b⟩
      rw [hbij, label_after_card a]
    have hin_card : ∀ v : V, (inN D v).card = d := by
      intro v
      obtain ⟨a, rfl⟩ := hg₀_surj v
      have hbij : (inN D (g₀ a)).card = (univ.filter fun b : Label d => step b a).card := by
        refine card_bij (fun u _ => e.symm u) ?_ ?_ ?_
        · intro u hu
          have hD : D u (g₀ a) := mem_inN.mp hu
          have hgu : g₀ (e.symm u) = u := e.apply_symm_apply u
          exact mem_filter.mpr ⟨mem_univ _, (hedge (e.symm u) a).mp (hgu.symm ▸ hD)⟩
        · intro u₁ _ u₂ _ heq; exact e.symm.injective heq
        · intro b hb
          exact ⟨g₀ b, mem_inN.mpr ((hedge b a).mpr (mem_filter.mp hb).2), e.symm_apply_apply b⟩
      rw [hbij, label_before_card a]
    let c : V → ℝ := fun _ => (1 : ℝ) / ((3 * d + 1 : ℕ) : ℝ)
    have hpos_den : (0 : ℝ) < ((3 * d + 1 : ℕ) : ℝ) := by positivity
    have hsum_c : ∑ i : V, c i = 1 := by
      simp only [c, sum_const, card_univ, hcardV, nsmul_eq_mul]
      exact mul_one_div_cancel hpos_den.ne'
    have hright_c : game D 0 *ᵥ c = 0 := by
      ext v
      rw [Skew.load, Pi.zero_apply, hsum_c]
      simp only [c, sum_const, hout_card v, nsmul_eq_mul, zero_mul, add_zero, sub_zero]
      rw [show (1 : ℝ) / ((3 * d + 1 : ℕ) : ℝ) + 3 * ((d : ℝ) * (1 / ((3 * d + 1 : ℕ) : ℝ))) =
          ((3 * d + 1 : ℕ) : ℝ) / ((3 * d + 1 : ℕ) : ℝ) by push_cast; ring,
        div_self hpos_den.ne', sub_self]
    have hleft_c : game (revAdj D) 0 *ᵥ c = 0 := by
      ext v
      rw [Skew.load, Pi.zero_apply, hsum_c]
      have hout_rev : outN (revAdj D) v = inN D v := by ext u; simp [mem_outN, mem_inN, revAdj]
      rw [hout_rev]
      simp only [c, sum_const, hin_card v, nsmul_eq_mul, zero_mul, add_zero, sub_zero]
      rw [show (1 : ℝ) / ((3 * d + 1 : ℕ) : ℝ) + 3 * ((d : ℝ) * (1 / ((3 * d + 1 : ℕ) : ℝ))) =
          ((3 * d + 1 : ℕ) : ℝ) / ((3 * d + 1 : ℕ) : ℝ) by push_cast; ring,
        div_self hpos_den.ne', sub_self]
    have hcx : c = x := by
      have := P.unique c hright_c
      rwa [hsum_c, one_smul] at this
    have hcy : c = y := by
      have := P.back c hleft_c
      rwa [hsum_c, one_smul] at this
    exact P.ne (hcx.symm.trans hcy)

/-! ## Part 3: Corollary T14 & Global `OccursAny` Descent to `CriticalAll` -/

/-- Existence of an unbalanced positive law at order `m` for SOME strictly interior `t ∈ (0, 1)`. -/
def OccursAny (m : ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Occurs t m

/-- Strengthened critical obstruction: strictly interior `0 < s < 1`, global open-interval
minimality `least_any`, and all-`r` rigidity `rig_any` across all `r ∈ (0, 1)`. -/
structure CriticalAll (D : V → V → Prop) [DecidableRel D] (s : ℝ) (x y : V → ℝ)
    : Prop extends Critical D s x y where
  pos : 0 < s
  least_any : ∀ r : ℝ, 0 < r → r < 1 → ∀ m < Fintype.card V, ¬Occurs r m
  rig_any : ∀ r : ℝ, 0 < r → r < 1 → RigidBelow r (Fintype.card V)

/-- Every `ShiftFailure 3 n` descends to a strictly interior `CriticalAll G s u v` (`0 < s < 1`)
with global open-interval rigidity `∀ r ∈ (0, 1), RigidBelow r |V|`. -/
theorem necessary_interior {n : ℕ} (bad : ShiftFailure 3 n) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U),
      Fintype.card U ≤ n ∧ ∃ (G : U → U → Prop) (_ : DecidableRel G) (s : ℝ) (u v : U → ℝ),
        CriticalAll G s u v := by
  classical
  obtain ⟨U, _, _, _, le, G, _, F, sat, r, L⟩ := Skew.first bad
  by_cases some : ∃ k < Fintype.card U, OccursAny k
  · obtain ⟨k, hk, occ⟩ := some
    have ex : ∃ m, OccursAny m := ⟨k, occ⟩
    obtain ⟨t, ht0, ht1, U₁, _, _, _, size, G₁, _, hf₁, u₁, law₁⟩ := Nat.find_spec ex
    have sm : Fintype.card U₁ < Fintype.card U :=
      (size.trans_le (Nat.find_min' ex occ)).trans_lt hk
    have least_any : ∀ q : ℝ, 0 < q → q < 1 → ∀ m < Fintype.card U₁, ¬Occurs q m := by
      intro q hq0 hq1 m hm ho
      exact Nat.find_min ex (hm.trans_eq size) ⟨q, hq0, hq1, ho⟩
    have F₁ : Skew.First G₁ := ⟨hf₁, fun m lt => F.least m (lt.trans sm)⟩
    have rig_any : ∀ q : ℝ, 0 < q → q < 1 → RigidBelow q (Fintype.card U₁) :=
      fun q hq0 hq1 => rigid_below hq0 hq1 F₁.least (least_any q hq0 hq1)
    obtain ⟨v₁, P₁, dot₁⟩ := stationary_pair hf₁ ht0 ht1 law₁ (F.least _ sm) (least_any t ht0 ht1)
    have block (q) : ¬Live G₁ q := by
      rintro ⟨inside, z, pz, high⟩
      exact F.least _ sm ⟨U₁, inferInstance, inferInstance, inferInstance, rfl, G₁, inferInstance,
        hf₁, q, inside, z, pz, high⟩
    have C₁ : Critical G₁ t u₁ v₁ :=
      ⟨P₁, tangent_prime F₁ law₁ ⟨ht0.le, ht1.le⟩ (rig_any t ht0 ht1), P₁.strong F₁, F₁,
        fun _ => rig_any t ht0 ht1, .inr ⟨ht0, dot₁, P₁.curvature block dot₁⟩⟩
    exact ⟨U₁, inferInstance, inferInstance, inferInstance, sm.le.trans le, G₁, inferInstance,
      t, u₁, v₁, ⟨C₁, ht0, least_any, rig_any⟩⟩
  · push Not at some
    have least_any : ∀ q : ℝ, 0 < q → q < 1 → ∀ m < Fintype.card U, ¬Occurs q m :=
      fun q hq0 hq1 m hm ho => some m hm ⟨q, hq0, hq1, ho⟩
    have rig_any : ∀ q : ℝ, 0 < q → q < 1 → RigidBelow q (Fintype.card U) :=
      fun q hq0 hq1 => rigid_below hq0 hq1 F.least (least_any q hq0 hq1)
    have mk_crit : ∀ (t : ℝ) (u v : U → ℝ), 0 < t → Witness G t u v →
        CriticalAll G t u v := by
      intro t u v ht0 W
      have P := full_pair F L sat W (fun h => least_any t h W.high)
      have C : Critical G t u v :=
        ⟨P, live_prime F L, P.strong F, F, fun h => rig_any t h W.high,
          .inl ⟨F.crossing L, force F L, F.not_bounded L, r, L⟩⟩
      exact ⟨C, ht0, least_any, rig_any⟩
    by_cases zero : Live G 0
    · obtain ⟨t, u, v, pos_t, pair, a, b, _⟩ := F.singular zero
      have hi : t < 1 := pair.interval.2.lt_of_ne fun e =>
        no_endpoint F zero pair.un pair.um (e ▸ a)
      have W := witness F zero pos_t.le hi pair.un pair.vn pair.um pair.vm a b
      exact ⟨U, inferInstance, inferInstance, inferInstance, le, G, inferInstance, t, u, v,
        mk_crit t u v pos_t W⟩
    · obtain ⟨t, xt, yt, rt, pair_t, at_, bt_, _⟩ := F.singular L
      by_cases ht1 : t < 1
      · have pos_t : 0 < t := lt_of_le_of_lt L.1.1 rt
        have W := witness F L pos_t.le ht1 pair_t.un pair_t.vn pair_t.um pair_t.vm at_ bt_
        exact ⟨U, inferInstance, inferInstance, inferInstance, le, G, inferInstance, t, xt, yt,
          mk_crit t xt yt pos_t W⟩
      · have ht_eq : t = 1 := le_antisymm pair_t.interval.2 (not_lt.mp ht1)
        have hbase_xt : Base G xt := by
          intro j
          have hj : (game G 1 *ᵥ xt) j = 0 := congrFun (ht_eq ▸ at_) j
          rw [Skew.load] at hj
          linarith only [hj, SeymourCuts.mass F.free xt j]
        obtain ⟨j₀, _, hnz⟩ := exists_ne_zero_of_sum_ne_zero (pair_t.um.trans_ne one_ne_zero)
        have hxt_nz : ∃ i, 0 < xt i := ⟨j₀, (pair_t.un j₀).lt_of_ne hnz.symm⟩
        obtain ⟨s₀, u₀, v₀, lo₀, lt₀, un₀, vn₀, um₀, vm₀, a₀, b₀, _⟩ := lower F L zero
        have hs₀_lt1 : s₀ < 1 := lt₀.trans (stop F.free L)
        have W₀ := witness F L lo₀ hs₀_lt1 un₀ vn₀ um₀ vm₀ a₀ b₀
        rcases lo₀.eq_or_lt with hs0 | hs_pos
        · subst hs0
          have P₀ := full_pair F L sat W₀ (fun h => (lt_irrefl (0 : ℝ) h).elim)
          exact (P₀.no_nonzero_base_zero (live_prime F L) (P₀.strong F) F pair_t.un hxt_nz hbase_xt).elim
        · exact ⟨U, inferInstance, inferInstance, inferInstance, le, G, inferInstance, s₀, u₀, v₀,
            mk_crit s₀ u₀ v₀ hs_pos W₀⟩

/-- Open-interval `(0, 1)` inverse symmetry test (eliminating `s = 0`). -/
def InverseTestOpen (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G],
      IsQFree G 3 → ShortReturnComplete G 3 → StronglyConnected G → Prime G →
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, IsUnit (loads G s) →
      let u := (loads G s)⁻¹ *ᵥ (1 : U → ℝ)
      let v := (1 : U → ℝ) ᵥ* (loads G s)⁻¹
      (∀ i, 0 < u i) → (∀ i, 0 < v i) → (∑ i, u i) = 1 → u = v

theorem InverseTestOpen.excludes {n : ℕ} (test : InverseTestOpen n) : ¬ShiftFailure 3 n := by
  intro bad
  obtain ⟨U, _, _, _, le, G, _, t, u, v, C⟩ := necessary_interior bad
  have eq := test U le G C.free C.complete C.strong C.prime t ⟨C.pos, C.upper⟩ C.invertible
  dsimp only at eq
  rw [C.inverse_prices.1, C.inverse_prices.2] at eq
  exact C.ne (eq C.xp C.yp C.xm)

/-! ## Part 4: Theorems T15a, T15b, T16 (`det M_r ≠ 0`), and T17 -/

/-- **Theorem T15a (right):** No boundary probability lies in `ker (game D r)` for any `r ∈ (0, 1)`. -/
theorem CriticalAll.no_interior_boundary_null (C : CriticalAll D s x y)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : V → ℝ}
    (zn : ∀ i, 0 ≤ z i) (zm : ∑ i, z i = 1) (ker : game D r *ᵥ z = 0)
    (miss : ∃ i, z i = 0) : False := by
  by_cases hrs : r = s
  · subst hrs
    have heq := C.unique z ker
    rw [zm, one_smul] at heq
    obtain ⟨i, hi⟩ := miss
    exact (C.xp i).ne' (heq ▸ hi)
  · have hpos := boundary_sign C.free hr0 hr1 (C.least_any r hr0 hr1) zn zm ker miss C.yp
    have hzero : (r - s) * (y ⬝ᵥ (turn D *ᵥ z)) = 0 := by
      have h1 : y ⬝ᵥ (game D s *ᵥ z) = 0 := by rw [Matrix.dotProduct_mulVec, C.left, zero_dotProduct]
      have h2 : y ⬝ᵥ (game D r *ᵥ z) = 0 := by rw [ker, dotProduct_zero]
      have hdiff : game D s - game D r = (r - s) • turn D := by
        simp only [game, sub_smul]
        abel
      have h3 : y ⬝ᵥ ((game D s - game D r) *ᵥ z) = (r - s) * (y ⬝ᵥ (turn D *ᵥ z)) := by
        rw [hdiff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, sub_self] at h3
      exact h3.symm
    have hdot0 : y ⬝ᵥ (turn D *ᵥ z) = 0 := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hrs)
    exact hpos.ne' hdot0

/-- **Theorem T15a (left):** No boundary probability lies in the left kernel of `game D r` for any `r ∈ (0, 1)`. -/
theorem CriticalAll.no_interior_boundary_null_left (C : CriticalAll D s x y)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {z : V → ℝ}
    (zn : ∀ i, 0 ≤ z i) (zm : ∑ i, z i = 1) (ker : z ᵥ* game D r = 0)
    (miss : ∃ i, z i = 0) : False := by
  have ker_rev : game (revAdj D) r *ᵥ z = 0 := null_rev ker
  by_cases hrs : r = s
  · subst hrs
    have heq := C.back z ker_rev
    rw [zm, one_smul] at heq
    obtain ⟨i, hi⟩ := miss
    exact (C.yp i).ne' (heq ▸ hi)
  · have hpos := boundary_sign (isQFree_revAdj C.free) hr0 hr1 (C.least_any r hr0 hr1)
      zn zm ker_rev miss C.xp
    have hzero : (r - s) * (z ⬝ᵥ (turn D *ᵥ x)) = 0 := by
      have h1 : z ⬝ᵥ (game D s *ᵥ x) = 0 := by rw [C.right, dotProduct_zero]
      have h2 : z ⬝ᵥ (game D r *ᵥ x) = 0 := by rw [Matrix.dotProduct_mulVec, ker, zero_dotProduct]
      have hdiff : game D s - game D r = (r - s) • turn D := by
        simp only [game, sub_smul]
        abel
      have h3 : z ⬝ᵥ ((game D s - game D r) *ᵥ x) = (r - s) * (z ⬝ᵥ (turn D *ᵥ x)) := by
        rw [hdiff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, sub_self] at h3
      exact h3.symm
    have hdot0 : z ⬝ᵥ (turn D *ᵥ x) = 0 := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hrs)
    rw [rev_dot, hdot0] at hpos
    exact hpos.false

private lemma cut_balance_ge {t : ℝ} (hf : IsQFree D 3) (hi : t < 1)
    {z : V → ℝ} (nn : ∀ i, 0 ≤ z i) (ge : ∀ i, 0 ≤ (game D t *ᵥ z) i)
    (support : Supports (onSupport D z) (fun j => z j.val) (fun j => z j.val)) (i : V) :
    (∑ j ∈ inN D i, z j) ≤ ∑ j ∈ outN D i, z j := by
  by_contra! gt
  let U := insert i (outN D i)
  let part (T : Finset V) := univ.filter (fun j : active z => j.val ∈ T)
  let X := part U
  let L := part (inN D i)
  let Z := part (holes D i)
  have xi (j : active z) (h : j ∈ X) : j.val = i ∨ D i j :=
    (mem_insert.mp (mem_filter.mp h).2).imp_right mem_outN.mp
  have jl (j : active z) (h : j ∈ L) : D j i := mem_inN.mp (mem_filter.mp h).2
  have dis : Disjoint X L := by
    refine disjoint_left.mpr fun j hj hl => ?_
    rcases xi j hj with eq | e
    · exact isQFree_irrefl (by decide) hf i (eq ▸ jl j hl)
    · exact isQFree_asym (by decide) hf e (jl j hl)
  have no (j) (hj : j ∈ X) (k) (hk : k ∈ L) : ¬onSupport D z j k := by
    rcases xi j hj with eq | e
    · change ¬D j.val k.val
      rw [eq]
      exact isQFree_asym (by decide) hf (jl k hk)
    · exact isQFree_no_tri le_rfl hf (jl k hk) e
  have all (j : active z) : j ∈ X ∨ j ∈ L ∨ j ∈ Z := by
    simp only [X, L, Z, U, part, holes, mem_filter, mem_univ, true_and, mem_insert,
      mem_outN, mem_inN]
    tauto
  have sep : (∑ j ∈ Z, z j.val) < ∑ j ∈ L, z j.val := by
    rw [show (∑ j ∈ Z, z j.val) = _ from active_sum nn (holes D i),
      show (∑ j ∈ L, z j.val) = _ from active_sum nn (inN D i)]
    have hge := ge i
    rw [Skew.load] at hge
    linarith only [hge, gt, SeymourCuts.mass hf z i,
      mul_pos (sub_pos.mpr hi) (sub_pos.mpr gt)]
  apply sep.not_ge
  apply support.opposite (fun j => nn j.val) (X := X) _ all
  refine ⟨dis, no, ?_⟩
  have sub : exits (onSupport D z) X ⊆ Z := by
    intro k hk
    obtain ⟨off, j, hj, e⟩ := mem_exits.mp hk
    exact ((all k).resolve_left off).resolve_left fun h => no j hj k h e
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => nn k.val)) ?_
  change (∑ j ∈ part (holes D i), z j.val) < ∑ j ∈ part U, z j.val
  dsimp only [part, U]
  rw [active_sum nn, active_sum nn,
    sum_insert (by simp [mem_outN, isQFree_irrefl (by decide) hf i])]
  have hge := ge i
  rw [Skew.load] at hge
  linarith only [hge, nn i, SeymourCuts.mass hf z i,
    mul_pos (sub_pos.mpr hi) (sub_pos.mpr gt)]

/-- **Theorem T15b:** No boundary probability satisfies `game D r *ᵥ z ≥ 0` for any `r ∈ [s, 1)`. -/
theorem CriticalAll.no_boundary_superharmonic_above (C : CriticalAll D s x y)
    {r : ℝ} (hsr : s ≤ r) (hr1 : r < 1) {z : V → ℝ}
    (zn : ∀ i, 0 ≤ z i) (zm : ∑ i, z i = 1) (ge : ∀ i, 0 ≤ (game D r *ᵥ z) i)
    (miss : ∃ i, z i = 0) : False := by
  have hr0 : 0 < r := C.pos.trans_le hsr
  obtain ⟨j₀, _, hnz⟩ := exists_ne_zero_of_sum_ne_zero (zm.trans_ne one_ne_zero)
  let _ : Nonempty (active z) := ⟨⟨j₀, mem_active.mpr ((zn j₀).lt_of_ne hnz.symm)⟩⟩
  obtain ⟨i₀, hi₀⟩ := miss
  have hsm : Fintype.card (active z) < Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_lt_univ_of_notMem (show i₀ ∉ active z by simp [hi₀])
  let w : active z → ℝ := fun j => z j.val
  have hw_pos : ∀ j : active z, 0 < w j := fun j => show 0 < z j.val from mem_active.mp j.property
  have hw_sum : ∑ j : active z, w j = 1 := by simpa [zm, w] using active_sum zn univ
  have hw_ge : ∀ j : active z, 0 ≤ (game (onSupport D z) r *ᵥ w) j := fun j =>
    (ge j.val).trans_eq (on_active D r zn j).symm
  obtain ⟨ha, hb⟩ := C.rig_any r hr0 hr1 (active z) hsm (onSupport D z)
    (isQFree_subtype C.free (fun i => i ∈ active z)) w hw_pos hw_ge
  have hJ : Joint (revAdj (onSupport D z)) :=
    ⟨w, fun j => (hw_pos j).le, hw_sum,
      fun j => (congrFun (common_of_balanced ha hb 0) j).le,
      fun j => (congrFun (common_of_balanced ha hb 1) j).le⟩
  have hsupp : Supports (onSupport D z) w w :=
    interior_support (isQFree_subtype C.free (fun i => i ∈ active z)) hJ hr0 hr1 hw_pos hw_sum ha
  have hturn_nn : ∀ i, 0 ≤ (turn D *ᵥ z) i := fun i => by
    rw [turn_load]
    exact sub_nonneg.mpr (cut_balance_ge C.free hr1 zn ge hsupp i)
  have hge_s : ∀ i, 0 ≤ (game D s *ᵥ z) i := by
    intro i
    have hdiff : game D s = game D r + (r - s) • turn D := by
      simp only [game, sub_smul]
      abel
    rw [hdiff, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (ge i) (mul_nonneg (sub_nonneg.mpr hsr) (hturn_nn i))
  have hzero_s : game D s *ᵥ z = 0 := by
    have hdot : y ⬝ᵥ (game D s *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, C.left, zero_dotProduct]
    ext i
    have ht := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (C.yp j).le (hge_s j))).mp hdot i (mem_univ i)
    exact (mul_eq_zero.mp ht).resolve_left (C.yp i).ne'
  exact C.no_interior_boundary_null C.pos C.upper zn zm hzero_s ⟨i₀, hi₀⟩

omit [Fintype V] in
private lemma continuous_loads_entry (i j : V) : Continuous (fun t : ℝ => loads D t i j) := by
  unfold loads game
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  fun_prop

private lemma continuous_loads_det : Continuous (fun t : ℝ => (loads D t).det) := by
  simp only [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => continuous_loads_entry (σ i) i)

private lemma continuous_loads_adj (i j : V) : Continuous (fun t : ℝ => (loads D t).adjugate i j) := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply']
  refine continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
  by_cases h : σ k = j
  · simp only [h, Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne h]; exact continuous_loads_entry (σ k) k

/-- **Theorem T16:** On `CriticalAll D s x y`, the pencil determinant `(game D r).det` is NOT
identically zero (completely eliminating the degenerate flat-mass branch `φ(r) ≡ 1`). -/
theorem CriticalAll.det_pencil_ne_zero [Nonempty V] (C : CriticalAll D s x y) :
    ∃ r : ℝ, (game D r).det ≠ 0 := by
  by_contra! all_sing
  let U := ℝ × (V → ℝ) × (V → ℝ)
  let Scomp : Set U :=
    {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ i, 0 ≤ p.2.1 i) ∧ (∀ i, 0 ≤ p.2.2 i) ∧
      (∑ i, p.2.1 i = 1) ∧ (∑ i, p.2.2 i = 1) ∧
      game D p.1 *ᵥ p.2.1 = 0 ∧ p.2.2 ᵥ* game D p.1 = 0}
  have hScomp_compact : IsCompact Scomp := by
    let B : Set U := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : V → ℝ) 1 ×ˢ Set.Icc (0 : V → ℝ) 1)
    have hbox : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hright : ∀ i : V, Continuous (fun p : U => (game D p.1 *ᵥ p.2.1) i) := fun i => by
      simp only [Skew.load]; fun_prop
    have hleft : ∀ i : V, Continuous (fun p : U => (p.2.2 ᵥ* game D p.1) i) := fun i => by
      dsimp [Matrix.vecMul, dotProduct, game]; fun_prop
    let Cl : Set U :=
      {p | (∑ i, p.2.1 i) = 1} ∩ {p | (∑ i, p.2.2 i) = 1} ∩
      (⋂ i, {p | (game D p.1 *ᵥ p.2.1) i = 0}) ∩
      (⋂ i, {p | (p.2.2 ᵥ* game D p.1) i = 0})
    have hCl : IsClosed Cl :=
      (((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)).inter
        (isClosed_iInter fun i => isClosed_eq (hright i) continuous_const)).inter
        (isClosed_iInter fun i => isClosed_eq (hleft i) continuous_const)
    have heq : Scomp = B ∩ Cl := by
      ext p
      constructor
      · rintro ⟨ht, un, vn, um, vm, hr, hl⟩
        exact ⟨⟨ht, ⟨un, fun i => (single_le_sum (f := p.2.1) (fun j _ => un j) (mem_univ i)).trans_eq um⟩,
          ⟨vn, fun i => (single_le_sum (f := p.2.2) (fun j _ => vn j) (mem_univ i)).trans_eq vm⟩⟩,
          ⟨⟨⟨um, vm⟩, Set.mem_iInter.mpr (fun i => congrFun hr i)⟩,
            Set.mem_iInter.mpr (fun i => congrFun hl i)⟩⟩
      · rintro ⟨⟨ht, ⟨un, _⟩, ⟨vn, _⟩⟩, ⟨⟨⟨um, vm⟩, hr⟩, hl⟩⟩
        rw [Set.mem_iInter] at hr hl
        exact ⟨ht, un, vn, um, vm, funext hr, funext hl⟩
    rw [heq]
    exact hbox.inter_right hCl
  let K : Set ℝ := Prod.fst '' Scomp
  have hK_closed : IsClosed K := (hScomp_compact.image continuous_fst).isClosed
  let J : Set ℝ :=
    {r | 0 < r ∧ r < 1 ∧ ∃ u v : V → ℝ, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
      (∑ i, u i = 1) ∧ (∑ i, v i = 1) ∧ game D r *ᵥ u = 0 ∧ v ᵥ* game D r = 0}
  have hJK : J ⊆ K := by
    rintro r ⟨hr0, hr1, u, v, up, vp, um, vm, hr, hl⟩
    exact ⟨(r, u, v), ⟨⟨hr0.le, hr1.le⟩, fun i => (up i).le, fun i => (vp i).le, um, vm, hr, hl⟩, rfl⟩
  have hK_inter : K ∩ Set.Ioo (0 : ℝ) 1 ⊆ J := by
    rintro r ⟨⟨⟨r', u, v⟩, ⟨_, un, vn, um, vm, hr, hl⟩, hr_eq⟩, hr0, hr1⟩
    dsimp only at hr_eq
    subst hr_eq
    have up : ∀ i, 0 < u i := fun i => (un i).lt_of_ne fun e =>
      C.no_interior_boundary_null hr0 hr1 un um hr ⟨i, e.symm⟩
    have vp : ∀ i, 0 < v i := fun i => (vn i).lt_of_ne fun e =>
      C.no_interior_boundary_null_left hr0 hr1 vn vm hl ⟨i, e.symm⟩
    exact ⟨hr0, hr1, u, v, up, vp, um, vm, hr, hl⟩
  -- J is open
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro r ⟨hr0, hr1, u, v, up, vp, um, vm, hr, hl⟩
    have hne_uv : u ≠ v := by
      intro eq
      subst eq
      have hskew : (3 - 2 * r) • (turn D *ᵥ u) = 0 := by
        rw [← Matrix.smul_mulVec, ← skew_part, Matrix.sub_mulVec, Matrix.mulVec_transpose,
          hr, hl, sub_zero]
      have hturn0 : turn D *ᵥ u = 0 := (smul_eq_zero.mp hskew).resolve_left (by linarith only [hr1])
      have hms_r : game D s *ᵥ u = 0 := by
        simp only [game, Matrix.sub_mulVec, Matrix.smul_mulVec, hturn0, smul_zero, sub_zero] at hr ⊢
        exact hr
      have hms_l : game (revAdj D) s *ᵥ u = 0 := common_of_balanced hr hturn0 s
      have hux : u = x := by have := C.unique u hms_r; rwa [um, one_smul] at this
      have huy : u = y := by have := C.back u hms_l; rwa [um, one_smul] at this
      exact C.ne (hux.symm.trans huy)
    have hsimp_r : Simple D r u :=
      simple_of_boundary (y := 0) up um hr (by simp) fun p pn pm pk hmiss =>
        (C.no_interior_boundary_null hr0 hr1 pn pm pk hmiss).elim
    have hsimp_l : Simple (revAdj D) r v :=
      simple_of_boundary (y := 0) vp vm (null_rev hl) (by simp) fun p pn pm pk hmiss =>
        (C.no_interior_boundary_null_left hr0 hr1 pn pm
          (by rwa [Skew.reverse, Matrix.mulVec_transpose] at pk) hmiss).elim
    have Pr : Pair D r u v :=
      ⟨C.free, C.complete, hr0.le, hr1, up, vp, um, vm, hr, hl, hne_uv, hsimp_r, hsimp_l⟩
    have hdet_r : (loads D r).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((loads D r).isUnit_iff_isUnit_det.mp Pr.invertible)
    have hcont_x : ∀ i : V, ContinuousAt (fun t : ℝ => ((loads D t)⁻¹ *ᵥ (1 : V → ℝ)) i) r := by
      intro i
      have heq : (fun t : ℝ => ((loads D t)⁻¹ *ᵥ (1 : V → ℝ)) i) =
          fun t => ((loads D t).det)⁻¹ * ∑ j : V, (loads D t).adjugate i j := by
        ext t
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.inv_def,
          Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, ← mul_sum]
      rw [heq]
      exact ((continuous_loads_det (D := D)).continuousAt.inv₀ hdet_r).mul
        (continuous_finsetSum _ fun j _ => continuous_loads_adj (D := D) i j).continuousAt
    have hcont_y : ∀ i : V, ContinuousAt (fun t : ℝ => ((1 : V → ℝ) ᵥ* (loads D t)⁻¹) i) r := by
      intro i
      have heq : (fun t : ℝ => ((1 : V → ℝ) ᵥ* (loads D t)⁻¹) i) =
          fun t => ((loads D t).det)⁻¹ * ∑ j : V, (loads D t).adjugate j i := by
        ext t
        simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Matrix.inv_def,
          Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, ← mul_sum]
      rw [heq]
      exact ((continuous_loads_det (D := D)).continuousAt.inv₀ hdet_r).mul
        (continuous_finsetSum _ fun j _ => continuous_loads_adj (D := D) j i).continuousAt
    have hev_lo : ∀ᶠ t in 𝓝 r, 0 < t := Ioi_mem_nhds hr0
    have hev_hi : ∀ᶠ t in 𝓝 r, t < 1 := Iio_mem_nhds hr1
    have hev_det : ∀ᶠ t in 𝓝 r, (loads D t).det ≠ 0 :=
      (continuous_loads_det (D := D)).continuousAt.eventually_ne hdet_r
    have hev_xp : ∀ᶠ t in 𝓝 r, ∀ i, 0 < ((loads D t)⁻¹ *ᵥ (1 : V → ℝ)) i :=
      eventually_all.mpr fun i => (hcont_x i).eventually (Ioi_mem_nhds
        (show 0 < ((loads D r)⁻¹ *ᵥ (1 : V → ℝ)) i by rw [Pr.inverse_prices.1]; exact up i))
    have hev_yp : ∀ᶠ t in 𝓝 r, ∀ i, 0 < ((1 : V → ℝ) ᵥ* (loads D t)⁻¹) i :=
      eventually_all.mpr fun i => (hcont_y i).eventually (Ioi_mem_nhds
        (show 0 < ((1 : V → ℝ) ᵥ* (loads D r)⁻¹) i by rw [Pr.inverse_prices.2]; exact vp i))
    filter_upwards [hev_lo, hev_hi, hev_det, hev_xp, hev_yp] with t ht0 ht1 hdt htx hty
    have hunit : IsUnit (loads D t) := (loads D t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdt)
    let ut := (loads D t)⁻¹ *ᵥ (1 : V → ℝ)
    let vt := (1 : V → ℝ) ᵥ* (loads D t)⁻¹
    have hsolve_r : loads D t *ᵥ ut = 1 := by
      dsimp only [ut]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdt), Matrix.one_mulVec]
    have hsolve_l : vt ᵥ* loads D t = 1 := by
      dsimp only [vt]
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdt), Matrix.vecMul_one]
    obtain ⟨z, hznz, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (all_sing t)
    have hloads_z : loads D t *ᵥ z = (∑ i, z i) • (1 : V → ℝ) := by
      rw [loads_apply, hz0, zero_add]
    have hz_eq : z = (∑ i, z i) • ut := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
      rw [hloads_z, Matrix.mulVec_smul, hsolve_r]
    have hsum_z_ne : (∑ i, z i) ≠ 0 := by
      intro h0; exact hznz (by rw [hz_eq, h0, zero_smul])
    have hut_sum : ∑ i, ut i = 1 := by
      have h1 : ∑ i, z i = (∑ i, z i) * ∑ i, ut i := by
        conv_lhs => rw [hz_eq]
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact mul_left_cancel₀ hsum_z_ne (by linarith only [h1])
    have hvt_sum : ∑ i, vt i = 1 := by
      have h1 : ∑ i, vt i = vt ⬝ᵥ (1 : V → ℝ) := by simp [dotProduct]
      have h2 : ∑ i, ut i = (1 : V → ℝ) ⬝ᵥ ut := by simp [dotProduct]
      rw [h1, ← hut_sum, h2]
      dsimp only [vt, ut]
      rw [Matrix.dotProduct_mulVec]
    have hut_ker : game D t *ᵥ ut = 0 := by
      have ha := loads_apply D t ut
      rw [hsolve_r, hut_sum, one_smul] at ha
      ext i
      have hi := congrFun ha i
      simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply] at hi ⊢
      linarith only [hi]
    have hvt_ker : vt ᵥ* game D t = 0 := by
      have ha : vt ᵥ* loads D t = vt ᵥ* game D t + (∑ i, vt i) • (1 : V → ℝ) := by
        rw [loads, Matrix.vecMul_add]
        ext i
        simp [Matrix.vecMul, dotProduct]
      rw [hsolve_l, hvt_sum, one_smul] at ha
      ext i
      have hi := congrFun ha i
      simp only [Pi.add_apply, Pi.one_apply, Pi.zero_apply] at hi ⊢
      linarith only [hi]
    exact ⟨ht0, ht1, ut, vt, htx, hty, hut_sum, hvt_sum, hut_ker, hvt_ker⟩
  -- Connectedness of (0, 1): Ioo 0 1 ⊆ J
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ J :=
    isPreconnected_Ioo.subset_of_closure_inter_subset hJ_open
      ⟨s, ⟨C.pos, C.upper⟩, C.pos, C.upper, x, y, C.xp, C.yp, C.xm, C.ym, C.right, C.left⟩
      (fun _ ⟨hcl, hr⟩ => hK_inter ⟨closure_minimal hJK hK_closed hcl, hr⟩)
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ K := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact closure_minimal (hIoo_sub.trans hJK) hK_closed
  -- Extract endpoint limits at 1 and 0
  obtain ⟨⟨r₁, x₁, _⟩, ⟨_, x₁n, _, x₁m, _, hx₁_ker, _⟩, hx₁_eq⟩ :=
    hIcc_sub (Set.right_mem_Icc.mpr zero_le_one)
  dsimp only at x₁n x₁m hx₁_ker hx₁_eq
  subst hx₁_eq
  obtain ⟨⟨r₀, x₀, y₀⟩, ⟨_, x₀n, y₀n, x₀m, y₀m, hx₀_ker, hy₀_ker⟩, hx₀_eq⟩ :=
    hIcc_sub (Set.left_mem_Icc.mpr zero_le_one)
  dsimp only at x₀n y₀n x₀m y₀m hx₀_ker hy₀_ker hx₀_eq
  subst hx₀_eq
  have hx₀p : ∀ i, 0 < x₀ i := full_zero x₀n x₀m hx₀_ker
  have hy₀p : ∀ i, 0 < y₀ i := full_zero y₀n y₀m (null_rev hy₀_ker)
  have hne₀ : x₀ ≠ y₀ := by
    intro eq
    subst eq
    have hskew : (3 : ℝ) • (turn D *ᵥ x₀) = 0 := by
      have h := congrArg (fun M : Matrix V V ℝ => M *ᵥ x₀) (skew_part D 0)
      change (game D 0 - (game D 0)ᵀ) *ᵥ x₀ = ((3 - 2 * 0) • turn D) *ᵥ x₀ at h
      rw [Matrix.sub_mulVec, Matrix.mulVec_transpose, hx₀_ker, hy₀_ker, sub_self,
        Matrix.smul_mulVec, mul_zero, sub_zero] at h
      exact h.symm
    have hturn0 : turn D *ᵥ x₀ = 0 := (smul_eq_zero.mp hskew).resolve_left (by norm_num)
    have hms_r : game D s *ᵥ x₀ = 0 := by
      simp only [game, Matrix.sub_mulVec, Matrix.smul_mulVec, hturn0, smul_zero, sub_zero] at hx₀_ker ⊢
      exact hx₀_ker
    have hms_l : game (revAdj D) s *ᵥ x₀ = 0 := common_of_balanced hx₀_ker hturn0 s
    have hux : x₀ = x := by have := C.unique x₀ hms_r; rwa [x₀m, one_smul] at this
    have huy : x₀ = y := by have := C.back x₀ hms_l; rwa [x₀m, one_smul] at this
    exact C.ne (hux.symm.trans huy)
  have hsimp₀_r : Simple D 0 x₀ :=
    simple_of_boundary (y := 0) hx₀p x₀m hx₀_ker (by simp) fun p pn pm pk ⟨i, hi⟩ =>
      ((full_zero pn pm pk i).ne' hi).elim
  have hsimp₀_l : Simple (revAdj D) 0 y₀ :=
    simple_of_boundary (y := 0) hy₀p y₀m (null_rev hy₀_ker) (by simp) fun p pn pm pk ⟨i, hi⟩ =>
      ((full_zero pn pm pk i).ne' hi).elim
  have P₀ : Pair D 0 x₀ y₀ :=
    ⟨C.free, C.complete, le_rfl, zero_lt_one, hx₀p, hy₀p, x₀m, y₀m, hx₀_ker, hy₀_ker,
      hne₀, hsimp₀_r, hsimp₀_l⟩
  have hbase₁ : Base D x₁ := by
    intro j
    have hj : (game D 1 *ᵥ x₁) j = 0 := congrFun hx₁_ker j
    rw [Skew.load] at hj
    linarith only [hj, SeymourCuts.mass C.free x₁ j]
  obtain ⟨j₁, _, hnz₁⟩ := exists_ne_zero_of_sum_ne_zero (x₁m.trans_ne one_ne_zero)
  exact P₀.no_nonzero_base_zero C.prime C.strong C.first x₁n
    ⟨j₁, (x₁n j₁).lt_of_ne hnz₁.symm⟩ hbase₁

/-- **Theorem T17:** No positive vector on a single-vertex deletion `D - a` is superharmonic at `s`. -/
theorem CriticalAll.no_vertex_deletion_superharmonic (C : CriticalAll D s x y) (a : V)
    {w : {i : V // i ≠ a} → ℝ} (wp : ∀ i, 0 < w i)
    (ge : ∀ i, 0 ≤ (game (fun u v : {i : V // i ≠ a} => D u.val v.val) s *ᵥ w) i) : False := by
  obtain ⟨b, hba⟩ := C.toCritical.toPair.exists_ne a
  let _ : Nonempty {i : V // i ≠ a} := ⟨⟨b, hba⟩⟩
  have hsm : Fintype.card {i : V // i ≠ a} < Fintype.card V := by
    have hcard : Fintype.card {i : V // i ≠ a} = (univ.erase a).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [mem_erase])
    rw [hcard, card_erase_of_mem (mem_univ a), card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  obtain ⟨hflat, _⟩ := C.rig_any s C.pos C.upper {i : V // i ≠ a} hsm
    (fun u v => D u.val v.val) (isQFree_subtype C.free (fun i => i ≠ a)) w wp ge
  let z : V → ℝ := fun i => if h : i ≠ a then w ⟨i, h⟩ else 0
  have hz_sum : ∑ i : V, z i = ∑ j : {i : V // i ≠ a}, w j := by
    have hrhs : (∑ j : {i : V // i ≠ a}, w j) = ∑ j : {i : V // i ≠ a}, z j.val :=
      sum_congr rfl fun j _ => by simp [z, j.property]
    rw [hrhs, ← sum_subtype (p := fun i => i ≠ a) (univ.erase a) (fun i => by simp [mem_erase]) z,
      ← add_sum_erase univ z (mem_univ a), show z a = 0 by simp [z], zero_add]
  have hz_zero_ne : ∀ i : V, i ≠ a → (game D s *ᵥ z) i = 0 := by
    intro i hi
    have hrow : (game (fun u v : {j : V // j ≠ a} => D u.val v.val) s *ᵥ w) ⟨i, hi⟩ = 0 :=
      congrFun hflat ⟨i, hi⟩
    rw [Skew.load] at hrow ⊢
    have hout' : (∑ j ∈ outN D i, z j) =
        ∑ j ∈ outN (fun u v : {k : V // k ≠ a} => D u.val v.val) ⟨i, hi⟩, w j := by
      rw [outN, outN, sum_filter, sum_filter]
      dsimp only
      have hrhs : (∑ j : {k : V // k ≠ a}, if D i j.val then w j else 0) =
          ∑ j : {k : V // k ≠ a}, (fun v => if D i v then z v else 0) j.val :=
        sum_congr rfl fun j _ => by simp [z, j.property]
      rw [hrhs, ← sum_subtype (p := fun k => k ≠ a) (univ.erase a) (fun j => by simp [mem_erase])
          (fun v => if D i v then z v else 0),
        ← add_sum_erase univ (fun j => if D i j then z j else 0) (mem_univ a),
        show (if D i a then z a else 0) = 0 by simp [z], zero_add]
    have hin' : (∑ j ∈ inN D i, z j) =
        ∑ j ∈ inN (fun u v : {k : V // k ≠ a} => D u.val v.val) ⟨i, hi⟩, w j := by
      rw [inN, inN, sum_filter, sum_filter]
      dsimp only
      have hrhs : (∑ j : {k : V // k ≠ a}, if D j.val i then w j else 0) =
          ∑ j : {k : V // k ≠ a}, (fun v => if D v i then z v else 0) j.val :=
        sum_congr rfl fun j _ => by simp [z, j.property]
      rw [hrhs, ← sum_subtype (p := fun k => k ≠ a) (univ.erase a) (fun j => by simp [mem_erase])
          (fun v => if D v i then z v else 0),
        ← add_sum_erase univ (fun j => if D j i then z j else 0) (mem_univ a),
        show (if D a i then z a else 0) = 0 by simp [z], zero_add]
    have hzi : z i = w ⟨i, hi⟩ := by simp [z, hi]
    rw [hzi, hout', hin', hz_sum]
    exact hrow
  have hz_zero_a : (game D s *ᵥ z) a = 0 := by
    have hdot : y ⬝ᵥ (game D s *ᵥ z) = 0 := by
      rw [Matrix.dotProduct_mulVec, C.left, zero_dotProduct]
    unfold dotProduct at hdot
    rw [← add_sum_erase univ (fun i => y i * (game D s *ᵥ z) i) (mem_univ a)] at hdot
    have hrest : (∑ i ∈ univ.erase a, y i * (game D s *ᵥ z) i) = 0 :=
      sum_eq_zero fun i hi => by rw [hz_zero_ne i (mem_erase.mp hi).1, mul_zero]
    rw [hrest, add_zero] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (C.yp a).ne'
  have hz_ker : game D s *ᵥ z = 0 := funext fun i => by
    by_cases hi : i = a
    · exact hi ▸ hz_zero_a
    · exact hz_zero_ne i hi
  have hsum_pos : 0 < ∑ i, z i := by
    rw [hz_sum]
    exact sum_pos (fun j _ => wp j) univ_nonempty
  have hzeq := C.unique z hz_ker
  have hza : z a = 0 := by simp [z]
  have hcontra : (∑ i, z i) * x a = 0 := by
    have := congrFun hzeq a
    rw [Pi.smul_apply, smul_eq_mul, hza] at this
    exact this.symm
  exact (mul_pos hsum_pos (C.xp a)).ne' hcontra

end
end LeanCH.DirectCapstone.Tangent

namespace LeanCH.DirectCapstone

/-- Full literal `CH(3)` follows from inverse symmetry on the open interval `(0, 1)` alone. -/
theorem literal_CH3_of_inverse_symmetry_open {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Tangent.InverseTestOpen n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_path_payment hn hr hloop hmin hnr
  intro m hm le D _ F _
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have below : Tangent.InverseTestOpen m := fun U _ _ _ small => test U (small.trans le)
  obtain ⟨w, pos, strict⟩ := F.strict
  exact (below.excludes (by simpa using UnitLoads.shiftFailure F.free w pos strict)).elim

end LeanCH.DirectCapstone
