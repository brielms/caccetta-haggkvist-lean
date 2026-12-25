import LeanCH.DATG.HalfCircleBreachAndWinding

/-!
# DATG Capstone — Module 35: Compressed Universal Host Depth, Fixed-Depth Obstruction, & Restricted Criterion (`V49` §§4–5)

This module completes the `V49` formalization by proving:
1. **Cole–Vishkin Local Thinning & Compressed Universal Host Embedding (`V49` §§4.1–4.2, Eq. 17):**
   - `coleVishkinStep`, `coleVishkinRounds` ($t(N) = O(1 + \log^* N)$), `compressedHostRadius`,
     and `compressedHostDepth` $K(q, N) = 2\min\{(N+3)q,\; 3(q+1)(t(N)+10)+2q+1\}$.
   - `qfree_hom_hostTower_compressed`: Every $q$-free oriented digraph $F$ on `Fin N` ($q \ge 2$)
     admits a homomorphism $F \to \mathrm{hostTower}(q, K(q, N))$, reducing the universal host
     embedding depth from linear $2(N+3)q$ to $O(q(1 + \log^* N))$.
2. **Fixed-Depth Non-Embeddability Obstruction (`V49` §4.3):**
   - `properColorTower` $B_0(t) = t,\; B_{j+1}(t) = 2^{B_j(t)}$ and `lineDigraph_properColor_pullback`.
   - `fixed_depth_non_embeddability`: For every $q \ge 3$ and $a \ge 2$, with $r = \lceil q/2 \rceil$,
     the explicit strongly connected $q$-free $r$-subdivided step-$1\dots(a-1)$ circle of order
     $(3(a-1)+1)(1+(a-1)(r-1))$ forces $a \le B_{\lceil k/r \rceil}(5)$ whenever $F \to G_k$,
     matching the $O(q(1 + \log^* N))$ universal depth rate up to constants.
3. **Restricted Word-Bound Equivalence at Compressed Depth (`V49` §5, Eq. 18):**
   - `restricted_wordBound_compressed_equiv_literalAllQCH`: For $q \ge 3$, `LiteralAllQCH q` holds
     iff $Z_m(A, t)(1+t)^{q(m+1)} \le 1$ holds on every strongly connected induced antichain $A$ of
     $\mathrm{hostTower}(q, K(q, N))$ ($1 \le h \le N$) with $(-1)^{h+1}\det A > 0$, pairwise
     incomparable rows and columns, positive $A x = A^\top y = \mathbf{1}$, and (for every $k$-walk
     coloring $c$) a nonzero $(q-1)$-prefix alternating rectangle obeying the Eq. (14) hitting-set
     bounds with $\delta = 1/(2q+1)$ for both $z = x$ and $z = y$; any literal counterexample of
     order $n$ produces an explicit violation $> 2$ at $N = n(q+1)$.
-/

namespace DATG.Capstone

open scoped BigOperators Matrix

/-! ### Part 1 — Cole–Vishkin Local Thinning & Compressed Universal Host Depth (`V49` §§4.1–4.2) -/

/-- One Cole–Vishkin palette-reduction step `M ↦ 2 * ⌈log₂ M⌉` (`V49` §4.1). -/
def coleVishkinStep (M : ℕ) : ℕ := 2 * Nat.clog 2 M

private lemma two_mul_le_two_pow_sub_one {k : ℕ} (hk : 4 ≤ k) : 2 * k ≤ 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk4 : k = 3
      · subst hk4; norm_num
      · have hge : 4 ≤ k := by omega
        have hih := ih hge
        have hpos : 2 ≤ 2 ^ (k - 1) := by
          have : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        simp only [Nat.add_sub_cancel]; omega

/-- For every `M ≥ 7`, `2 * ⌈log₂ M⌉ < M`, guaranteeing termination of `coleVishkinRounds`! -/
theorem coleVishkinStep_lt {M : ℕ} (hM : 7 ≤ M) : coleVishkinStep M < M := by
  unfold coleVishkinStep
  set k := Nat.clog 2 M
  by_cases hM8 : M ≤ 8
  · have hk3 : k ≤ 3 := Nat.clog_le_iff_le_pow (by norm_num) |>.mpr (by omega)
    omega
  · by_cases hM16 : M ≤ 16
    · have hk4 : k ≤ 4 := Nat.clog_le_iff_le_pow (by norm_num) |>.mpr (by omega)
      omega
    · have hk5 : 5 ≤ k := by
        by_contra hlt
        have hle4 : k ≤ 4 := by omega
        have hpow := (Nat.clog_le_iff_le_pow (by norm_num)).mp hle4
        omega
      have hgt : 2 ^ (k - 1) < M := by
        by_contra hle; push Not at hle
        have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
        omega
      have h2k := two_mul_le_two_pow_sub_one (by omega : 4 ≤ k)
      omega

/-- Number of Cole–Vishkin reductions `t(N)` starting at `N` until the palette is `≤ 6` (`V49` §4.1). -/
def coleVishkinRounds (M : ℕ) : ℕ :=
  if h : M ≤ 6 then 0 else 1 + coleVishkinRounds (coleVishkinStep M)
termination_by M
decreasing_by
  exact coleVishkinStep_lt (by omega)

/-- Iterated Cole–Vishkin palette size after `r` rounds. -/
def coleVishkinIter : ℕ → ℕ → ℕ
  | 0, M => M
  | r + 1, M => coleVishkinIter r (coleVishkinStep M)

lemma coleVishkinIter_rounds_le_six (M : ℕ) : coleVishkinIter (coleVishkinRounds M) M ≤ 6 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
      rw [coleVishkinRounds]
      split_ifs with hle
      · simpa [coleVishkinIter] using hle
      · rw [show 1 + coleVishkinRounds (coleVishkinStep M) = coleVishkinRounds (coleVishkinStep M) + 1 by omega]
        have hlt : coleVishkinStep M < M := coleVishkinStep_lt (by omega)
        have hshift : ∀ r n, coleVishkinIter (r + 1) n = coleVishkinIter r (coleVishkinStep n) := fun _ _ => rfl
        rw [hshift]
        exact ih (coleVishkinStep M) hlt

/-- Local thinning radius `R_* = 3(q + 1)(t(N) + 10) + 2q + 1` (`V49` §4.1, Eq. 17). -/
def compressedHostRadius (q N : ℕ) : ℕ :=
  3 * (q + 1) * (coleVishkinRounds N + 10) + 2 * q + 1

/-- Compressed universal host depth `K(q, N) = 2 min{(N + 3)q, R_*}` (`V49` §4.1, Eq. 17). -/
def compressedHostDepth (q N : ℕ) : ℕ :=
  2 * min ((N + 3) * q) (compressedHostRadius q N)

/-- A bi-infinite word `w : ℤ → Fin N` is `q`-distinct if labels at positive distance `≤ q` differ. -/
def IsQDistinctWord (q N : ℕ) (w : ℤ → Fin N) : Prop :=
  ∀ i j : ℤ, i < j → j - i ≤ (q : ℤ) → w i ≠ w j

/-- Extending any finite `q`-distinct word of length `L + 1` (`N ≥ q + 1`) to a bi-infinite
    `q`-distinct word `ℤ → Fin N` (`V49` §4.2). -/
private lemma extend_finite_qdistinct_word {q N L : ℕ} (hN : q + 1 ≤ N)
    (u : Fin (L + 1) → Fin N)
    (hu : ∀ i j : Fin (L + 1), i.val < j.val → j.val - i.val ≤ q → u i ≠ u j) :
    ∃ w : ℤ → Fin N, IsQDistinctWord q N w ∧ ∀ i : Fin (L + 1), w (i.val : ℤ) = u i := by
  -- Helper: given any `S : Finset (Fin N)` of size `≤ q`, pick an element outside `S`.
  have hpick : ∀ S : Finset (Fin N), S.card ≤ q → ∃ x : Fin N, x ∉ S := fun S hS => by
    have hlt : S.card < (Finset.univ : Finset (Fin N)).card := by simp; omega
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x, hx⟩
  -- Extend right on `ℕ`: `fR k` for `k ≥ 0` agrees with `u` on `k ≤ L`.
  have hexR : ∃ fR : ℕ → Fin N,
      (∀ i : Fin (L + 1), fR i.val = u i) ∧
      (∀ i j : ℕ, i < j → j - i ≤ q → fR i ≠ fR j) := by
    let fR : ℕ → Fin N := WellFounded.fix Nat.lt_wfRel.wf fun k prev =>
      if hk : k ≤ L then u ⟨k, Nat.lt_succ_of_le hk⟩
      else
        let forb : Finset (Fin N) :=
          ((Finset.range q).filter (fun d => d < k)).attach.image fun d =>
            prev (k - 1 - d.1) (show k - 1 - d.1 < k by
              have hd := (Finset.mem_filter.mp d.2).2
              omega)
        have hcard : forb.card ≤ q := by
          calc forb.card ≤ ((Finset.range q).filter (fun d => d < k)).attach.card := Finset.card_image_le
            _ = ((Finset.range q).filter (fun d => d < k)).card := Finset.card_attach
            _ ≤ (Finset.range q).card := Finset.card_filter_le _ _
            _ = q := Finset.card_range q
        (hpick forb hcard).choose
    have hfR_eq : ∀ k, fR k =
        if hk : k ≤ L then u ⟨k, Nat.lt_succ_of_le hk⟩
        else
          let forb : Finset (Fin N) :=
            ((Finset.range q).filter (fun d => d < k)).attach.image fun d =>
              fR (k - 1 - d.1)
          have hcard : forb.card ≤ q := by
            calc forb.card ≤ ((Finset.range q).filter (fun d => d < k)).attach.card := Finset.card_image_le
              _ = ((Finset.range q).filter (fun d => d < k)).card := Finset.card_attach
              _ ≤ (Finset.range q).card := Finset.card_filter_le _ _
              _ = q := Finset.card_range q
          (hpick forb hcard).choose := fun k => by
      dsimp only [fR]
      rw [WellFounded.fix_eq]
    refine ⟨fR, fun i => by rw [hfR_eq]; simp [Nat.le_of_lt_succ i.isLt], fun i j hij hle => ?_⟩
    by_cases hjL : j ≤ L
    · have hiL : i ≤ L := by omega
      rw [hfR_eq i, hfR_eq j, dite_eq_left hiL, dite_eq_left hjL]
      exact hu ⟨i, by omega⟩ ⟨j, by omega⟩ hij hle
    · rw [hfR_eq j, dite_eq_right hjL]
      set forb : Finset (Fin N) :=
        ((Finset.range q).filter (fun d => d < j)).attach.image fun d => fR (j - 1 - d.1)
      have hcard : forb.card ≤ q := by
        calc forb.card ≤ ((Finset.range q).filter (fun d => d < j)).attach.card := Finset.card_image_le
          _ = ((Finset.range q).filter (fun d => d < j)).card := Finset.card_attach
          _ ≤ (Finset.range q).card := Finset.card_filter_le _ _
          _ = q := Finset.card_range q
      have hnot : (hpick forb hcard).choose ∉ forb := (hpick forb hcard).choose_spec
      intro heq
      apply hnot
      refine Finset.mem_image.mpr ⟨⟨j - 1 - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      have hidx : j - 1 - (j - 1 - i) = i := by omega
      rw [hidx, heq]
  obtain ⟨fR, hfR_u, hfR_dist⟩ := hexR
  -- Extend left on `ℕ` (`m ≥ 1` represents `-m : ℤ`, using `fR` for nonnegative sites):
  let fL : ℕ → Fin N := WellFounded.fix Nat.lt_wfRel.wf fun m prev =>
    if hm0 : m = 0 then fR 0
    else
      -- Forbidden: values at sites `-(m - 1), ..., -(m - q)` (which are `< m` on the left or `≥ 0` in `fR`)!
      let forb : Finset (Fin N) :=
        (Finset.range q).attach.image fun d =>
          if hd : d.1 + 1 < m then prev (m - 1 - d.1) (show m - 1 - d.1 < m by omega)
          else fR (d.1 + 1 - m)
      have hcard : forb.card ≤ q := by
        calc forb.card ≤ (Finset.range q).attach.card := Finset.card_image_le
          _ = (Finset.range q).card := Finset.card_attach
          _ = q := Finset.card_range q
      (hpick forb hcard).choose
  have hfL_eq : ∀ m, fL m =
      if hm0 : m = 0 then fR 0
      else
        let forb : Finset (Fin N) :=
          (Finset.range q).attach.image fun d =>
            if hd : d.1 + 1 < m then fL (m - 1 - d.1) else fR (d.1 + 1 - m)
        have hcard : forb.card ≤ q := by
          calc forb.card ≤ (Finset.range q).attach.card := Finset.card_image_le
            _ = (Finset.range q).card := Finset.card_attach
            _ = q := Finset.card_range q
        (hpick forb hcard).choose := fun m => by
    dsimp only [fL]; rw [WellFounded.fix_eq]
  let w : ℤ → Fin N := fun z => if 0 ≤ z then fR z.toNat else fL (-z).toNat
  refine ⟨w, ?_, fun i => by dsimp [w]; simp [hfR_u i]⟩
  intro i j hij hle
  by_cases hi : 0 ≤ i
  · have hj : 0 ≤ j := by omega
    dsimp [w]; rw [ite_eq_left hi, ite_eq_left hj]
    exact hfR_dist i.toNat j.toNat (by omega) (by omega)
  · -- `i < 0`, let `m = (-i).toNat ≥ 1`!
    set m : ℕ := (-i).toNat
    have hm_pos : 0 < m := by omega
    have hm_ne : m ≠ 0 := by omega
    have hi_eq : w i = fL m := by dsimp [w]; rw [ite_eq_right hi]
    rw [hi_eq, hfL_eq m, dite_eq_right hm_ne]
    set forb : Finset (Fin N) :=
      (Finset.range q).attach.image fun d =>
        if hd : d.1 + 1 < m then fL (m - 1 - d.1) else fR (d.1 + 1 - m)
    have hcard : forb.card ≤ q := by
      calc forb.card ≤ (Finset.range q).attach.card := Finset.card_image_le
        _ = (Finset.range q).card := Finset.card_attach
        _ = q := Finset.card_range q
    have hnot : (hpick forb hcard).choose ∉ forb := (hpick forb hcard).choose_spec
    intro heq
    apply hnot
    set d0 : ℕ := (j - i - 1).toNat
    have hd0_lt : d0 < q := by omega
    refine Finset.mem_image.mpr ⟨⟨d0, Finset.mem_range.mpr hd0_lt⟩, Finset.mem_attach _ _, ?_⟩
    dsimp only at heq
    rw [heq]
    dsimp [w]
    by_cases hj : 0 ≤ j
    · have hnotlt : ¬(d0 + 1 < m) := by omega
      rw [ite_eq_right hnotlt, ite_eq_left hj]
      congr 1; omega
    · have hltm : d0 + 1 < m := by omega
      rw [ite_eq_left hltm, ite_eq_right hj]
      congr 1; omega

/-- Spaced bi-infinite selection `sel : ℤ → Bool` with all consecutive distances in `[r, 2r - 1]`
    (`V49` §4.2): minimum separation `r`, and every window of `2r - 1` integers contains a mark. -/
def IsSpacedSelection (r : ℕ) (sel : ℤ → Bool) : Prop :=
  (∀ i j : ℤ, i < j → sel i = true → sel j = true → (r : ℤ) ≤ j - i) ∧
  (∀ z : ℤ, ∃ j : ℤ, z ≤ j ∧ j < z + (2 * r - 1 : ℤ) ∧ sel j = true)

/-- Locality of a bi-infinite site operator `Φ : (ℤ → Fin N) → ℤ → α` within radius `ρ`. -/
def IsLocalOp {N : ℕ} {α : Type*} (ρ : ℕ) (Φ : (ℤ → Fin N) → ℤ → α) : Prop :=
  ∀ (w₁ w₂ : ℤ → Fin N) (z : ℤ),
    (∀ d : ℤ, |d| ≤ (ρ : ℤ) → w₁ (z + d) = w₂ (z + d)) → Φ w₁ z = Φ w₂ z

/-- Translation equivariance of a bi-infinite site operator `Φ : (ℤ → Fin N) → ℤ → α`. -/
def IsTransEquiv {N : ℕ} {α : Type*} (Φ : (ℤ → Fin N) → ℤ → α) : Prop :=
  ∀ (w : ℤ → Fin N) (s z : ℤ), Φ (fun t => w (t + s)) z = Φ w (z + s)

/-- Short-edge right neighbor in `(i, i + R)` for a selected site `i`. -/
private def shortNext (R : ℕ) (sel : ℤ → Bool) (i : ℤ) : Option ℤ :=
  if sel i = true then
    ((List.range (R - 1)).find? fun d => sel (i + (d + 1 : ℕ))).map fun d => i + (d + 1 : ℕ)
  else none

/-- Lowest differing bit position `< Nat.clog 2 M` between `a` and `b` (0 if none). -/
private def firstDiffBit (M a b : ℕ) : ℕ :=
  ((List.range (Nat.clog 2 M)).find? fun k => a.testBit k != b.testBit k).getD 0

private lemma firstDiffBit_spec {M a b : ℕ} (ha : a < M) (hb : b < M) (hne : a ≠ b) :
    firstDiffBit M a b < Nat.clog 2 M ∧ a.testBit (firstDiffBit M a b) ≠ b.testBit (firstDiffBit M a b) := by
  have hex : ∃ k ∈ List.range (Nat.clog 2 M), (a.testBit k != b.testBit k) = true := by
    by_contra hall; push Not at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < Nat.clog 2 M
    · have h1 := hall k (List.mem_range.mpr hk)
      simpa [bne_iff_ne] using h1
    · have hpow : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
      have hpowk : 2 ^ Nat.clog 2 M ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (hpow.trans hpowk)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (hpow.trans hpowk))]
  unfold firstDiffBit
  cases hfind : (List.range (Nat.clog 2 M)).find? (fun k => a.testBit k != b.testBit k) with
  | none =>
      exfalso; obtain ⟨k, hk, hpred⟩ := hex
      exact absurd ((List.find?_eq_none.mp hfind) k hk) (by simp [hpred])
  | some k =>
      have hk_mem := List.mem_of_find?_eq_some hfind
      have hk_pred := List.find?_some hfind
      exact ⟨List.mem_range.mp hk_mem, by simpa [bne_iff_ne] using hk_pred⟩

/-- One Cole–Vishkin color-reduction step on the short-edge graph `(sel, R)` (`V49` §4.2). -/
private def cvOneRound (R M : ℕ) (sel : ℤ → Bool) (col : ℤ → ℕ) (i : ℤ) : ℕ :=
  match shortNext R sel i with
  | some j =>
      let k := firstDiffBit M (col i) (col j)
      2 * k + if (col i).testBit k then 1 else 0
  | none =>
      if (col i).testBit 0 then 1 else 0

private lemma cvOneRound_lt {R M : ℕ} (hM : 2 ≤ M) (sel : ℤ → Bool) (col : ℤ → ℕ)
    (hcol : ∀ z, col z < M) (hprop : ∀ i j, shortNext R sel i = some j → col i ≠ col j) (i : ℤ) :
    cvOneRound R M sel col i < coleVishkinStep M := by
  have hclog_pos : 1 ≤ Nat.clog 2 M := by
    by_contra h0
    have h0' : Nat.clog 2 M = 0 := by omega
    have hpow := Nat.le_pow_clog (by norm_num : 1 < 2) M
    rw [h0'] at hpow; omega
  unfold cvOneRound coleVishkinStep
  cases hsn : shortNext R sel i with
  | none => dsimp only; split_ifs <;> omega
  | some j =>
      dsimp only
      have hk := (firstDiffBit_spec (hcol i) (hcol j) (hprop i j hsn)).1
      split_ifs <;> omega

private lemma cvOneRound_proper {R M : ℕ} (sel : ℤ → Bool) (col : ℤ → ℕ)
    (hcol : ∀ z, col z < M) (hprop : ∀ i j, shortNext R sel i = some j → col i ≠ col j) :
    ∀ i j, shortNext R sel i = some j → cvOneRound R M sel col i ≠ cvOneRound R M sel col j := by
  intro i j hij
  unfold cvOneRound
  rw [hij]; dsimp only
  have hspec := firstDiffBit_spec (hcol i) (hcol j) (hprop i j hij)
  set ki := firstDiffBit M (col i) (col j)
  cases hj : shortNext R sel j with
  | none =>
      dsimp only; intro heq
      have hdiv : ki = 0 := by
        have h1 : (2 * ki + if (col i).testBit ki then 1 else 0) / 2 =
            (if (col j).testBit 0 then 1 else 0) / 2 := congrArg (· / 2) heq
        split_ifs at h1 <;> omega
      rw [hdiv] at heq hspec
      have hmod : (if (col i).testBit 0 then 1 else 0) = (if (col j).testBit 0 then 1 else 0) := by omega
      cases hb1 : (col i).testBit 0 <;> cases hb2 : (col j).testBit 0 <;> simp_all
  | some l =>
      dsimp only; intro heq
      set kj := firstDiffBit M (col j) (col l)
      have hk_eq : ki = kj := by
        have h1 : (2 * ki + if (col i).testBit ki then 1 else 0) / 2 =
            (2 * kj + if (col j).testBit kj then 1 else 0) / 2 := congrArg (· / 2) heq
        split_ifs at h1 <;> omega
      rw [← hk_eq] at heq
      cases hb1 : (col i).testBit ki <;> cases hb2 : (col j).testBit ki <;> simp_all

private lemma shortNext_local {N R ρ : ℕ} {sel : (ℤ → Fin N) → ℤ → Bool} (hloc : IsLocalOp ρ sel) :
    IsLocalOp (ρ + (R - 1)) (fun w z => shortNext R (sel w) z) := by
  intro w₁ w₂ z hagree
  have hsel : ∀ d : ℤ, 0 ≤ d → d ≤ (R - 1 : ℕ) → sel w₁ (z + d) = sel w₂ (z + d) := fun d hd0 hdR =>
    hloc w₁ w₂ (z + d) fun e he => by
      rw [add_assoc]; exact hagree (d + e) (by
        have h1 := abs_add_le d e
        have hd_abs : |d| = d := abs_of_nonneg hd0
        omega)
  dsimp only; unfold shortNext
  have h0 : sel w₁ z = sel w₂ z := by simpa using hsel 0 le_rfl (by omega)
  rw [h0]
  split_ifs
  · congr 1; apply List.find?_congr; intro d hd
    have hlt := List.mem_range.mp hd
    exact hsel (d + 1 : ℕ) (by positivity) (by omega)
  · rfl

private lemma shortNext_spec {r R : ℕ} {sel : ℤ → Bool} (hsp : IsSpacedSelection r sel)
    (hR : R ≤ 2 * r) {i j : ℤ} :
    shortNext R sel i = some j ↔
      sel i = true ∧ sel j = true ∧ i < j ∧ j - i < (R : ℤ) := by
  unfold shortNext
  constructor
  · intro h
    split_ifs at h with hi
    cases hfind : (List.range (R - 1)).find? (fun d => sel (i + (d + 1 : ℕ))) with
    | none => rw [hfind] at h; cases h
    | some d =>
        rw [hfind] at h; simp only [Option.map_some, Option.some.injEq] at h
        have hd_mem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hd_ok : sel (i + (d + 1 : ℕ)) = true := (List.find?_eq_some_iff_append.mp hfind).1
        rw [← h]; exact ⟨hi, hd_ok, by omega, by omega⟩
  · rintro ⟨hi, hj, hij, hlt⟩
    rw [ite_eq_left hi]
    set d0 : ℕ := (j - i - 1).toNat
    have hd0_lt : d0 < R - 1 := by omega
    have hj_eq : i + (d0 + 1 : ℕ) = j := by omega
    cases hfind : (List.range (R - 1)).find? (fun d => sel (i + (d + 1 : ℕ))) with
    | none =>
        exfalso
        have hno := List.find?_eq_none.mp hfind d0 (List.mem_range.mpr hd0_lt)
        rw [hj_eq] at hno; simp [hj] at hno
    | some d =>
        simp only [Option.map_some, Option.some.injEq]
        have hd_mem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hd_ok : sel (i + (d + 1 : ℕ)) = true := (List.find?_eq_some_iff_append.mp hfind).1
        by_contra hne
        have hne_lt : i + (d + 1 : ℕ) < j ∨ j < i + (d + 1 : ℕ) := lt_or_gt_of_ne hne
        rcases hne_lt with h1 | h2
        · have hsep1 := hsp.1 i (i + (d + 1 : ℕ)) (by omega) hi hd_ok
          have hsep2 := hsp.1 (i + (d + 1 : ℕ)) j h1 hd_ok hj
          omega
        · have hsep1 := hsp.1 i j hij hi hj
          have hsep2 := hsp.1 j (i + (d + 1 : ℕ)) h2 hj hd_ok
          omega

/-- Iterated Cole–Vishkin coloring on `(sel, R)` for `steps` rounds starting from `col₀`. -/
private def cvIterCol (R : ℕ) (sel : ℤ → Bool) (col₀ : ℤ → ℕ) : ℕ → ℕ → (ℤ → ℕ)
  | 0, _ => col₀
  | steps + 1, M => cvIterCol R sel (cvOneRound R M sel col₀) steps (coleVishkinStep M)

/-- Greedy 6-color MIS scan (`c = 0, ..., t - 1`) on `(sel, R, col)` (`V49` §4.2). -/
private def greedyMISStep (R c : ℕ) (sel : ℤ → Bool) (col : ℤ → ℕ) (kept : ℤ → Bool) (i : ℤ) : Bool :=
  kept i ||
    (sel i && decide (col i = c) &&
      !((List.range (R - 1)).any fun d => kept (i - (d + 1 : ℕ)) || kept (i + (d + 1 : ℕ))))

private def greedyMIS (R : ℕ) (sel : ℤ → Bool) (col : ℤ → ℕ) : ℕ → (ℤ → Bool)
  | 0 => fun _ => false
  | t + 1 => greedyMISStep R t sel col (greedyMIS R sel col t)

/-- Lower-midpoint insertion for gaps `≥ 2R` (bounded above by `4R - 1`) (`V49` §4.2). -/
private def midpointInsert (R : ℕ) (kept : ℤ → Bool) (z : ℤ) : Bool :=
  kept z ||
    (List.range (2 * R)).any fun a =>
      (List.range (2 * R + 1)).any fun b =>
        let L := z - (a + 1 : ℕ)
        let U := z + (b + 1 : ℕ)
        decide (2 * R ≤ a + b + 2 ∧ a + b + 2 < 4 * R ∧
          (a + 1 : ℕ) = (a + b + 2) / 2) &&
        kept L && kept U &&
        !((List.range (a + b + 1)).any fun d => kept (L + (d + 1 : ℕ)))

/-- One complete local thinning stage `r ↦ R = min (2r) (q + 1)` (`V49` §4.2):
    Cole–Vishkin reduction (`t(N)` rounds) + greedy 6-color MIS + lower-midpoint insertion. -/
private def thinningStage {N : ℕ} (R : ℕ) (sel : (ℤ → Fin N) → ℤ → Bool) (w : ℤ → Fin N) : ℤ → Bool :=
  let col0 : ℤ → ℕ := fun z => (w z).val
  let col6 : ℤ → ℕ := cvIterCol R (sel w) col0 (coleVishkinRounds N) N
  let kept : ℤ → Bool := greedyMIS R (sel w) col6 6
  midpointInsert R kept

private lemma list_any_eq_of_mem {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.any_cons, h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private lemma greedyMIS_local {N R ρs ρc : ℕ}
    {sel : (ℤ → Fin N) → ℤ → Bool} {col : (ℤ → Fin N) → ℤ → ℕ}
    (hsel : IsLocalOp ρs sel) (hcol : IsLocalOp ρc col) (hρ : ρs ≤ ρc) :
    ∀ t : ℕ, IsLocalOp (ρc + t * (R - 1)) (fun w => greedyMIS R (sel w) (col w) t) := by
  intro t; induction t with
  | zero => intro _ _ _ _; rfl
  | succ t iht =>
      intro w₁ w₂ z hagree
      dsimp only; unfold greedyMIS greedyMISStep
      have hselz : sel w₁ z = sel w₂ z := hsel w₁ w₂ z fun d hd => hagree d (by
        have : ρs ≤ ρc + (t + 1) * (R - 1) := by omega
        omega)
      have hcolz : col w₁ z = col w₂ z := hcol w₁ w₂ z fun d hd => hagree d (by
        have : ρc ≤ ρc + (t + 1) * (R - 1) := by omega
        omega)
      have hkept : ∀ e : ℤ, |e| ≤ (R - 1 : ℕ) →
          greedyMIS R (sel w₁) (col w₁) t (z + e) = greedyMIS R (sel w₂) (col w₂) t (z + e) :=
        fun e he => iht w₁ w₂ (z + e) fun d hd => by
          rw [add_assoc]; refine hagree (e + d) ?_
          have h1 := abs_add_le e d
          have hrad : ρc + t * (R - 1) + (R - 1) = ρc + (t + 1) * (R - 1) := by ring
          omega
      have hk0 := hkept 0 (by simp); simp only [add_zero] at hk0
      rw [hk0, hselz, hcolz]
      have hany : ((List.range (R - 1)).any fun d =>
            greedyMIS R (sel w₁) (col w₁) t (z - (d + 1 : ℕ)) || greedyMIS R (sel w₁) (col w₁) t (z + (d + 1 : ℕ))) =
          ((List.range (R - 1)).any fun d =>
            greedyMIS R (sel w₂) (col w₂) t (z - (d + 1 : ℕ)) || greedyMIS R (sel w₂) (col w₂) t (z + (d + 1 : ℕ))) := by
        refine list_any_eq_of_mem _ fun d hd => ?_
        have hd_lt := List.mem_range.mp hd
        have hl := hkept (-(d + 1 : ℕ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
        have hr := hkept (d + 1 : ℕ) (by rw [abs_of_nonneg (by positivity)]; omega)
        rw [show z - (d + 1 : ℕ) = z + -(d + 1 : ℕ) by ring, hl, hr]
      rw [hany]

private lemma midpointInsert_local {N R ρk : ℕ}
    {kept : (ℤ → Fin N) → ℤ → Bool} (hkept_loc : IsLocalOp ρk kept) :
    IsLocalOp (ρk + 4 * R) (fun w => midpointInsert R (kept w)) := by
  intro w₁ w₂ z hagree
  have hkept : ∀ e : ℤ, |e| ≤ (4 * R : ℤ) → kept w₁ (z + e) = kept w₂ (z + e) :=
    fun e he => hkept_loc w₁ w₂ (z + e) fun d hd => by
      rw [add_assoc]; refine hagree (e + d) ?_
      have h1 := abs_add_le e d
      omega
  dsimp only; unfold midpointInsert
  have hk0 := hkept 0 (by simp); simp only [add_zero] at hk0
  rw [hk0]; congr 1
  refine list_any_eq_of_mem _ fun a ha => list_any_eq_of_mem _ fun b hb => ?_
  have ha_lt := List.mem_range.mp ha
  have hb_lt := List.mem_range.mp hb
  have hL := hkept (-(a + 1 : ℕ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
  have hU := hkept (b + 1 : ℕ) (by rw [abs_of_nonneg (by positivity)]; omega)
  dsimp only
  rw [show z - (a + 1 : ℕ) = z + -(a + 1 : ℕ) by ring, hL, hU]
  have hany : ((List.range (a + b + 1)).any fun d => kept w₁ (z + -(a + 1 : ℕ) + (d + 1 : ℕ))) =
      ((List.range (a + b + 1)).any fun d => kept w₂ (z + -(a + 1 : ℕ) + (d + 1 : ℕ))) := by
    refine list_any_eq_of_mem _ fun d hd => ?_
    have hd_lt := List.mem_range.mp hd
    have hD := hkept ((d + 1 : ℕ) - (a + 1 : ℕ)) (by rw [abs_le]; constructor <;> omega)
    rw [show z + -(a + 1 : ℕ) + (d + 1 : ℕ) = z + ((d + 1 : ℕ) - (a + 1 : ℕ)) by ring, hD]
  rw [hany]

/-- Key single-stage local-thinning invariant (`V49` §4.2):
    advances spacing from `r` to `R = min (2r) (q + 1)` at radius cost `≤ (t(N) + 10) * R`,
    preserving translation equivariance! -/
private theorem thinningStage_spec {q N r R ρ : ℕ} (hq : 2 ≤ q) (hN : q + 1 ≤ N)
    (hr1 : 1 ≤ r) (hrq : r < q + 1) (hR_eq : R = min (2 * r) (q + 1))
    (sel : (ℤ → Fin N) → ℤ → Bool)
    (hsel_loc : IsLocalOp ρ sel)
    (hsel_eqv : IsTransEquiv sel)
    (hsel_sp : ∀ w, IsQDistinctWord q N w → IsSpacedSelection r (sel w)) :
    IsLocalOp (ρ + (coleVishkinRounds N + 10) * R) (thinningStage R sel) ∧
    IsTransEquiv (thinningStage R sel) ∧
    ∀ w, IsQDistinctWord q N w → IsSpacedSelection R (thinningStage R sel w) := by
  have hR_le_2r : R ≤ 2 * r := hR_eq ▸ min_le_left _ _
  have hR_le_q1 : R ≤ q + 1 := hR_eq ▸ min_le_right _ _
  have hr_lt_R : r < R := by rw [hR_eq]; exact lt_min (by omega) hrq
  have hR_ge2 : 2 ≤ R := by omega
  have hN_ge3 : 3 ≤ N := by omega
  -- 1. Locality of `cvIterCol`, `greedyMIS`, and `midpointInsert`.
  have hcv_loc : ∀ (steps M ρ0 : ℕ) (col : (ℤ → Fin N) → ℤ → ℕ),
      IsLocalOp ρ0 col → ρ ≤ ρ0 →
      IsLocalOp (ρ0 + steps * (R - 1)) (fun w => cvIterCol R (sel w) (col w) steps M) := by
    intro steps; induction steps with
    | zero => intro M ρ0 col hcol _; simpa [cvIterCol] using hcol
    | succ steps ih =>
        intro M ρ0 col hcol hρ
        have h1 : IsLocalOp (ρ0 + (R - 1)) (fun w => cvOneRound R M (sel w) (col w)) := by
          intro w₁ w₂ z hagree
          have hsn_loc : shortNext R (sel w₁) z = shortNext R (sel w₂) z :=
            shortNext_local hsel_loc w₁ w₂ z fun d hd => hagree d (by omega)
          have hcol0 : col w₁ z = col w₂ z := hcol w₁ w₂ z fun d hd => hagree d (by omega)
          dsimp only; unfold cvOneRound; rw [hsn_loc, hcol0]
          cases hsn : shortNext R (sel w₂) z with
          | none => rfl
          | some j =>
              have hj_dist : 0 ≤ j - z ∧ j - z ≤ (R - 1 : ℕ) := by
                unfold shortNext at hsn; split_ifs at hsn
                cases hf : (List.range (R - 1)).find? (fun d => sel w₂ (z + (d + 1 : ℕ))) with
                | none => rw [hf] at hsn; cases hsn
                | some d =>
                    rw [hf] at hsn; simp only [Option.map_some, Option.some.injEq] at hsn
                    have hd := List.mem_range.mp (List.mem_of_find?_eq_some hf)
                    omega
              have hcolj : col w₁ j = col w₂ j :=
                hcol w₁ w₂ j fun e he => by
                  rw [show j + e = z + ((j - z) + e) by ring]
                  exact hagree ((j - z) + e) (by
                    have h1 := abs_add_le (j - z) e
                    have h2 : |j - z| = j - z := abs_of_nonneg hj_dist.1
                    omega)
              dsimp only; rw [hcolj]
        have h2 := ih (coleVishkinStep M) (ρ0 + (R - 1)) (fun w => cvOneRound R M (sel w) (col w)) h1 (by omega)
        have hrad : ρ0 + (R - 1) + steps * (R - 1) = ρ0 + (steps + 1) * (R - 1) := by ring
        rwa [hrad] at h2
  have hcol6_loc : IsLocalOp (ρ + coleVishkinRounds N * (R - 1))
      (fun w => cvIterCol R (sel w) (fun z => (w z).val) (coleVishkinRounds N) N) :=
    hcv_loc (coleVishkinRounds N) N ρ (fun w z => (w z).val)
      (fun w₁ w₂ z hagree => congrArg Fin.val (by simpa using hagree 0 (by simp))) le_rfl
  have hmis6_loc : IsLocalOp (ρ + coleVishkinRounds N * (R - 1) + 6 * (R - 1))
      (fun w => greedyMIS R (sel w) (cvIterCol R (sel w) (fun z => (w z).val) (coleVishkinRounds N) N) 6) :=
    greedyMIS_local hsel_loc hcol6_loc (Nat.le_add_right _ _) 6
  have hmid_loc_raw := midpointInsert_local (R := R) hmis6_loc
  have hmid_loc : IsLocalOp (ρ + (coleVishkinRounds N + 10) * R) (thinningStage R sel) := by
    intro w₁ w₂ z hagree
    exact hmid_loc_raw w₁ w₂ z fun d hd => hagree d (by
      have hle : ρ + coleVishkinRounds N * (R - 1) + 6 * (R - 1) + 4 * R ≤
          ρ + (coleVishkinRounds N + 10) * R := by
        have h1 : coleVishkinRounds N * (R - 1) ≤ coleVishkinRounds N * R :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have h2 : 6 * (R - 1) ≤ 6 * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        linarith
      omega)
  -- 1b. Translation equivariance of `shortNext`, `cvIterCol`, `greedyMIS`, and `midpointInsert`!
  have hsn_eqv : ∀ (sel0 : ℤ → Bool) (s z : ℤ),
      shortNext R (fun t => sel0 (t + s)) z = (shortNext R sel0 (z + s)).map (· - s) := fun sel0 s z => by
    unfold shortNext
    split_ifs
    · have hfind : ((List.range (R - 1)).find? fun d => sel0 (z + (d + 1 : ℕ) + s)) =
          ((List.range (R - 1)).find? fun d => sel0 (z + s + (d + 1 : ℕ))) := by
        apply List.find?_congr; intro d _; rw [show z + (d + 1 : ℕ) + s = z + s + (d + 1 : ℕ) by ring]
      rw [hfind, Option.map_map]; congr 1; funext d; dsimp [Function.comp]; ring
    · rfl
  have hcv_eqv : ∀ (steps M : ℕ) (sel0 : ℤ → Bool) (col0 : ℤ → ℕ) (s z : ℤ),
      cvIterCol R (fun t => sel0 (t + s)) (fun t => col0 (t + s)) steps M z =
      cvIterCol R sel0 col0 steps M (z + s) := by
    intro steps; induction steps with
    | zero => intro _ _ _ _ _; rfl
    | succ steps ih =>
        intro M sel0 col0 s z
        have hstep : ∀ t, cvOneRound R M (fun u => sel0 (u + s)) (fun u => col0 (u + s)) t =
            cvOneRound R M sel0 col0 (t + s) := fun t => by
          unfold cvOneRound; rw [hsn_eqv sel0 s t]
          cases h : shortNext R sel0 (t + s) with
          | none => rfl
          | some j => simp [sub_add_cancel]
        change cvIterCol R (fun t => sel0 (t + s)) (cvOneRound R M (fun t => sel0 (t + s)) (fun t => col0 (t + s))) steps _ z = _
        have hfun : cvOneRound R M (fun t => sel0 (t + s)) (fun t => col0 (t + s)) =
            fun t => cvOneRound R M sel0 col0 (t + s) := funext hstep
        rw [hfun]; exact ih _ sel0 (cvOneRound R M sel0 col0) s z
  have hmis_eqv : ∀ (t : ℕ) (sel0 : ℤ → Bool) (col0 : ℤ → ℕ) (s z : ℤ),
      greedyMIS R (fun u => sel0 (u + s)) (fun u => col0 (u + s)) t z =
      greedyMIS R sel0 col0 t (z + s) := by
    intro t; induction t with
    | zero => intro _ _ _ _; rfl
    | succ t iht =>
        intro sel0 col0 s z
        unfold greedyMIS greedyMISStep
        rw [iht sel0 col0 s z]
        have hany : ((List.range (R - 1)).any fun d =>
              greedyMIS R (fun u => sel0 (u + s)) (fun u => col0 (u + s)) t (z - (d + 1 : ℕ)) ||
              greedyMIS R (fun u => sel0 (u + s)) (fun u => col0 (u + s)) t (z + (d + 1 : ℕ))) =
            ((List.range (R - 1)).any fun d =>
              greedyMIS R sel0 col0 t (z + s - (d + 1 : ℕ)) ||
              greedyMIS R sel0 col0 t (z + s + (d + 1 : ℕ))) := by
          refine list_any_eq_of_mem _ fun d _ => ?_
          rw [iht sel0 col0 s (z - (d + 1 : ℕ)), iht sel0 col0 s (z + (d + 1 : ℕ)),
            show z - (d + 1 : ℕ) + s = z + s - (d + 1 : ℕ) by ring,
            show z + (d + 1 : ℕ) + s = z + s + (d + 1 : ℕ) by ring]
        rw [hany]
  have hmid_eqv : ∀ (kept0 : ℤ → Bool) (s z : ℤ),
      midpointInsert R (fun u => kept0 (u + s)) z = midpointInsert R kept0 (z + s) := fun kept0 s z => by
    unfold midpointInsert
    congr 1; refine list_any_eq_of_mem _ fun a _ => list_any_eq_of_mem _ fun b _ => ?_
    dsimp only
    rw [show z - (a + 1 : ℕ) + s = z + s - (a + 1 : ℕ) by ring,
        show z + (b + 1 : ℕ) + s = z + s + (b + 1 : ℕ) by ring]
    have hany : ((List.range (a + b + 1)).any fun d => kept0 (z - (a + 1 : ℕ) + (d + 1 : ℕ) + s)) =
        ((List.range (a + b + 1)).any fun d => kept0 (z + s - (a + 1 : ℕ) + (d + 1 : ℕ))) := by
      refine list_any_eq_of_mem _ fun d _ => ?_
      rw [show z - (a + 1 : ℕ) + (d + 1 : ℕ) + s = z + s - (a + 1 : ℕ) + (d + 1 : ℕ) by ring]
    rw [hany]
  have hstage_eqv : IsTransEquiv (thinningStage R sel) := fun w s z => by
    unfold thinningStage
    have hsel_sh : sel (fun t => w (t + s)) = fun t => sel w (t + s) := funext fun t => hsel_eqv w s t
    rw [hsel_sh]
    have hcol_sh : cvIterCol R (fun t => sel w (t + s)) (fun t => (w (t + s)).val) (coleVishkinRounds N) N =
        fun t => cvIterCol R (sel w) (fun t => (w t).val) (coleVishkinRounds N) N (t + s) :=
      funext fun t => hcv_eqv (coleVishkinRounds N) N (sel w) (fun u => (w u).val) s t
    rw [hcol_sh]
    have hkept_sh : greedyMIS R (fun t => sel w (t + s))
          (fun t => cvIterCol R (sel w) (fun t => (w t).val) (coleVishkinRounds N) N (t + s)) 6 =
        fun t => greedyMIS R (sel w) (cvIterCol R (sel w) (fun t => (w t).val) (coleVishkinRounds N) N) 6 (t + s) :=
      funext fun t => hmis_eqv 6 (sel w) _ s t
    rw [hkept_sh]; exact hmid_eqv _ s z
  -- 2. Spacing invariant `IsSpacedSelection R (thinningStage R sel w)` for any `q`-distinct word `w`.
  refine ⟨hmid_loc, hstage_eqv, fun w hw => ?_⟩
  have hsp := hsel_sp w hw
  -- Proper coloring after `coleVishkinRounds N` rounds, with all colors `< 6`!
  have hcv_inv2 : ∀ (steps M : ℕ) (col : ℤ → ℕ), 2 ≤ M →
      (∀ z, col z < M) → (∀ i j, shortNext R (sel w) i = some j → col i ≠ col j) →
      (∀ z, cvIterCol R (sel w) col steps M z < coleVishkinIter steps M) ∧
      (∀ i j, shortNext R (sel w) i = some j →
        cvIterCol R (sel w) col steps M i ≠ cvIterCol R (sel w) col steps M j) := by
    intro steps; induction steps with
    | zero => intro M col _ h1 h2; exact ⟨h1, h2⟩
    | succ steps ih =>
        intro M col hM h1 h2
        have hstep_ge2 : 2 ≤ coleVishkinStep M := by
          unfold coleVishkinStep
          have : 1 ≤ Nat.clog 2 M := by
            by_contra h0; have h0' : Nat.clog 2 M = 0 := by omega
            have := Nat.le_pow_clog (by norm_num : 1 < 2) M; rw [h0'] at this; omega
          omega
        exact ih (coleVishkinStep M) (cvOneRound R M (sel w) col) hstep_ge2
          (cvOneRound_lt hM (sel w) col h1 h2) (cvOneRound_proper (sel w) col h1 h2)
  have hcol0_prop : ∀ i j, shortNext R (sel w) i = some j → (w i).val ≠ (w j).val := by
    intro i j hij
    obtain ⟨_, _, hlt, hdist⟩ := (shortNext_spec hsp hR_le_2r).mp hij
    intro heq
    exact hw i j hlt (by omega) (Fin.ext heq)
  have ⟨hcol6_lt_iter, hcol6_prop⟩ := hcv_inv2 (coleVishkinRounds N) N (fun z => (w z).val)
    (by omega) (fun z => (w z).isLt) hcol0_prop
  set col6 := cvIterCol R (sel w) (fun z => (w z).val) (coleVishkinRounds N) N
  have hcol6_lt6 : ∀ z, col6 z < 6 := fun z => lt_of_lt_of_le (hcol6_lt_iter z) (coleVishkinIter_rounds_le_six N)
  -- Greedy 6-color MIS properties: subset of `sel w`, independent (dist ≥ R), maximal!
  have hmis_inv : ∀ t : ℕ,
      (∀ z, greedyMIS R (sel w) col6 t z = true → sel w z = true) ∧
      (∀ i j, i < j → greedyMIS R (sel w) col6 t i = true → greedyMIS R (sel w) col6 t j = true →
        (R : ℤ) ≤ j - i) ∧
      (∀ z, sel w z = true → col6 z < t →
        ∃ u : ℤ, |u - z| < (R : ℤ) ∧ greedyMIS R (sel w) col6 t u = true) := by
    intro t; induction t with
    | zero => exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ h => (by omega)⟩
    | succ t iht =>
        obtain ⟨hsub, hind, hmax⟩ := iht
        have hmono : ∀ z, greedyMIS R (sel w) col6 t z = true → greedyMIS R (sel w) col6 (t + 1) z = true :=
          fun z hz => by unfold greedyMIS greedyMISStep; simp [hz]
        refine ⟨?_, ?_, ?_⟩
        · intro z hz; unfold greedyMIS greedyMISStep at hz
          rw [Bool.or_eq_true] at hz; rcases hz with h1 | h2
          · exact hsub z h1
          · rw [Bool.and_eq_true, Bool.and_eq_true] at h2; exact h2.1.1
        · intro i j hij hi hj
          unfold greedyMIS greedyMISStep at hi hj
          rw [Bool.or_eq_true] at hi hj
          rcases hi with hi1 | hi2 <;> rcases hj with hj1 | hj2
          · exact hind i j hij hi1 hj1
          · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hj2
            by_contra hlt; push Not at hlt
            have hd_lt : (j - i - 1).toNat < R - 1 := by omega
            have hany : ((List.range (R - 1)).any fun d =>
                greedyMIS R (sel w) col6 t (j - (d + 1 : ℕ)) ||
                greedyMIS R (sel w) col6 t (j + (d + 1 : ℕ))) = true := by
              rw [List.any_eq_true]
              refine ⟨(j - i - 1).toNat, List.mem_range.mpr hd_lt, ?_⟩
              rw [show j - ((j - i - 1).toNat + 1 : ℕ) = i by omega]; simp [hi1]
            rw [hany] at hj2; cases hj2.2
          · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hi2
            by_contra hlt; push Not at hlt
            have hd_lt : (j - i - 1).toNat < R - 1 := by omega
            have hany : ((List.range (R - 1)).any fun d =>
                greedyMIS R (sel w) col6 t (i - (d + 1 : ℕ)) ||
                greedyMIS R (sel w) col6 t (i + (d + 1 : ℕ))) = true := by
              rw [List.any_eq_true]
              refine ⟨(j - i - 1).toNat, List.mem_range.mpr hd_lt, ?_⟩
              rw [show i + ((j - i - 1).toNat + 1 : ℕ) = j by omega]; simp [hj1]
            rw [hany] at hi2; cases hi2.2
          · rw [Bool.and_eq_true, Bool.and_eq_true] at hi2 hj2
            by_contra hlt; push Not at hlt
            have hsn : shortNext R (sel w) i = some j :=
              (shortNext_spec hsp hR_le_2r).mpr ⟨hi2.1.1, hj2.1.1, hij, hlt⟩
            have hci := decide_eq_true_iff.mp hi2.1.2
            have hcj := decide_eq_true_iff.mp hj2.1.2
            exact hcol6_prop i j hsn (hci.trans hcj.symm)
        · intro z hz hcol
          by_cases hlt : col6 z < t
          · obtain ⟨u, hu1, hu2⟩ := hmax z hz hlt
            exact ⟨u, hu1, hmono u hu2⟩
          · have hceq : col6 z = t := by omega
            by_cases hany : ((List.range (R - 1)).any fun d =>
                greedyMIS R (sel w) col6 t (z - (d + 1 : ℕ)) ||
                greedyMIS R (sel w) col6 t (z + (d + 1 : ℕ))) = true
            · rw [List.any_eq_true] at hany
              obtain ⟨d, hd, hor⟩ := hany
              have hd_lt := List.mem_range.mp hd
              rw [Bool.or_eq_true] at hor; rcases hor with hL | hU
              · exact ⟨z - (d + 1 : ℕ), by rw [show z - (d + 1 : ℕ) - z = -(d + 1 : ℕ) by ring, abs_neg, abs_of_nonneg (by positivity)]; omega, hmono _ hL⟩
              · exact ⟨z + (d + 1 : ℕ), by rw [show z + (d + 1 : ℕ) - z = (d + 1 : ℕ) by ring, abs_of_nonneg (by positivity)]; omega, hmono _ hU⟩
            · refine ⟨z, by rw [sub_self, abs_zero]; omega, ?_⟩
              unfold greedyMIS greedyMISStep
              rw [Bool.eq_false_iff.mpr hany]
              simp [hz, hceq]
  set kept := greedyMIS R (sel w) col6 6
  have ⟨hkept_sub, hkept_sep, hkept_cov⟩ := hmis_inv 6
  -- Every interval `[z, z + 4R - 4]` contains a `kept` site (since `2(R - 1) + (2r - 1) ≤ 4R - 5`!).
  have hkept_win : ∀ z : ℤ, ∃ u : ℤ, z ≤ u ∧ u < z + (4 * R - 3 : ℤ) ∧ kept u = true := fun z => by
    obtain ⟨v, hv1, hv2, hvs⟩ := hsp.2 (z + (R - 1 : ℕ))
    obtain ⟨u, hu1, hu2⟩ := hkept_cov v hvs (hcol6_lt6 v)
    rw [abs_lt] at hu1
    exact ⟨u, by omega, by omega, hu2⟩
  -- Helper: any site `z` added by `midpointInsert R kept` has unique bracketing kept sites `L < z < U`
  -- with `2R ≤ U - L < 4R` and `z - L = (U - L) / 2`!
  have hmid_iff : ∀ z : ℤ, midpointInsert R kept z = true ↔
      kept z = true ∨
      ∃ L U : ℤ, L < z ∧ z < U ∧ (2 * R : ℤ) ≤ U - L ∧ U - L < (4 * R : ℤ) ∧
        kept L = true ∧ kept U = true ∧ (∀ x : ℤ, L < x → x < U → kept x = false) ∧
        z - L = (U - L) / 2 := fun z => by
    unfold midpointInsert
    rw [Bool.or_eq_true]; apply or_congr_right
    constructor
    · intro h
      rw [List.any_eq_true] at h; obtain ⟨a, ha, h2⟩ := h
      rw [List.any_eq_true] at h2; obtain ⟨b, hb, h3⟩ := h2
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h3
      obtain ⟨⟨⟨hdec, hkL⟩, hkU⟩, hno⟩ := h3
      obtain ⟨hge, hlt, hmid⟩ := decide_eq_true_iff.mp hdec
      refine ⟨z - (a + 1 : ℕ), z + (b + 1 : ℕ), by omega, by omega, by omega, by omega, hkL, hkU, ?_, by omega⟩
      intro x hxL hxU
      by_contra hxt; have hxtrue : kept x = true := Bool.eq_true_of_not_eq_false hxt
      have hany : ((List.range (a + b + 1)).any fun d => kept (z - (a + 1 : ℕ) + (d + 1 : ℕ))) = true := by
        rw [List.any_eq_true]
        refine ⟨(x - (z - (a + 1 : ℕ)) - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
        rw [show z - (a + 1 : ℕ) + ((x - (z - (a + 1 : ℕ)) - 1).toNat + 1 : ℕ) = x by omega]; exact hxtrue
      rw [hany] at hno; cases hno
    · rintro ⟨L, U, hLz, hzU, hge, hlt, hkL, hkU, hnone, hmid⟩
      set a : ℕ := (z - L - 1).toNat
      set b : ℕ := (U - z - 1).toNat
      have ha_lt : a < 2 * R := by omega
      have hb_lt : b < 2 * R + 1 := by omega
      rw [List.any_eq_true]; refine ⟨a, List.mem_range.mpr ha_lt, ?_⟩
      rw [List.any_eq_true]; refine ⟨b, List.mem_range.mpr hb_lt, ?_⟩
      have hL_eq : z - (a + 1 : ℕ) = L := by omega
      have hU_eq : z + (b + 1 : ℕ) = U := by omega
      dsimp only
      rw [hL_eq, hU_eq, hkL, hkU]
      have hdec : decide (2 * R ≤ a + b + 2 ∧ a + b + 2 < 4 * R ∧ (a + 1 : ℕ) = (a + b + 2) / 2) = true :=
        decide_eq_true_iff.mpr ⟨by omega, by omega, by omega⟩
      have hno : ((List.range (a + b + 1)).any fun d => kept (L + (d + 1 : ℕ))) = false := by
        rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
        rcases h with ⟨d, hd, hkd⟩
        have hd_lt := List.mem_range.mp hd
        have hfalse := hnone (L + (d + 1 : ℕ)) (by omega) (by omega)
        rw [hkd] at hfalse; cases hfalse
      rw [hdec, hno]; rfl
  -- Verify BOTH halves of `IsSpacedSelection R (midpointInsert R kept)`!
  change IsSpacedSelection R (midpointInsert R kept)
  constructor
  · intro i j hij hi hj
    rcases (hmid_iff i).mp hi with hki | ⟨Li, Ui, hLi, hUi, hgei, hlti, hkLi, hkUi, hnonei, hmidi⟩ <;>
    rcases (hmid_iff j).mp hj with hkj | ⟨Lj, Uj, hLj, hUj, hgej, hltj, hkLj, hkUj, hnonej, hmidj⟩
    · exact hkept_sep i j hij hki hkj
    · have hle : i ≤ Lj := by
        by_contra hgt; push Not at hgt
        have hgeU : Uj ≤ i := by
          by_contra hltU; have := hnonej i hgt (by omega); rw [hki] at this; cases this
        omega
      omega
    · have hge : Ui ≤ j := by
        by_contra hlt; push Not at hlt
        have := hnonei j (by omega) hlt; rw [hkj] at this; cases this
      omega
    · by_cases hsame : Li = Lj
      · subst hsame
        have hUeq : Ui = Uj := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h1 | h2
          · have := hnonej Ui (by omega) h1; rw [hkUi] at this; cases this
          · have := hnonei Uj (by omega) h2; rw [hkUj] at this; cases this
        subst hUeq; omega
      · have hle : Ui ≤ Lj := by
          by_contra hgt; push Not at hgt
          rcases lt_or_gt_of_ne hsame with h1 | h2
          · have := hnonei Lj h1 hgt; rw [hkLj] at this; cases this
          · have hlt2 : Li < Uj := by omega
            have := hnonej Li h2 hlt2; rw [hkLi] at this; cases this
        omega
  · intro z
    -- Find largest `kept` site `L < z` (within `4R - 3` left) and smallest `kept` site `U ≥ z` (within `4R - 3` right)!
    obtain ⟨L0, hL0_lo, hL0_hi, hL0_k⟩ := hkept_win (z - (4 * R - 3 : ℤ))
    obtain ⟨U0, hU0_lo, hU0_hi, hU0_k⟩ := hkept_win z
    let leftS : Finset ℕ := (Finset.range (4 * R - 3)).filter fun d => kept (z - (d + 1 : ℕ)) = true
    have hleftS_ne : leftS.Nonempty :=
      ⟨(z - 1 - L0).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [show z - ((z - 1 - L0).toNat + 1 : ℕ) = L0 by omega]; exact hL0_k⟩⟩
    let dL := leftS.min' hleftS_ne
    let L : ℤ := z - (dL + 1 : ℕ)
    have hL_k : kept L = true := (Finset.mem_filter.mp (Finset.min'_mem leftS hleftS_ne)).2
    have hL_none : ∀ x : ℤ, L < x → x < z → kept x = false := fun x hLx hxz => by
      by_contra hxt; have hxtrue : kept x = true := Bool.eq_true_of_not_eq_false hxt
      have hd_mem : (z - 1 - x).toNat ∈ leftS :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem leftS hleftS_ne)).1; omega),
          by rw [show z - ((z - 1 - x).toNat + 1 : ℕ) = x by omega]; exact hxtrue⟩
      have hle := Finset.min'_le leftS _ hd_mem
      change dL ≤ (z - 1 - x).toNat at hle; omega
    let rightS : Finset ℕ := (Finset.range (4 * R - 3)).filter fun d => kept (z + (d : ℕ)) = true
    have hrightS_ne : rightS.Nonempty :=
      ⟨(U0 - z).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [show z + ((U0 - z).toNat : ℕ) = U0 by omega]; exact hU0_k⟩⟩
    let dU := rightS.min' hrightS_ne
    let U : ℤ := z + (dU : ℕ)
    have hU_k : kept U = true := (Finset.mem_filter.mp (Finset.min'_mem rightS hrightS_ne)).2
    have hU_none : ∀ x : ℤ, z ≤ x → x < U → kept x = false := fun x hzx hxU => by
      by_contra hxt; have hxtrue : kept x = true := Bool.eq_true_of_not_eq_false hxt
      have hd_mem : (x - z).toNat ∈ rightS :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem rightS hrightS_ne)).1; omega),
          by rw [show z + ((x - z).toNat : ℕ) = x by omega]; exact hxtrue⟩
      have hle := Finset.min'_le rightS _ hd_mem
      change dU ≤ (x - z).toNat at hle; omega
    have hnone_LU : ∀ x : ℤ, L < x → x < U → kept x = false := fun x hLx hxU => by
      by_cases hxz : x < z
      · exact hL_none x hLx hxz
      · exact hU_none x (not_lt.mp hxz) hxU
    have hgap_lt : U - L < (4 * R - 2 : ℤ) := by
      by_contra hge; push Not at hge
      obtain ⟨w0, hw1, hw2, hw_k⟩ := hkept_win (L + 1)
      have hfalse := hnone_LU w0 (by omega) (by omega)
      rw [hw_k] at hfalse; cases hfalse
    by_cases hU_close : U < z + (2 * R - 1 : ℤ)
    · exact ⟨U, by omega, hU_close, (hmid_iff U).mpr (Or.inl hU_k)⟩
    · -- `U ≥ z + 2R - 1`, so `U - L ≥ 2R`! Its midpoint `m = L + (U - L) / 2` lies in `[z, z + 2R - 2]`!
      let m : ℤ := L + (U - L) / 2
      have hm_ok : midpointInsert R kept m = true :=
        (hmid_iff m).mpr (Or.inr ⟨L, U, by omega, by omega, by omega, by omega, hL_k, hU_k, hnone_LU, by omega⟩)
      by_cases hmz : z ≤ m
      · exact ⟨m, hmz, by omega, hm_ok⟩
      · -- Impossible! If `m < z` and `U ≥ z + 2R - 1`, then `U - m ≥ 2R`, forcing `U - L ≥ 4R - 1`, contradicting `hgap_lt`!
        omega

/-- Iterated thinning from `r` up to `q + 1` (`V49` §4.2): produces a `(q + 1)`-spaced,
    translation-equivariant selection with radius `≤ 3(q + 1)(t(N) + 10)`. -/
private lemma exists_final_thinning_selection {q N : ℕ} (hq : 2 ≤ q) (hN : q + 1 ≤ N) :
    ∃ sel : (ℤ → Fin N) → ℤ → Bool,
      IsLocalOp (3 * (q + 1) * (coleVishkinRounds N + 10)) sel ∧
      IsTransEquiv sel ∧
      ∀ w, IsQDistinctWord q N w → IsSpacedSelection (q + 1) (sel w) := by
  have hpow : ∀ k : ℕ, 2 ^ k ≤ q + 1 →
      ∃ sel : (ℤ → Fin N) → ℤ → Bool,
        IsLocalOp ((2 * 2 ^ k - 2) * (coleVishkinRounds N + 10)) sel ∧
        IsTransEquiv sel ∧
        ∀ w, IsQDistinctWord q N w → IsSpacedSelection (2 ^ k) (sel w) := by
    intro k; induction k with
    | zero =>
        intro _
        refine ⟨fun _ _ => true, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
          fun _ _ => ⟨fun _ _ h _ _ => by omega, fun z => ⟨z, le_rfl, by omega, rfl⟩⟩⟩
    | succ k ih =>
        intro hle
        have hle_prev : 2 ^ k ≤ q + 1 := by
          have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
          omega
        obtain ⟨sel, hloc, heqv, hsp⟩ := ih hle_prev
        have hr1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hR_eq : 2 ^ (k + 1) = min (2 * 2 ^ k) (q + 1) := by
          rw [pow_succ, mul_comm]; exact (Nat.min_eq_left (by rw [pow_succ, mul_comm] at hle; exact hle)).symm
        have hrq : 2 ^ k < q + 1 := by rw [pow_succ] at hle; omega
        obtain ⟨hloc', heqv', hsp'⟩ := thinningStage_spec hq hN hr1 hrq hR_eq sel hloc heqv hsp
        have hrad : (2 * 2 ^ k - 2) * (coleVishkinRounds N + 10) + (coleVishkinRounds N + 10) * 2 ^ (k + 1) =
            (2 * 2 ^ (k + 1) - 2) * (coleVishkinRounds N + 10) := by
          have h1 : 2 ≤ 2 * 2 ^ k := by omega
          have h2 : 2 * 2 ^ (k + 1) - 2 = (2 * 2 ^ k - 2) + 2 ^ (k + 1) := by
            rw [show 2 * 2 ^ (k + 1) = 2 * 2 ^ k + 2 ^ (k + 1) by rw [pow_succ]; ring, Nat.sub_add_comm h1]
          rw [h2]; ring
        rw [hrad] at hloc'
        exact ⟨thinningStage (2 ^ (k + 1)) sel, hloc', heqv', hsp'⟩
  let k : ℕ := Nat.log 2 (q + 1)
  have hk_le : 2 ^ k ≤ q + 1 := Nat.pow_log_le_self 2 (by omega)
  have hk_gt : q + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (q + 1)
  obtain ⟨sel, hloc, heqv, hsp⟩ := hpow k hk_le
  by_cases heq : 2 ^ k = q + 1
  · rw [heq] at hsp
    refine ⟨sel, fun w₁ w₂ z hagree => hloc w₁ w₂ z fun d hd => hagree d ?_, heqv, hsp⟩
    have hle_rad : (2 * 2 ^ k - 2) * (coleVishkinRounds N + 10) ≤ 3 * (q + 1) * (coleVishkinRounds N + 10) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have hr1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hrq : 2 ^ k < q + 1 := by omega
    have hR_eq : q + 1 = min (2 * 2 ^ k) (q + 1) := by
      have : q + 1 ≤ 2 * 2 ^ k := by rw [pow_succ, mul_comm] at hk_gt; omega
      exact (Nat.min_eq_right this).symm
    obtain ⟨hloc', heqv', hsp'⟩ := thinningStage_spec hq hN hr1 hrq hR_eq sel hloc heqv hsp
    refine ⟨thinningStage (q + 1) sel, fun w₁ w₂ z hagree => hloc' w₁ w₂ z fun d hd => hagree d ?_, heqv', hsp'⟩
    have hle_rad : (2 * 2 ^ k - 2) * (coleVishkinRounds N + 10) + (coleVishkinRounds N + 10) * (q + 1) ≤
        3 * (q + 1) * (coleVishkinRounds N + 10) := by
      have h1 : 2 * 2 ^ k - 2 + (q + 1) ≤ 3 * (q + 1) := by omega
      calc (2 * 2 ^ k - 2) * (coleVishkinRounds N + 10) + (coleVishkinRounds N + 10) * (q + 1)
          = (2 * 2 ^ k - 2 + (q + 1)) * (coleVishkinRounds N + 10) := by ring
        _ ≤ 3 * (q + 1) * (coleVishkinRounds N + 10) := Nat.mul_le_mul_right _ h1
    omega

/-- **Compressed Universal Host Embedding Theorem (`V49` §4.1–4.2, Eq. 17):**
    Every `QFree(q)` oriented digraph `F` on `Fin N` (`q ≥ 2`) admits a homomorphism
    `F → hostTower q hq (compressedHostDepth q N)`, where
    `compressedHostDepth q N = 2 min{(N + 3)q, 3(q + 1)(t(N) + 10) + 2q + 1} = O(q(1 + log* N))`! -/
theorem qfree_hom_hostTower_compressed {N q : ℕ} (hq : 2 ≤ q)
    (F : OrientedDigraph N) (hfree : ¬F.hasDirectedCycleLe q) :
    Nonempty (DigraphHom F (hostTower q hq (compressedHostDepth q N))) := by
  unfold compressedHostDepth
  by_cases hbranch : (N + 3) * q ≤ compressedHostRadius q N
  · rw [Nat.min_eq_left hbranch, show 2 * ((N + 3) * q) = 2 * (N + 3) * q by ring]
    exact qfree_hom_hostTower_explicit hq F hfree
  · rw [Nat.min_eq_right (le_of_not_ge hbranch)]
    set Rstar : ℕ := compressedHostRadius q N
    rw [hom_hostTower_iff_isWalkHom hq F (2 * Rstar)]
    by_cases hN : q + 1 ≤ N
    · -- `N ≥ q + 1`: use Cole–Vishkin final selection + gap interpolation!
      obtain ⟨sel, hsel_loc, hsel_eqv, hsel_sp⟩ := exists_final_thinning_selection hq hN
      set p₀ : ℕ := 2 * q + 1
      -- Gap-interpolating color of a `(q + 1)`-spaced selection `s` at site `z`:
      let gapColor (s : ℤ → Bool) (z : ℤ) : Fin p₀ :=
        let dL := ((List.range p₀).find? fun d => s (z - (d : ℕ))).getD 0
        let dU := ((List.range p₀).find? fun d => s (z + (d + 1 : ℕ))).getD 0
        let g : ℕ := dL + dU + 1
        let twoSteps : ℕ := p₀ - g
        let pos : ℕ := if dL ≤ twoSteps then 2 * dL else 2 * twoSteps + (dL - twoSteps)
        ⟨pos % p₀, Nat.mod_lt _ (by dsimp [p₀]; omega)⟩
      -- Locality of `gapColor (sel w)` within `Rstar = 3(q+1)(t(N)+10) + (2q+1)`!
      have hgap_loc : IsLocalOp Rstar (fun w z => gapColor (sel w) z) := by
        intro w₁ w₂ z hagree
        have hsel_eq : ∀ e : ℤ, |e| ≤ (p₀ : ℤ) → sel w₁ (z + e) = sel w₂ (z + e) := fun e he =>
          hsel_loc w₁ w₂ (z + e) fun d hd => by
            rw [add_assoc]; refine hagree (e + d) ?_
            have h1 := abs_add_le e d
            dsimp [Rstar, compressedHostRadius, p₀] at *
            omega
        dsimp only [gapColor]
        have hL : (List.range p₀).find? (fun d => sel w₁ (z - (d : ℕ))) =
            (List.range p₀).find? (fun d => sel w₂ (z - (d : ℕ))) := by
          apply List.find?_congr; intro d hd
          have hd_lt := List.mem_range.mp hd
          have heq := hsel_eq (-(d : ℕ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
          rw [show z - (d : ℕ) = z + -(d : ℕ) by ring, heq]
        have hU : (List.range p₀).find? (fun d => sel w₁ (z + (d + 1 : ℕ))) =
            (List.range p₀).find? (fun d => sel w₂ (z + (d + 1 : ℕ))) := by
          apply List.find?_congr; intro d hd
          have hd_lt := List.mem_range.mp hd
          exact hsel_eq (d + 1 : ℕ) (by rw [abs_of_nonneg (by positivity)]; omega)
        simp only [hL, hU]
      -- Adjacent sites `z, z + 1` in any `q`-distinct word `w` map to an arc of `baseHost q hq`!
      have hgap_step : ∀ (w : ℤ → Fin N), IsQDistinctWord q N w → ∀ z : ℤ,
          (baseHost q hq).adj (gapColor (sel w) z) (gapColor (sel w) (z + 1)) = true := by
        intro w hw z
        have hsp := hsel_sp w hw
        -- Characterize `dL, dU` at any site `x`:
        have hfindL : ∀ x : ℤ,
            let dL := ((List.range p₀).find? fun d => sel w (x - (d : ℕ))).getD 0
            dL < p₀ ∧ sel w (x - (dL : ℕ)) = true ∧ ∀ k : ℕ, k < dL → sel w (x - (k : ℕ)) = false := fun x => by
          obtain ⟨u, hu1, hu2, hus⟩ := hsp.2 (x - (p₀ - 1 : ℕ))
          have hgap_eq : (2 * (q + 1) - 1 : ℤ) = (p₀ : ℤ) := by dsimp [p₀]; omega
          have hex : ∃ d ∈ List.range p₀, sel w (x - (d : ℕ)) = true :=
            ⟨(x - u).toNat, List.mem_range.mpr (by omega), by
              rw [show x - ((x - u).toNat : ℕ) = u by omega]; exact hus⟩
          cases hf : (List.range p₀).find? (fun d => sel w (x - (d : ℕ))) with
          | none =>
              exfalso; obtain ⟨d, hd, hpred⟩ := hex
              have hno := (List.find?_eq_none.mp hf) d hd
              rw [hpred] at hno; exact hno rfl
          | some d =>
              dsimp only [Option.getD_some]
              have hd_mem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
              have hd_ok : sel w (x - (d : ℕ)) = true := (List.find?_eq_some_iff_append.mp hf).1
              refine ⟨hd_mem, hd_ok, fun k hk => ?_⟩
              obtain ⟨_, l1, l2, hsplit, hl1⟩ := List.find?_eq_some_iff_append.mp hf
              have hkl1 : k ∈ l1 := by
                have hmem : k ∈ List.range p₀ := List.mem_range.mpr (by omega)
                rw [hsplit] at hmem
                simp only [List.mem_append, List.mem_cons] at hmem
                rcases hmem with h1 | rfl | h2
                · exact h1
                · omega
                · exfalso
                  have hpw : (l1 ++ d :: l2).Pairwise (· < ·) := hsplit ▸ List.pairwise_lt_range
                  have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 k h2
                  omega
              have hfalse := hl1 k hkl1
              simpa using hfalse
        have hfindU : ∀ x : ℤ,
            let dU := ((List.range p₀).find? fun d => sel w (x + (d + 1 : ℕ))).getD 0
            dU < p₀ ∧ sel w (x + (dU + 1 : ℕ)) = true ∧ ∀ k : ℕ, k < dU → sel w (x + (k + 1 : ℕ)) = false := fun x => by
          obtain ⟨u, hu1, hu2, hus⟩ := hsp.2 (x + 1)
          have hgap_eq : (2 * (q + 1) - 1 : ℤ) = (p₀ : ℤ) := by dsimp [p₀]; omega
          have hex : ∃ d ∈ List.range p₀, sel w (x + (d + 1 : ℕ)) = true :=
            ⟨(u - x - 1).toNat, List.mem_range.mpr (by omega), by
              rw [show x + ((u - x - 1).toNat + 1 : ℕ) = u by omega]; exact hus⟩
          cases hf : (List.range p₀).find? (fun d => sel w (x + (d + 1 : ℕ))) with
          | none =>
              exfalso; obtain ⟨d, hd, hpred⟩ := hex
              have hno := (List.find?_eq_none.mp hf) d hd
              rw [hpred] at hno; exact hno rfl
          | some d =>
              dsimp only [Option.getD_some]
              have hd_mem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
              have hd_ok : sel w (x + (d + 1 : ℕ)) = true := (List.find?_eq_some_iff_append.mp hf).1
              refine ⟨hd_mem, hd_ok, fun k hk => ?_⟩
              obtain ⟨_, l1, l2, hsplit, hl1⟩ := List.find?_eq_some_iff_append.mp hf
              have hkl1 : k ∈ l1 := by
                have hmem : k ∈ List.range p₀ := List.mem_range.mpr (by omega)
                rw [hsplit] at hmem
                simp only [List.mem_append, List.mem_cons] at hmem
                rcases hmem with h1 | rfl | h2
                · exact h1
                · omega
                · exfalso
                  have hpw : (l1 ++ d :: l2).Pairwise (· < ·) := hsplit ▸ List.pairwise_lt_range
                  have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 k h2
                  omega
              have hfalse := hl1 k hkl1
              simpa using hfalse
        let dL1 := ((List.range p₀).find? fun d => sel w (z - (d : ℕ))).getD 0
        let dU1 := ((List.range p₀).find? fun d => sel w (z + (d + 1 : ℕ))).getD 0
        let dL2 := ((List.range p₀).find? fun d => sel w ((z + 1) - (d : ℕ))).getD 0
        let dU2 := ((List.range p₀).find? fun d => sel w ((z + 1) + (d + 1 : ℕ))).getD 0
        have ⟨hL1_lt, hL1_s, hL1_min⟩ : dL1 < p₀ ∧ sel w (z - (dL1 : ℕ)) = true ∧ ∀ k : ℕ, k < dL1 → sel w (z - (k : ℕ)) = false := hfindL z
        have ⟨hU1_lt, hU1_s, hU1_min⟩ : dU1 < p₀ ∧ sel w (z + (dU1 + 1 : ℕ)) = true ∧ ∀ k : ℕ, k < dU1 → sel w (z + (k + 1 : ℕ)) = false := hfindU z
        have ⟨hL2_lt, hL2_s, hL2_min⟩ : dL2 < p₀ ∧ sel w ((z + 1) - (dL2 : ℕ)) = true ∧ ∀ k : ℕ, k < dL2 → sel w ((z + 1) - (k : ℕ)) = false := hfindL (z + 1)
        have ⟨hU2_lt, hU2_s, hU2_min⟩ : dU2 < p₀ ∧ sel w ((z + 1) + (dU2 + 1 : ℕ)) = true ∧ ∀ k : ℕ, k < dU2 → sel w ((z + 1) + (k + 1 : ℕ)) = false := hfindU (z + 1)
        have hg1_ge : q + 1 ≤ dL1 + dU1 + 1 := by
          have := hsp.1 (z - (dL1 : ℕ)) (z + (dU1 + 1 : ℕ)) (by omega) hL1_s hU1_s; omega
        have hg1_le : dL1 + dU1 + 1 ≤ p₀ := by
          by_contra hgt; push Not at hgt
          obtain ⟨u, hu1, hu2, hus⟩ := hsp.2 (z - (dL1 : ℕ) + 1)
          have hgap_eq : (2 * (q + 1) - 1 : ℤ) = (p₀ : ℤ) := by dsimp [p₀]; omega
          by_cases huz : u ≤ z
          · have hlt : (z - u).toNat < dL1 := by omega
            have hf := hL1_min (z - u).toNat hlt
            rw [show z - ((z - u).toNat : ℕ) = u by omega, hus] at hf; cases hf
          · have hlt : (u - z - 1).toNat < dU1 := by omega
            have hf := hU1_min (u - z - 1).toNat hlt
            rw [show z + ((u - z - 1).toNat + 1 : ℕ) = u by omega, hus] at hf; cases hf
        -- Split on whether `z + 1` is itself marked (`dU1 = 0`) or strictly inside the same gap (`dU1 ≥ 1`)!
        let g1 := dL1 + dU1 + 1
        let g2 := dL2 + dU2 + 1
        let pos1 := if dL1 ≤ p₀ - g1 then 2 * dL1 else 2 * (p₀ - g1) + (dL1 - (p₀ - g1))
        let pos2 := if dL2 ≤ p₀ - g2 then 2 * dL2 else 2 * (p₀ - g2) + (dL2 - (p₀ - g2))
        have hpos1_lt : pos1 < p₀ := by dsimp [pos1, g1, p₀] at *; split_ifs <;> omega
        unfold baseHost; rw [decide_eq_true_iff]
        change (pos2 % p₀ + p₀ - pos1 % p₀) % p₀ = 1 ∨ (pos2 % p₀ + p₀ - pos1 % p₀) % p₀ = 2
        by_cases hdU0 : dU1 = 0
        · -- `sel w (z + 1) = true`, so `dL2 = 0`, `pos2 = 0`, and `pos1 ∈ {p₀ - 1, p₀ - 2}`!
          have hdL2_eq : dL2 = 0 := by
            by_contra hne
            have hf := hL2_min 0 (by omega)
            rw [show z + 1 - (0 : ℕ) = z + (0 + 1 : ℕ) by push_cast; ring, ← hdU0, hU1_s] at hf; cases hf
          have hpos2_eq : pos2 = 0 := by dsimp [pos2]; rw [hdL2_eq]; simp
          have hpos1_range : pos1 = p₀ - 1 ∨ pos1 = p₀ - 2 := by
            dsimp [pos1, g1, p₀] at *; split_ifs <;> omega
          rw [hpos2_eq, Nat.zero_mod, Nat.mod_eq_of_lt hpos1_lt]
          rcases hpos1_range with h1 | h2
          · left; rw [h1, show 0 + p₀ - (p₀ - 1) = 1 by omega]; exact Nat.mod_eq_of_lt (by dsimp [p₀]; omega)
          · right; rw [h2, show 0 + p₀ - (p₀ - 2) = 2 by omega]; exact Nat.mod_eq_of_lt (by dsimp [p₀]; omega)
        · -- `z + 1` is NOT marked: `dL2 = dL1 + 1` and `dU2 = dU1 - 1`, so `g2 = g1` and `pos2 - pos1 ∈ {1, 2}`!
          have hnot_z1 : sel w (z + 1) = false := by
            have := hU1_min 0 (by omega); simpa using this
          have hdL2_eq : dL2 = dL1 + 1 := by
            apply le_antisymm
            · by_contra hgt; push Not at hgt
              have hf := hL2_min (dL1 + 1) hgt
              rw [show z + 1 - (dL1 + 1 : ℕ) = z - (dL1 : ℕ) by push_cast; ring, hL1_s] at hf; cases hf
            · by_contra hlt; push Not at hlt
              by_cases hz0 : dL2 = 0
              · have hL2_s' : sel w ((z + 1) - (dL2 : ℕ)) = true := hL2_s
                rw [hz0] at hL2_s'; simp [hnot_z1] at hL2_s'
              · have hf := hL1_min (dL2 - 1) (by omega)
                rw [show z - (dL2 - 1 : ℕ) = z + 1 - (dL2 : ℕ) by zify [show 1 ≤ dL2 by omega]; ring, hL2_s] at hf
                cases hf
          have hdU2_eq : dU2 = dU1 - 1 := by
            apply le_antisymm
            · by_contra hgt; push Not at hgt
              have hf := hU2_min (dU1 - 1) hgt
              rw [show z + 1 + (dU1 - 1 + 1 : ℕ) = z + (dU1 + 1 : ℕ) by zify [show 1 ≤ dU1 by omega]; ring, hU1_s] at hf
              cases hf
            · by_contra hlt; push Not at hlt
              have hf := hU1_min (dU2 + 1) (by omega)
              rw [show z + (dU2 + 1 + 1 : ℕ) = z + 1 + (dU2 + 1 : ℕ) by push_cast; ring, hU2_s] at hf; cases hf
          have hg_eq : g2 = g1 := by dsimp [g1, g2]; omega
          have hpos2_lt : pos2 < p₀ := by dsimp [pos2]; rw [hg_eq, hdL2_eq]; dsimp [g1, p₀] at *; split_ifs <;> omega
          have hstep12 : pos2 = pos1 + 1 ∨ pos2 = pos1 + 2 := by
            dsimp [pos1, pos2]; rw [hg_eq, hdL2_eq]; split_ifs <;> omega
          rw [Nat.mod_eq_of_lt hpos1_lt, Nat.mod_eq_of_lt hpos2_lt]
          rcases hstep12 with h1 | h2
          · left; rw [h1, show pos1 + 1 + p₀ - pos1 = 1 + p₀ by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by dsimp [p₀]; omega)
          · right; rw [h2, show pos1 + 2 + p₀ - pos1 = 2 + p₀ by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by dsimp [p₀]; omega)
      -- Helper: any `WalkK F L` is `q`-distinct by `QFree(q)`!
      have hwalk_qdist : ∀ {L : ℕ} (u : WalkK F L) (i j : Fin (L + 1)),
          i.val < j.val → j.val - i.val ≤ q → u.vert i ≠ u.vert j := by
        intro L u i j hij hle heq
        have hhas : ∀ d : ℕ, ∀ a : ℕ, (ha : a + d < L + 1) →
            F.hasWalk d (u.vert ⟨a, by omega⟩) (u.vert ⟨a + d, ha⟩) := by
          intro d; induction d with
          | zero => intro a _; rfl
          | succ d ihd =>
              intro a ha
              refine ⟨u.vert ⟨a + 1, by omega⟩, u.step ⟨a, by omega⟩, ?_⟩
              have h := ihd (a + 1) (by omega)
              have hfin : (⟨a + 1 + d, by omega⟩ : Fin (L + 1)) = ⟨a + (d + 1), ha⟩ := Fin.ext (by dsimp; omega)
              rwa [hfin] at h
        have hw := hhas (j.val - i.val) i.val (by omega)
        have hj_fin : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (L + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hj_fin, show (⟨i.val, by omega⟩ : Fin (L + 1)) = i from rfl, heq] at hw
        exact hfree ⟨j.val - i.val, by omega, hle, u.vert j, hw⟩
      -- Define `c : WalkK F (2 * Rstar) → Fin p₀` by extending each walk to a bi-infinite word and evaluating at `Rstar`!
      have hext : ∀ u : WalkK F (2 * Rstar),
          ∃ w : ℤ → Fin N, IsQDistinctWord q N w ∧ ∀ i : Fin (2 * Rstar + 1), w (i.val : ℤ) = u.vert i :=
        fun u => extend_finite_qdistinct_word hN u.vert (hwalk_qdist u)
      refine ⟨fun u => gapColor (sel (hext u).choose) (Rstar : ℤ), fun w₁ w₂ ⟨u, h1, h2⟩ => ?_⟩
      obtain ⟨wU, hwU_q, hwU_eq⟩ := extend_finite_qdistinct_word hN u.vert (hwalk_qdist u)
      have hc1 : gapColor (sel (hext w₁).choose) (Rstar : ℤ) = gapColor (sel wU) (Rstar : ℤ) :=
        hgap_loc _ _ (Rstar : ℤ) fun d hd => by
          rw [abs_le] at hd
          have hd_lo : 0 ≤ (Rstar : ℤ) + d := by omega
          have hd_hi : ((Rstar : ℤ) + d).toNat < 2 * Rstar + 1 := by omega
          have h1eq := (hext w₁).choose_spec.2 ⟨((Rstar : ℤ) + d).toNat, hd_hi⟩
          have hUeq := hwU_eq ⟨((Rstar : ℤ) + d).toNat, by omega⟩
          have hz : (((Rstar : ℤ) + d).toNat : ℤ) = (Rstar : ℤ) + d := Int.toNat_of_nonneg hd_lo
          rw [← hz, h1eq, hUeq, h1 ⟨((Rstar : ℤ) + d).toNat, hd_hi⟩]; rfl
      have hc2 : gapColor (sel (hext w₂).choose) (Rstar : ℤ) = gapColor (sel wU) ((Rstar : ℤ) + 1) := by
        let wUshift : ℤ → Fin N := fun z => wU (z + 1)
        have hloc_shift : gapColor (sel wUshift) (Rstar : ℤ) = gapColor (sel wU) ((Rstar : ℤ) + 1) := by
          have hsel_sh : sel wUshift = fun t => sel wU (t + 1) := funext fun t => hsel_eqv wU 1 t
          rw [hsel_sh]; dsimp only [gapColor]
          have hL : (List.range p₀).find? (fun d => sel wU ((Rstar : ℤ) - (d : ℕ) + 1)) =
              (List.range p₀).find? (fun d => sel wU ((Rstar : ℤ) + 1 - (d : ℕ))) := by
            apply List.find?_congr; intro d _; rw [show (Rstar : ℤ) - (d : ℕ) + 1 = (Rstar : ℤ) + 1 - (d : ℕ) by ring]
          have hU : (List.range p₀).find? (fun d => sel wU ((Rstar : ℤ) + (d + 1 : ℕ) + 1)) =
              (List.range p₀).find? (fun d => sel wU ((Rstar : ℤ) + 1 + (d + 1 : ℕ))) := by
            apply List.find?_congr; intro d _; rw [show (Rstar : ℤ) + (d + 1 : ℕ) + 1 = (Rstar : ℤ) + 1 + (d + 1 : ℕ) by ring]
          simp only [hL, hU]
        rw [← hloc_shift]
        exact hgap_loc _ _ (Rstar : ℤ) fun d hd => by
          rw [abs_le] at hd
          have hd_lo : 0 ≤ (Rstar : ℤ) + d := by omega
          have hd_hi : ((Rstar : ℤ) + d).toNat < 2 * Rstar + 1 := by omega
          have h2eq := (hext w₂).choose_spec.2 ⟨((Rstar : ℤ) + d).toNat, hd_hi⟩
          have hUeq := hwU_eq ⟨((Rstar : ℤ) + d).toNat + 1, by omega⟩
          have hz : (((Rstar : ℤ) + d).toNat : ℤ) = (Rstar : ℤ) + d := Int.toNat_of_nonneg hd_lo
          dsimp [wUshift]
          rw [← hz, h2eq, show (((Rstar : ℤ) + d).toNat : ℤ) + 1 = ((((Rstar : ℤ) + d).toNat + 1 : ℕ) : ℤ) by push_cast; ring,
            hUeq, h2 ⟨((Rstar : ℤ) + d).toNat, hd_hi⟩]; rfl
      dsimp only; rw [hc1, hc2]; exact hgap_step wU hwU_q (Rstar : ℤ)
    · -- `N ≤ q`: NO walk of length `2 * Rstar ≥ q` can exist in a `QFree(q)` digraph (by pigeonhole)!
      refine ⟨fun _ => 0, fun w₁ _ _ => ?_⟩
      exfalso
      -- `w₁.vert : Fin (2 * Rstar + 1) → Fin N` with `N ≤ q < 2 * Rstar + 1`, wait:
      -- take the first `q + 1` vertices `Fin (q + 1) → Fin N` -> pigeonhole gives a cycle of length `≤ q`!
      have hcard : Fintype.card (Fin N) < Fintype.card (Fin (q + 1)) := by simp; omega
      obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun t : Fin (q + 1) => w₁.vert ⟨t.val, by dsimp [Rstar, compressedHostRadius]; omega⟩) hcard
      have hhas : ∀ d a : ℕ, (ha : a + d < 2 * Rstar + 1) →
          F.hasWalk d (w₁.vert ⟨a, by omega⟩) (w₁.vert ⟨a + d, ha⟩) := by
        intro d; induction d with
        | zero => intro a _; rfl
        | succ d ihd =>
            intro a ha
            refine ⟨w₁.vert ⟨a + 1, by omega⟩, w₁.step ⟨a, by omega⟩, ?_⟩
            have h := ihd (a + 1) (by omega)
            have hfin : (⟨a + 1 + d, by omega⟩ : Fin (2 * Rstar + 1)) = ⟨a + (d + 1), ha⟩ := Fin.ext (by dsimp; omega)
            rwa [hfin] at h
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hw := hhas (j.val - i.val) i.val (by dsimp [Rstar, compressedHostRadius]; omega)
        have hfin : (⟨i.val + (j.val - i.val), by dsimp [Rstar, compressedHostRadius]; omega⟩ : Fin (2 * Rstar + 1)) =
            ⟨j.val, by dsimp [Rstar, compressedHostRadius]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, ← heq] at hw
        exact hfree ⟨j.val - i.val, by omega, by omega, w₁.vert ⟨i.val, by dsimp [Rstar, compressedHostRadius]; omega⟩, hw⟩
      · have hw := hhas (i.val - j.val) j.val (by dsimp [Rstar, compressedHostRadius]; omega)
        have hfin : (⟨j.val + (i.val - j.val), by dsimp [Rstar, compressedHostRadius]; omega⟩ : Fin (2 * Rstar + 1)) =
            ⟨i.val, by dsimp [Rstar, compressedHostRadius]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin, heq] at hw
        exact hfree ⟨i.val - j.val, by omega, by omega, w₁.vert ⟨j.val, by dsimp [Rstar, compressedHostRadius]; omega⟩, hw⟩

/-! ### Part 2 — Fixed-Depth Non-Embeddability Obstruction (`V49` §4.3) -/

/-- Iterated base-2 power tower `B_0(t) = t`, `B_{j+1}(t) = 2^{B_j(t)}` (`V49` §§3.4, 4.3). -/
def properColorTower : ℕ → ℕ → ℕ
  | 0, t => t
  | j + 1, t => 2 ^ properColorTower j t

/-- **Line-Graph Proper-Coloring Pullback (`V49` §3.4 / §4.3):**
    A proper `t`-coloring of `lineDigraph G` yields a proper `2^t`-coloring of `G` via sets
    of outgoing arc colors! -/
theorem lineDigraph_properColor_pullback {n t : ℕ} (G : OrientedDigraph n)
    (f : Fin (arcCard G) → Fin t)
    (hf : ∀ a b : Fin (arcCard G), (lineDigraph G).adj a b = true → f a ≠ f b) :
    ∃ g : Fin n → Fin (2 ^ t), ∀ u v : Fin n, G.adj u v = true → g u ≠ g v := by
  let eA : Fin (arcCard G) ≃ ArcType G := (Fintype.equivFin (ArcType G)).symm
  let eS : Finset (Fin t) ≃ Fin (2 ^ t) :=
    (Fintype.equivFin (Finset (Fin t))).trans (finCongr (by simp))
  let outCols (u : Fin n) : Finset (Fin t) :=
    (Finset.univ.filter fun a : Fin (arcCard G) => (eA a).1.1 = u).image f
  refine ⟨fun u => eS (outCols u), fun u v huv heq => ?_⟩
  have hset : outCols u = outCols v := eS.injective heq
  let a0 : Fin (arcCard G) := eA.symm ⟨(u, v), huv⟩
  have ha0_mem : f a0 ∈ outCols u :=
    Finset.mem_image.mpr ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a0]⟩, rfl⟩
  rw [hset] at ha0_mem
  obtain ⟨b0, hb0_mem, hb0_eq⟩ := Finset.mem_image.mp ha0_mem
  have hb0_src : (eA b0).1.1 = v := (Finset.mem_filter.mp hb0_mem).2
  have hadj_L : (lineDigraph G).adj a0 b0 = true := by
    unfold lineDigraph; rw [decide_eq_true_iff]
    change (eA a0).1.2 = (eA b0).1.1
    rw [hb0_src]; simp [a0]
  exact hf a0 b0 hadj_L hb0_eq.symm

/-- Iterated walk-coloring pullback: if `WalkK G m` admits a proper `t`-coloring on shifts,
    then `G` admits a proper `(properColorTower m t)`-coloring! -/
theorem walkShift_properColor_pullback :
    ∀ (m : ℕ) {n t : ℕ} (G : OrientedDigraph n) (c : WalkK G m → Fin t),
      (∀ w₁ w₂ : WalkK G m, IsWalkShift w₁ w₂ → c w₁ ≠ c w₂) →
      ∃ g : Fin n → Fin (properColorTower m t), ∀ u v : Fin n, G.adj u v = true → g u ≠ g v
  | 0, _, _, G, c, hc =>
      ⟨fun u => c ⟨fun _ => u, fun i => Fin.elim0 i⟩, fun u v huv =>
        hc ⟨fun _ => u, fun i => Fin.elim0 i⟩ ⟨fun _ => v, fun i => Fin.elim0 i⟩
          ⟨⟨fun i => if i.val = 0 then u else v, fun i => by fin_cases i; simpa using huv⟩,
            fun i => by fin_cases i; rfl, fun i => by fin_cases i; rfl⟩⟩
  | m + 1, n, t, G, c, hc => by
      let eA : Fin (arcCard G) ≃ ArcType G := (Fintype.equivFin (ArcType G)).symm
      let ofLine (w : WalkK (lineDigraph G) m) : WalkK G (m + 1) :=
        { vert := fun i =>
            if h : i.val < m + 1 then (eA (w.vert ⟨i.val, h⟩)).1.1
            else (eA (w.vert ⟨m, Nat.lt_succ_self m⟩)).1.2
          step := fun i => by
            by_cases h1 : i.val + 1 < m + 1
            · simp only [Fin.val_castSucc, Fin.val_succ, show i.val < m + 1 by omega, h1, ↓reduceDIte]
              have hst := w.step ⟨i.val, by omega⟩
              unfold lineDigraph at hst; rw [decide_eq_true_iff] at hst
              have hcs : (⟨i.val, by omega⟩ : Fin m).castSucc = ⟨i.val, by omega⟩ := rfl
              have hsc : (⟨i.val, by omega⟩ : Fin m).succ = ⟨i.val + 1, h1⟩ := Fin.ext (by simp)
              rw [hcs, hsc] at hst
              change G.adj (eA (w.vert ⟨i.val, _⟩)).1.1 (eA (w.vert ⟨i.val + 1, h1⟩)).1.1 = true
              rw [← hst]; exact (eA (w.vert ⟨i.val, by omega⟩)).2
            · have hit : i.val = m := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, hit, show m < m + 1 by omega,
                show ¬(m + 1 < m + 1) by omega, ↓reduceDIte]
              exact (eA (w.vert ⟨m, Nat.lt_succ_self m⟩)).2 }
      have hcL : ∀ w₁ w₂ : WalkK (lineDigraph G) m, IsWalkShift w₁ w₂ → c (ofLine w₁) ≠ c (ofLine w₂) := by
        intro w₁ w₂ ⟨w, h1, h2⟩
        refine hc (ofLine w₁) (ofLine w₂) ⟨{
          vert := fun i =>
            if h : i.val < m + 2 then (eA (w.vert ⟨i.val, h⟩)).1.1
            else (eA (w.vert ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)).1.2
          step := fun i => by
            by_cases h1' : i.val + 1 < m + 2
            · simp only [Fin.val_castSucc, Fin.val_succ, show i.val < m + 2 by omega, h1', ↓reduceDIte]
              have hst := w.step ⟨i.val, by omega⟩
              unfold lineDigraph at hst; rw [decide_eq_true_iff] at hst
              have hcs : (⟨i.val, by omega⟩ : Fin (m + 1)).castSucc = ⟨i.val, by omega⟩ := rfl
              have hsc : (⟨i.val, by omega⟩ : Fin (m + 1)).succ = ⟨i.val + 1, h1'⟩ := Fin.ext (by simp)
              rw [hcs, hsc] at hst
              change G.adj (eA (w.vert ⟨i.val, _⟩)).1.1 (eA (w.vert ⟨i.val + 1, h1'⟩)).1.1 = true
              rw [← hst]; exact (eA (w.vert ⟨i.val, by omega⟩)).2
            · have hit : i.val = m + 1 := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, hit, show m + 1 < m + 2 by omega,
                show ¬(m + 2 < m + 2) by omega, ↓reduceDIte]
              exact (eA (w.vert ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)).2 }, fun i => ?_, fun i => ?_⟩
        · dsimp [ofLine]
          by_cases hi : i.val < m + 1
          · simp only [hi, show i.val < m + 2 by omega, ↓reduceDIte]
            exact congrArg (fun a => (eA a).1.1) (h1 ⟨i.val, hi⟩)
          · have hit : i.val = m + 1 := by omega
            simp only [hi, show i.val < m + 2 by omega, ↓reduceDIte]
            have hst := w.step ⟨m, Nat.lt_succ_self m⟩
            unfold lineDigraph at hst; rw [decide_eq_true_iff] at hst
            have he1 := congrArg (fun a => (eA a).1.2) (h1 ⟨m, Nat.lt_succ_self m⟩)
            have hcs : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc = ⟨m, by omega⟩ := rfl
            have hsc : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = ⟨i.val, by omega⟩ := Fin.ext (by simp [hit])
            rw [hcs, hsc] at hst; exact he1.trans hst
        · dsimp [ofLine]
          by_cases hi : i.val < m + 1
          · simp only [hi, show i.val + 1 < m + 2 by omega, ↓reduceDIte]
            exact congrArg (fun a => (eA a).1.1) (h2 ⟨i.val, hi⟩)
          · have hit : i.val = m + 1 := by omega
            simp only [hi, show ¬(i.val + 1 < m + 2) by omega, ↓reduceDIte]
            exact congrArg (fun a => (eA a).1.2) (h2 ⟨m, Nat.lt_succ_self m⟩)
      obtain ⟨fL, hfL⟩ := walkShift_properColor_pullback m (lineDigraph G) (fun w => c (ofLine w)) hcL
      exact lineDigraph_properColor_pullback G fL hfL

private lemma walkK_ext_eq {n L : ℕ} {D : OrientedDigraph n} {w₁ w₂ : WalkK D L}
    (h : w₁.vert = w₂.vert) : w₁ = w₂ := by
  cases w₁; cases w₂; cases h; rfl

private lemma div_lt_of_lt_mul_left {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

private def fdBaseH (a : ℕ) (_ha : 2 ≤ a) : OrientedDigraph (3 * (a - 1) + 1) :=
  let m₀ := 3 * (a - 1) + 1
  { adj := fun u v => decide (1 ≤ (v.val + m₀ - u.val) % m₀ ∧ (v.val + m₀ - u.val) % m₀ ≤ a - 1)
    irrefl := fun u => by
      rw [decide_eq_false_iff_not]
      have : (u.val + m₀ - u.val) % m₀ = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
      omega
    antisymm := fun u v huv => by
      rw [decide_eq_true_iff] at huv
      rw [decide_eq_false_iff_not]; intro hvu
      have hu := u.isLt; have hv := v.isLt
      have hsum : ((v.val + m₀ - u.val) % m₀ + (u.val + m₀ - v.val) % m₀) % m₀ = 0 := by
        rw [← Nat.add_mod]
        have : (v.val + m₀ - u.val) + (u.val + m₀ - v.val) = 2 * m₀ := by omega
        rw [this, show 2 * m₀ = m₀ * 2 by ring, Nat.mul_mod_right]
      have hlt : (v.val + m₀ - u.val) % m₀ + (u.val + m₀ - v.val) % m₀ < m₀ := by
        dsimp [m₀] at huv hvu ⊢; omega
      rw [Nat.mod_eq_of_lt hlt] at hsum; omega }

private def fdVertEquiv (a r : ℕ) :
    Fin ((3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1))) ≃
      Fin (3 * (a - 1) + 1) × Fin (1 + (a - 1) * (r - 1)) :=
  finProdFinEquiv.symm

private def fdMainV (a r : ℕ) (u : Fin (3 * (a - 1) + 1)) :
    Fin ((3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1))) :=
  (fdVertEquiv a r).symm (u, ⟨0, by omega⟩)

private def fdSubV (a r : ℕ) (u : Fin (3 * (a - 1) + 1)) (s : Fin (a - 1)) (t : Fin (r - 1)) :
    Fin ((3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1))) :=
  (fdVertEquiv a r).symm (u, ⟨1 + s.val * (r - 1) + t.val, by
    have hs := s.isLt; have ht := t.isLt
    have h1 : (s.val + 1) * (r - 1) ≤ (a - 1) * (r - 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith⟩)

private def fdAdv (a : ℕ) (u : Fin (3 * (a - 1) + 1)) (s : Fin (a - 1)) : Fin (3 * (a - 1) + 1) :=
  ⟨(u.val + (s.val + 1)) % (3 * (a - 1) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def fdIsSubEdge (a r : ℕ) (hr : 2 ≤ r)
    (x y : Fin ((3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1)))) : Prop :=
  ∃ (u : Fin (3 * (a - 1) + 1)) (s : Fin (a - 1)),
    (x = fdMainV a r u ∧ y = fdSubV a r u s ⟨0, by omega⟩) ∨
    (∃ (t : Fin (r - 1)) (ht : t.val + 1 < r - 1),
      x = fdSubV a r u s t ∧ y = fdSubV a r u s ⟨t.val + 1, ht⟩) ∨
    (x = fdSubV a r u s ⟨r - 2, by omega⟩ ∧ y = fdMainV a r (fdAdv a u s))

private lemma fdMainV_ne_fdSubV (a r : ℕ) (u u' : Fin (3 * (a - 1) + 1))
    (s : Fin (a - 1)) (t : Fin (r - 1)) : fdMainV a r u ≠ fdSubV a r u' s t := by
  intro h
  have h1 := congrArg (fun z => (fdVertEquiv a r z).2.val) h
  simp [fdMainV, fdSubV] at h1; omega

private lemma fdMainV_inj (a r : ℕ) : Function.Injective (fdMainV a r) := by
  intro u u' h
  have h1 := congrArg (fdVertEquiv a r) h
  simp only [fdMainV, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
  exact h1.1

private lemma fdSubV_inj (a r : ℕ) (_hr : 2 ≤ r)
    {u u' : Fin (3 * (a - 1) + 1)} {s s' : Fin (a - 1)} {t t' : Fin (r - 1)}
    (h : fdSubV a r u s t = fdSubV a r u' s' t') : u = u' ∧ s = s' ∧ t = t' := by
  have h1 := congrArg (fdVertEquiv a r) h
  simp only [fdSubV, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
  have hval := congrArg Fin.val h1.2; dsimp at hval
  have hr1 : 0 < r - 1 := by omega
  have hdiv : s.val = s'.val := by
    have d1 : (s.val * (r - 1) + t.val) / (r - 1) = s.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr1, Nat.div_eq_of_lt t.isLt, zero_add]
    have d2 : (s'.val * (r - 1) + t'.val) / (r - 1) = s'.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr1, Nat.div_eq_of_lt t'.isLt, zero_add]
    rw [← d1, ← d2]; congr 1; omega
  have hrem : t.val = t'.val := by rw [hdiv] at hval; omega
  exact ⟨h1.1, Fin.ext hdiv, Fin.ext hrem⟩

private lemma fdAdv_ne_self (a : ℕ) (u : Fin (3 * (a - 1) + 1)) (s : Fin (a - 1)) :
    fdAdv a u s ≠ u := by
  intro hmv
  have hval := congrArg Fin.val hmv; dsimp [fdAdv] at hval
  have hu_lt := u.isLt; have hs_lt := s.isLt
  by_cases hlt : u.val + (s.val + 1) < 3 * (a - 1) + 1
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show u.val + (s.val + 1) = (u.val + (s.val + 1) - (3 * (a - 1) + 1)) + (3 * (a - 1) + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega

private noncomputable def fdSubF (a r : ℕ) (hr : 2 ≤ r) :
    OrientedDigraph ((3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1))) :=
  { adj := fun x y => by classical exact decide (fdIsSubEdge a r hr x y)
    irrefl := fun x => by
      classical
      rw [decide_eq_false_iff_not]; rintro ⟨u, s, ⟨h1, h2⟩ | ⟨t, _, h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact fdMainV_ne_fdSubV a r u u s ⟨0, by omega⟩ (h1.symm.trans h2)
      · have ⟨_, _, ht⟩ := fdSubV_inj a r hr (h1.symm.trans h2)
        have := congrArg Fin.val ht; dsimp at this; omega
      · exact fdMainV_ne_fdSubV a r _ _ _ _ (h2.symm.trans h1)
    antisymm := fun x y hxy => by
      classical
      rw [decide_eq_true_iff] at hxy
      rw [decide_eq_false_iff_not]; intro hyx
      rcases hxy with ⟨u, s, ⟨hx, hy⟩ | ⟨t, ht, hx, hy⟩ | ⟨hx, hy⟩⟩ <;>
      rcases hyx with ⟨u', s', ⟨hy', hx'⟩ | ⟨t', ht', hy', hx'⟩ | ⟨hy', hx'⟩⟩
      · exact fdMainV_ne_fdSubV a r _ _ _ _ (hy'.symm.trans hy)
      · exact fdMainV_ne_fdSubV a r _ _ _ _ (hx.symm.trans hx')
      · have ⟨hu, hs, _⟩ := fdSubV_inj a r hr (hy.symm.trans hy')
        subst hu; subst hs
        exact fdAdv_ne_self a u s (fdMainV_inj a r (hx.symm.trans hx')).symm
      · exact fdMainV_ne_fdSubV a r _ _ _ _ (hy'.symm.trans hy)
      · have ⟨_, _, h1⟩ := fdSubV_inj a r hr (hy.symm.trans hy')
        have ⟨_, _, h2⟩ := fdSubV_inj a r hr (hx.symm.trans hx')
        have v1 := congrArg Fin.val h1; have v2 := congrArg Fin.val h2; dsimp at v1 v2; omega
      · exact fdMainV_ne_fdSubV a r _ _ _ _ (hx'.symm.trans hx)
      · have ⟨hu, hs, _⟩ := fdSubV_inj a r hr (hx.symm.trans hx')
        subst hu; subst hs
        exact fdAdv_ne_self a u s (fdMainV_inj a r (hy.symm.trans hy'))
      · exact fdMainV_ne_fdSubV a r _ _ _ _ (hy.symm.trans hy')
      · exact fdMainV_ne_fdSubV a r _ _ _ _ (hy.symm.trans hy') }

private lemma fdSubF_adj_iff (a r : ℕ) (hr : 2 ≤ r)
    (x y : Fin ((3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1)))) :
    (fdSubF a r hr).adj x y = true ↔ fdIsSubEdge a r hr x y := by
  classical
  simp [fdSubF]

private def fdEdgeS (a : ℕ) (ha : 2 ≤ a) (u v : Fin (3 * (a - 1) + 1))
    (huv : (fdBaseH a ha).adj u v = true) : Fin (a - 1) :=
  ⟨(v.val + (3 * (a - 1) + 1) - u.val) % (3 * (a - 1) + 1) - 1, by
    dsimp [fdBaseH] at huv; rw [decide_eq_true_iff] at huv; omega⟩

private lemma fdAdv_fdEdgeS (a : ℕ) (ha : 2 ≤ a) (u v : Fin (3 * (a - 1) + 1))
    (huv : (fdBaseH a ha).adj u v = true) : fdAdv a u (fdEdgeS a ha u v huv) = v := by
  dsimp [fdBaseH] at huv; rw [decide_eq_true_iff] at huv
  apply Fin.ext; dsimp [fdAdv, fdEdgeS]
  have hu := u.isLt; have hv := v.isLt
  have h1 : (v.val + (3 * (a - 1) + 1) - u.val) % (3 * (a - 1) + 1) - 1 + 1 =
      (v.val + (3 * (a - 1) + 1) - u.val) % (3 * (a - 1) + 1) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show u.val + (v.val + (3 * (a - 1) + 1) - u.val) = v.val + (3 * (a - 1) + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private def fdEdgeStepVert (a r : ℕ) (ha : 2 ≤ a) (hr : 2 ≤ r)
    (u v : Fin (3 * (a - 1) + 1)) (huv : (fdBaseH a ha).adj u v = true) (t : Fin (r + 1)) :
    Fin ((3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1))) :=
  if t.val = 0 then fdMainV a r u
  else if ht : t.val < r then fdSubV a r u (fdEdgeS a ha u v huv) ⟨t.val - 1, by omega⟩
  else fdMainV a r v

private lemma fdEdgeStepVert_congr (a r : ℕ) (ha : 2 ≤ a) (hr : 2 ≤ r)
    {u₁ u₂ v₁ v₂ : Fin (3 * (a - 1) + 1)}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h1 : (fdBaseH a ha).adj u₁ v₁ = true) (h2 : (fdBaseH a ha).adj u₂ v₂ = true)
    {t₁ t₂ : Fin (r + 1)} (ht : t₁ = t₂) :
    fdEdgeStepVert a r ha hr u₁ v₁ h1 t₁ = fdEdgeStepVert a r ha hr u₂ v₂ h2 t₂ := by
  subst hu; subst hv; subst ht; rfl

private lemma fdEdgeStepVert_adj (a r : ℕ) (ha : 2 ≤ a) (hr : 2 ≤ r)
    (u v : Fin (3 * (a - 1) + 1)) (huv : (fdBaseH a ha).adj u v = true) (t : Fin r) :
    (fdSubF a r hr).adj (fdEdgeStepVert a r ha hr u v huv t.castSucc)
      (fdEdgeStepVert a r ha hr u v huv t.succ) = true := by
  rw [fdSubF_adj_iff]
  refine ⟨u, fdEdgeS a ha u v huv, ?_⟩
  dsimp [fdEdgeStepVert]
  by_cases h0 : t.val = 0
  · left
    rw [ite_eq_left h0, dite_eq_left (show t.val + 1 < r by omega)]
    exact ⟨rfl, by congr 1; exact Fin.ext (by dsimp; omega)⟩
  · by_cases hlast : t.val + 1 < r
    · right; left
      rw [ite_eq_right h0, dite_eq_left t.isLt, dite_eq_left hlast]
      exact ⟨⟨t.val - 1, by omega⟩, by dsimp; omega, rfl, by congr 1; exact Fin.ext (by dsimp; omega)⟩
    · right; right
      have ht : t.val = r - 1 := by omega
      rw [ite_eq_right h0, dite_eq_left t.isLt, dite_eq_right (show ¬(t.val + 1 < r) by omega)]
      exact ⟨by congr 1; exact Fin.ext (by dsimp; omega), (fdAdv_fdEdgeS a ha u v huv).symm ▸ rfl⟩

private def fdExpWalk (a r : ℕ) (ha : 2 ≤ a) (hr : 2 ≤ r) {L : ℕ}
    (w : WalkK (fdBaseH a ha) L) : WalkK (fdSubF a r hr) (L * r) :=
  { vert := fun i =>
      if hne : i.val = L * r then fdMainV a r (w.vert ⟨L, Nat.lt_succ_self L⟩)
      else
        let blk : Fin L := ⟨i.val / r, div_lt_of_lt_mul_left (by omega)⟩
        let off : Fin (r + 1) := ⟨i.val % r, lt_trans (Nat.mod_lt _ (by omega)) (Nat.lt_succ_self r)⟩
        fdEdgeStepVert a r ha hr (w.vert blk.castSucc) (w.vert blk.succ) (w.step blk) off
    step := fun i => by
      have hi_lt : i.val < L * r := i.isLt
      have hi_ne : i.val ≠ L * r := by omega
      let blk : Fin L := ⟨i.val / r, div_lt_of_lt_mul_left hi_lt⟩
      let off : Fin r := ⟨i.val % r, Nat.mod_lt _ (by omega)⟩
      simp only [Fin.val_castSucc, Fin.val_succ, hi_ne, ↓reduceDIte]
      by_cases hwrap : i.val % r + 1 < r
      · have hne2 : i.val + 1 ≠ L * r := by
          have := Nat.div_add_mod i.val r
          have hbl := blk.isLt; dsimp [blk] at hbl; nlinarith
        have hdiv : (i.val + 1) / r = i.val / r := by
          have hdm := Nat.div_add_mod i.val r
          have h1 : i.val + 1 = (i.val % r + 1) + r * (i.val / r) := by linarith
          rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < r), Nat.div_eq_of_lt hwrap, zero_add]
        have hmod : (i.val + 1) % r = i.val % r + 1 := by
          have hdm := Nat.div_add_mod i.val r
          have h1 : i.val + 1 = (i.val % r + 1) + r * (i.val / r) := by linarith
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
        simp only [hne2, ↓reduceDIte]
        have hstep := fdEdgeStepVert_adj a r ha hr (w.vert blk.castSucc) (w.vert blk.succ) (w.step blk) off
        have hcongr : fdEdgeStepVert a r ha hr
            (w.vert (⟨(i.val + 1) / r, div_lt_of_lt_mul_left (by omega)⟩ : Fin L).castSucc)
            (w.vert (⟨(i.val + 1) / r, div_lt_of_lt_mul_left (by omega)⟩ : Fin L).succ)
            (w.step ⟨(i.val + 1) / r, div_lt_of_lt_mul_left (by omega)⟩)
            ⟨(i.val + 1) % r, lt_trans (Nat.mod_lt _ (by omega)) (Nat.lt_succ_self r)⟩ =
            fdEdgeStepVert a r ha hr (w.vert blk.castSucc) (w.vert blk.succ) (w.step blk) off.succ :=
          fdEdgeStepVert_congr a r ha hr
            (congrArg w.vert (Fin.ext (by dsimp [blk]; exact hdiv)))
            (congrArg w.vert (Fin.ext (by dsimp [blk]; omega)))
            _ _ (Fin.ext (by dsimp [off]; exact hmod))
        rw [hcongr]; exact hstep
      · have hrem' : i.val % r + 1 = r := by have := Nat.mod_lt i.val (by omega : 0 < r); omega
        have hstep := fdEdgeStepVert_adj a r ha hr (w.vert blk.castSucc) (w.vert blk.succ) (w.step blk) off
        have hsr : off.succ = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp [off]; omega)
        rw [hsr] at hstep
        have htarget : fdEdgeStepVert a r ha hr (w.vert blk.castSucc) (w.vert blk.succ) (w.step blk)
            ⟨r, Nat.lt_succ_self r⟩ = fdMainV a r (w.vert blk.succ) := by
          dsimp [fdEdgeStepVert]; simp [show ¬(r = 0) by omega]
        rw [htarget] at hstep
        by_cases hlast : i.val + 1 = L * r
        · simp only [hlast, ↓reduceDIte]
          have hbl_eq : blk.succ = ⟨L, Nat.lt_succ_self L⟩ := by
            apply Fin.ext; dsimp [blk]
            have hdm := Nat.div_add_mod i.val r; nlinarith
          have hmv : fdMainV a r (w.vert blk.succ) = fdMainV a r (w.vert ⟨L, Nat.lt_succ_self L⟩) :=
            congrArg (fun x => fdMainV a r (w.vert x)) hbl_eq
          rwa [hmv] at hstep
        · simp only [hlast, ↓reduceDIte]
          have hdiv : (i.val + 1) / r = i.val / r + 1 := by
            have hdm := Nat.div_add_mod i.val r
            have h1 : i.val + 1 = r * (i.val / r + 1) := by nlinarith
            rw [h1, Nat.mul_div_right _ (by omega : 0 < r)]
          have hmod : (i.val + 1) % r = 0 := by
            have hdm := Nat.div_add_mod i.val r
            have h1 : i.val + 1 = r * (i.val / r + 1) := by nlinarith
            rw [h1, Nat.mul_mod_right]
          have hv0 : fdEdgeStepVert a r ha hr
              (w.vert (⟨(i.val + 1) / r, div_lt_of_lt_mul_left (by omega)⟩ : Fin L).castSucc)
              (w.vert (⟨(i.val + 1) / r, div_lt_of_lt_mul_left (by omega)⟩ : Fin L).succ)
              (w.step ⟨(i.val + 1) / r, div_lt_of_lt_mul_left (by omega)⟩)
              ⟨(i.val + 1) % r, lt_trans (Nat.mod_lt _ (by omega)) (Nat.lt_succ_self r)⟩ =
              fdMainV a r (w.vert blk.succ) := by
            dsimp [fdEdgeStepVert]; simp only [hmod, ↓reduceIte]
            congr 2; exact Fin.ext (by dsimp [blk]; exact hdiv)
          rw [hv0]; exact hstep }

private def subWalkK {n L k : ℕ} {D : OrientedDigraph n} (w : WalkK D L)
    (off : ℕ) (h : off + k ≤ L) : WalkK D k where
  vert i := w.vert ⟨off + i.val, by omega⟩
  step i := by
    have hs := w.step ⟨off + i.val, by omega⟩
    have hc1 : (⟨off + i.val, by omega⟩ : Fin L).castSucc = ⟨off + i.val, by omega⟩ := rfl
    have hc2 : (⟨off + i.val, by omega⟩ : Fin L).succ = ⟨off + (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hc1, hc2] at hs

private lemma subWalkK_isWalkShift {n L k : ℕ} {D : OrientedDigraph n} (w : WalkK D L)
    (off : ℕ) (h : off + 1 + k ≤ L) :
    IsWalkShift (subWalkK w off (by omega)) (subWalkK w (off + 1) h) := by
  refine ⟨subWalkK w off (by omega : off + (k + 1) ≤ L), fun _ => rfl, fun i => ?_⟩
  dsimp [subWalkK]; congr 1; exact Fin.ext (by dsimp; omega)

/-- **Fixed-Depth Non-Embeddability Obstruction (`V49` §4.3):**
    For every `q ≥ 3` and `a ≥ 2`, with `r = (q + 1) / 2` (`= ⌈q/2⌉`) and
    `N = (3 * (a - 1) + 1) * (1 + (a - 1) * (r - 1))`, there exists an explicit strongly connected
    `QFree(q)` oriented digraph `F` on `Fin N` such that ANY homomorphism
    `F → hostTower q (Nat.le_of_succ_le hq) k` forces `a ≤ properColorTower ((k + r - 1) / r) 5`!
    In particular, no fixed depth `k` can embed all strongly connected `QFree(q)` digraphs,
    and the required depth grows at least as `r * (log* a - O(1))`, matching `qfree_hom_hostTower_compressed`! -/
theorem fixed_depth_non_embeddability {q a : ℕ} (hq : 3 ≤ q) (ha : 2 ≤ a) :
    let r : ℕ := (q + 1) / 2
    let m₀ : ℕ := 3 * (a - 1) + 1
    let N : ℕ := m₀ * (1 + (a - 1) * (r - 1))
    ∃ F : OrientedDigraph N,
      (∀ u v : Fin N, ∃ t : ℕ, 1 ≤ t ∧ F.hasWalk t u v) ∧
      ¬F.hasDirectedCycleLe q ∧
      ∀ k : ℕ, Nonempty (DigraphHom F (hostTower q (Nat.le_of_succ_le hq) k)) →
        a ≤ properColorTower ((k + r - 1) / r) 5 := by
  intro r m₀ N
  have hq2 : 2 ≤ q := Nat.le_of_succ_le hq
  have hr_ge2 : 2 ≤ r := by dsimp [r]; omega
  have h4r_gt : q < 4 * r := by dsimp [r]; omega
  have hm₀_ge4 : 4 ≤ m₀ := by dsimp [m₀]; omega
  let H : OrientedDigraph m₀ := fdBaseH a ha
  let F : OrientedDigraph N := fdSubF a r hr_ge2
  refine ⟨F, ?_, ?_, ?_⟩
  · -- (1) Strong connectivity of `F`: every vertex reaches a `fdMainV`, `fdMainV` cycles by `+1`, and `fdMainV` reaches every `fdSubV`!
    have hmain_step : ∀ u : Fin m₀,
        F.hasWalk r (fdMainV a r u) (fdMainV a r ⟨(u.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩) := fun u => by
      have hwalk_from : ∀ d : ℕ, (hd : d ≤ r) →
          F.hasWalk (r - d)
            (if d = 0 then fdMainV a r u
             else if hlt : d < r then fdSubV a r u ⟨0, by omega⟩ ⟨d - 1, by omega⟩
             else fdMainV a r ⟨(u.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩)
            (fdMainV a r ⟨(u.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩) := by
        intro d
        -- Induct on `t = r - d`!
        suffices ∀ t : ℕ, (ht : t ≤ r) →
            F.hasWalk t
              (if r - t = 0 then fdMainV a r u
               else if hlt : r - t < r then fdSubV a r u ⟨0, by omega⟩ ⟨r - t - 1, by omega⟩
               else fdMainV a r ⟨(u.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩)
              (fdMainV a r ⟨(u.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩) by
          intro hd
          have h := this (r - d) (by omega)
          have hsub : r - (r - d) = d := by omega
          simpa only [hsub] using h
        intro t; induction t with
        | zero =>
            intro _; simp only [Nat.sub_zero, show ¬(r = 0) by omega, lt_irrefl, ↓reduceIte, ↓reduceDIte]; rfl
        | succ t iht =>
            intro ht
            have hprev := iht (by omega)
            by_cases ht0 : t = 0
            · subst ht0
              have h1 : r - 1 ≠ 0 := by omega
              have h2 : r - 1 < r := by omega
              simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
              refine ⟨fdMainV a r ⟨(u.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩, ?_, rfl⟩
              rw [fdSubF_adj_iff]
              exact ⟨u, ⟨0, by omega⟩, Or.inr (Or.inr ⟨by congr 1, rfl⟩)⟩
            · by_cases htop : t + 1 = r
              · have h0 : r - (t + 1) = 0 := by omega
                have h1 : r - t ≠ 0 := by omega
                have h2 : r - t < r := by omega
                simp only [h0, ↓reduceIte]
                simp only [h1, h2, ↓reduceIte, ↓reduceDIte] at hprev
                refine ⟨fdSubV a r u ⟨0, by omega⟩ ⟨r - t - 1, by omega⟩, ?_, hprev⟩
                rw [fdSubF_adj_iff]
                refine ⟨u, ⟨0, by omega⟩, Or.inl ⟨rfl, by congr 1; exact Fin.ext (by dsimp; omega)⟩⟩
              · have ha1 : r - (t + 1) ≠ 0 := by omega
                have ha2 : r - (t + 1) < r := by omega
                have hb1 : r - t ≠ 0 := by omega
                have hb2 : r - t < r := by omega
                simp only [ha1, ha2, ↓reduceIte, ↓reduceDIte]
                simp only [hb1, hb2, ↓reduceIte, ↓reduceDIte] at hprev
                refine ⟨fdSubV a r u ⟨0, by omega⟩ ⟨r - t - 1, by omega⟩, ?_, hprev⟩
                rw [fdSubF_adj_iff]
                refine ⟨u, ⟨0, by omega⟩, Or.inr (Or.inl ⟨⟨r - (t + 1) - 1, by omega⟩, by dsimp; omega,
                  rfl, by congr 1; exact Fin.ext (by dsimp; omega)⟩)⟩
      simpa using hwalk_from 0 (Nat.zero_le r)
    have hmain_reach : ∀ u v : Fin m₀, ∃ t : ℕ, 1 ≤ t ∧ F.hasWalk t (fdMainV a r u) (fdMainV a r v) := fun u v => by
      let d : ℕ := if u = v then m₀ else (v.val + m₀ - u.val) % m₀
      have hd_pos : 1 ≤ d := by
        dsimp [d]; split_ifs with h
        · omega
        · by_contra h0; have h0' : (v.val + m₀ - u.val) % m₀ = 0 := by omega
          have hu := u.isLt; have hv := v.isLt
          by_cases hle : u.val ≤ v.val
          · rw [show v.val + m₀ - u.val = (v.val - u.val) + m₀ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h0'; exact h (Fin.ext (by omega))
          · rw [Nat.mod_eq_of_lt (by omega)] at h0'; omega
      have hiter : ∀ k : ℕ, F.hasWalk (k * r) (fdMainV a r u) (fdMainV a r ⟨(u.val + k) % m₀, Nat.mod_lt _ (by omega)⟩) := fun k => by
        induction k with
        | zero =>
            have hu0 : (⟨(u.val + 0) % m₀, Nat.mod_lt _ (by omega)⟩ : Fin m₀) = u :=
              Fin.ext (by dsimp; exact Nat.mod_eq_of_lt u.isLt)
            rw [zero_mul, hu0]; rfl
        | succ k ihk =>
            rw [show (k + 1) * r = k * r + r by ring]
            refine F.hasWalk_trans ihk ?_
            have h1 := hmain_step ⟨(u.val + k) % m₀, Nat.mod_lt _ (by omega)⟩
            have hmod : ((u.val + k) % m₀ + 1) % m₀ = (u.val + (k + 1)) % m₀ := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            simpa [hmod] using h1
      refine ⟨d * r, by nlinarith, ?_⟩
      have h1 := hiter d
      have hend : (⟨(u.val + d) % m₀, Nat.mod_lt _ (by omega)⟩ : Fin m₀) = v := by
        apply Fin.ext; dsimp [d]; split_ifs with h
        · subst h; rw [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
        · have hu := u.isLt; have hv := v.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show u.val + (v.val + m₀ - u.val) = v.val + m₀ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      rwa [hend] at h1
    have hto_main : ∀ x : Fin N, ∃ u : Fin m₀, ∃ t : ℕ, F.hasWalk t x (fdMainV a r u) := fun x => by
      rcases eq_or_ne (fdVertEquiv a r x).2.val 0 with h0 | hne
      · refine ⟨(fdVertEquiv a r x).1, 0, ?_⟩
        exact (fdVertEquiv a r).injective (Prod.ext (by simp [fdMainV]) (Fin.ext (by simp [fdMainV, h0])))
      · let u := (fdVertEquiv a r x).1
        let k0 := (fdVertEquiv a r x).2.val - 1
        have hk0_lt : k0 < (a - 1) * (r - 1) := by have := (fdVertEquiv a r x).2.isLt; omega
        let s : Fin (a - 1) := ⟨k0 / (r - 1), div_lt_of_lt_mul_left hk0_lt⟩
        let t : Fin (r - 1) := ⟨k0 % (r - 1), Nat.mod_lt _ (by omega)⟩
        have hx : x = fdSubV a r u s t := (fdVertEquiv a r).injective (Prod.ext (by simp [fdSubV, u]) (Fin.ext (by
          simp only [fdSubV, Equiv.apply_symm_apply]
          have hdm' : (k0 / (r - 1)) * (r - 1) + k0 % (r - 1) = k0 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod k0 (r - 1)
          dsimp [s, t, k0] at hdm' ⊢; omega)))
        have hstep_fwd : ∀ d : ℕ, ∀ t0 : Fin (r - 1), d = (r - 1) - t0.val →
            F.hasWalk d (fdSubV a r u s t0) (fdMainV a r (fdAdv a u s)) := by
          intro d; induction d with
          | zero => intro t0 h; omega
          | succ d ihd =>
              intro t0 hd
              by_cases hlast : t0.val + 1 < r - 1
              · refine ⟨fdSubV a r u s ⟨t0.val + 1, hlast⟩, ?_, ihd ⟨t0.val + 1, hlast⟩ (by dsimp; omega)⟩
                rw [fdSubF_adj_iff]; exact ⟨u, s, Or.inr (Or.inl ⟨t0, hlast, rfl, rfl⟩)⟩
              · have ht_eq : t0 = ⟨r - 2, by omega⟩ := by have := t0.isLt; exact Fin.ext (by dsimp; omega)
                have hd0 : d = 0 := by omega
                subst hd0; rw [ht_eq]
                refine ⟨fdMainV a r (fdAdv a u s), ?_, rfl⟩
                rw [fdSubF_adj_iff]; exact ⟨u, s, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        exact ⟨fdAdv a u s, (r - 1) - t.val, hx ▸ hstep_fwd _ t rfl⟩
    have hfrom_main : ∀ y : Fin N, ∃ v : Fin m₀, ∃ t : ℕ, F.hasWalk t (fdMainV a r v) y := fun y => by
      rcases eq_or_ne (fdVertEquiv a r y).2.val 0 with h0 | hne
      · refine ⟨(fdVertEquiv a r y).1, 0, ?_⟩
        exact ((fdVertEquiv a r).injective (Prod.ext (by simp [fdMainV]) (Fin.ext (by simp [fdMainV, h0])))).symm
      · let v := (fdVertEquiv a r y).1
        let k0 := (fdVertEquiv a r y).2.val - 1
        have hk0_lt : k0 < (a - 1) * (r - 1) := by have := (fdVertEquiv a r y).2.isLt; omega
        let s : Fin (a - 1) := ⟨k0 / (r - 1), div_lt_of_lt_mul_left hk0_lt⟩
        let t : Fin (r - 1) := ⟨k0 % (r - 1), Nat.mod_lt _ (by omega)⟩
        have hy : y = fdSubV a r v s t := (fdVertEquiv a r).injective (Prod.ext (by simp [fdSubV, v]) (Fin.ext (by
          simp only [fdSubV, Equiv.apply_symm_apply]
          have hdm' : (k0 / (r - 1)) * (r - 1) + k0 % (r - 1) = k0 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod k0 (r - 1)
          dsimp [s, t, k0] at hdm' ⊢; omega)))
        have hstep_bwd : ∀ t0 : ℕ, (ht0 : t0 < r - 1) → F.hasWalk (t0 + 1) (fdMainV a r v) (fdSubV a r v s ⟨t0, ht0⟩) := by
          intro t0; induction t0 with
          | zero =>
              intro ht0; refine ⟨fdSubV a r v s ⟨0, ht0⟩, ?_, rfl⟩
              rw [fdSubF_adj_iff]; exact ⟨v, s, Or.inl ⟨rfl, rfl⟩⟩
          | succ t0 iht =>
              intro ht0
              refine F.hasWalk_trans (iht (by omega)) ⟨fdSubV a r v s ⟨t0 + 1, ht0⟩, ?_, rfl⟩
              rw [fdSubF_adj_iff]
              exact ⟨v, s, Or.inr (Or.inl ⟨⟨t0, by omega⟩, ht0, rfl, rfl⟩)⟩
        exact ⟨v, t.val + 1, hy ▸ hstep_bwd t.val t.isLt⟩
    intro x y
    obtain ⟨u, t1, h1⟩ := hto_main x
    obtain ⟨v, t2, h2⟩ := hfrom_main y
    obtain ⟨t3, ht3_pos, h3⟩ := hmain_reach u v
    exact ⟨t1 + t3 + t2, by omega, F.hasWalk_trans (F.hasWalk_trans h1 h3) h2⟩
  · -- (2) `QFree(q)`: track `lvl ∈ Fin r` and `coord ∈ Fin m₀`; closed walk of length `L ≥ 1` forces `L ≥ 4r > q`!
    rintro ⟨L, hL1, hLq, x0, hcyc⟩
    let lvl (x : Fin N) : ℕ :=
      if (fdVertEquiv a r x).2.val = 0 then 0 else ((fdVertEquiv a r x).2.val - 1) % (r - 1) + 1
    let coord (x : Fin N) : ℕ := (fdVertEquiv a r x).1.val
    have hlvl_main : ∀ u, lvl (fdMainV a r u) = 0 := fun u => by simp [lvl, fdMainV]
    have hlvl_sub : ∀ u s t, lvl (fdSubV a r u s t) = t.val + 1 := fun u s t => by
      dsimp [lvl, fdSubV]; simp only [Equiv.apply_symm_apply]
      have hsub : (1 + s.val * (r - 1) + t.val) - 1 = t.val + s.val * (r - 1) := by omega
      rw [ite_eq_right (by omega), hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
    have hcoord_main : ∀ u, coord (fdMainV a r u) = u.val := fun u => by simp [coord, fdMainV]
    have hcoord_sub : ∀ u s t, coord (fdSubV a r u s t) = u.val := fun u s t => by simp [coord, fdSubV]
    have hwalk_inv : ∀ (t : ℕ) (x y : Fin N), F.hasWalk t x y →
        ∃ w S : ℕ, lvl x + t = lvl y + w * r ∧ w ≤ S ∧ S ≤ w * (a - 1) ∧ (coord x + S) % m₀ = coord y := by
      intro t; induction t with
      | zero =>
          intro x y h; change x = y at h; subst h
          exact ⟨0, 0, by ring, le_rfl, by simp,
            by dsimp [coord, m₀]; exact Nat.mod_eq_of_lt (fdVertEquiv a r x).1.isLt⟩
      | succ t iht =>
          intro x y ⟨z, hxz, hzy⟩
          obtain ⟨w, S, hlv, hlo, hhi, hcm⟩ := iht z y hzy
          rw [fdSubF_adj_iff] at hxz
          rcases hxz with ⟨u, s, ⟨rfl, rfl⟩ | ⟨t0, ht0, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · refine ⟨w, S, ?_, hlo, hhi, ?_⟩
            · rw [hlvl_main]; rw [hlvl_sub] at hlv; dsimp at hlv; omega
            · rw [hcoord_main]; rw [hcoord_sub] at hcm; exact hcm
          · refine ⟨w, S, ?_, hlo, hhi, ?_⟩
            · rw [hlvl_sub]; rw [hlvl_sub] at hlv; dsimp at hlv; omega
            · rw [hcoord_sub]; rw [hcoord_sub] at hcm; exact hcm
          · refine ⟨w + 1, S + (s.val + 1), ?_, by omega, by have := s.isLt; nlinarith, ?_⟩
            · rw [hlvl_sub]; rw [hlvl_main] at hlv; dsimp at hlv ⊢
              have hwr : (w + 1) * r = w * r + r := by ring
              omega
            · rw [hcoord_sub]; rw [hcoord_main] at hcm
              dsimp [fdAdv, m₀] at hcm ⊢
              rw [show u.val + (S + (s.val + 1)) = (u.val + (s.val + 1)) + S by ring,
                ← Nat.mod_add_mod]; exact hcm
    obtain ⟨w, S, hlv, hlo, hhi, hcm⟩ := hwalk_inv L x0 x0 hcyc
    have hL_eq : L = w * r := by omega
    have hw_pos : 1 ≤ w := by nlinarith
    have hw_le3 : w ≤ 3 := by nlinarith
    have hS_pos : 1 ≤ S := by omega
    have hS_lt : S < m₀ := by dsimp [m₀]; nlinarith
    have hmod_ne : (coord x0 + S) % m₀ ≠ coord x0 := by
      have hc_lt : coord x0 < m₀ := (fdVertEquiv a r x0).1.isLt
      by_cases hlt : coord x0 + S < m₀
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show coord x0 + S = (coord x0 + S - m₀) + m₀ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    exact hmod_ne hcm
  · -- (3) Depth lower bound `a ≤ properColorTower ((k + r - 1) / r) 5`!
    intro k hhom
    obtain ⟨c, hc⟩ := (hom_hostTower_iff_isWalkHom hq2 F k).mp hhom
    let m : ℕ := (k + r - 1) / r
    have hkr : k ≤ m * r := by
      have hdm : r * m + (k + r - 1) % r = k + r - 1 := Nat.div_add_mod (k + r - 1) r
      have hml : (k + r - 1) % r < r := Nat.mod_lt (k + r - 1) (by omega : 0 < r)
      have hk1 : k + r - 1 + 1 = k + r := by omega
      nlinarith
    let p₀ : ℕ := 2 * q + 1
    have hp₀_le5r : p₀ ≤ 5 * r := by dsimp [p₀, r]; omega
    have h3r_le_p₀ : 3 * r ≤ p₀ := by dsimp [p₀, r]; omega
    let initK (w : WalkK H m) : WalkK F k := subWalkK (fdExpWalk a r ha hr_ge2 w) 0 (by omega)
    let blk5 (x : Fin p₀) : Fin 5 := ⟨x.val / r, Nat.div_lt_of_lt_mul (by have := x.isLt; omega)⟩
    let cH (w : WalkK H m) : Fin 5 := blk5 (c (initK w))
    have hcH_prop : ∀ w₁ w₂ : WalkK H m, IsWalkShift w₁ w₂ → cH w₁ ≠ cH w₂ := by
      rintro w₁ w₂ ⟨u, h1, h2⟩
      set eu : WalkK F ((m + 1) * r) := fdExpWalk a r ha hr_ge2 u with heu_def
      let win (j : Fin (r + 1)) : WalkK F k := subWalkK eu j.val (by have := j.isLt; nlinarith)
      have hwin0 : win 0 = initK w₁ := by
        apply walkK_ext_eq; funext i
        dsimp [win, initK, subWalkK]; rw [heu_def]; dsimp [fdExpWalk]
        simp only [zero_add]
        by_cases hlast : i.val = m * r
        · have hne : i.val ≠ (m + 1) * r := by nlinarith
          rw [dite_eq_right hne, dite_eq_left hlast]
          have hdiv : i.val / r = m := by rw [hlast, Nat.mul_div_left _ (by omega : 0 < r)]
          have hmod : i.val % r = 0 := by rw [hlast, Nat.mul_mod_left]
          dsimp [fdEdgeStepVert]; simp only [hmod, ↓reduceIte]
          congr 1; rw [h1 ⟨m, Nat.lt_succ_self m⟩]; congr 1; exact Fin.ext (by dsimp; exact hdiv)
        · have hne : i.val ≠ (m + 1) * r := by have := i.isLt; nlinarith
          rw [dite_eq_right hne, dite_eq_right hlast]
          have hbl : i.val / r < m := div_lt_of_lt_mul_left (by have := i.isLt; omega)
          exact fdEdgeStepVert_congr a r ha hr_ge2
            (h1 ⟨i.val / r, by omega⟩).symm
            (h1 ⟨i.val / r + 1, by omega⟩).symm
            _ _ rfl
      have hwinr : win ⟨r, Nat.lt_succ_self r⟩ = initK w₂ := by
        apply walkK_ext_eq; funext i
        dsimp [win, initK, subWalkK]; rw [heu_def]; dsimp [fdExpWalk]
        simp only [zero_add]
        have hi_le : i.val ≤ m * r := by have := i.isLt; omega
        by_cases hlast : i.val = m * r
        · have hl2 : r + i.val = (m + 1) * r := by nlinarith
          rw [dite_eq_left hl2, dite_eq_left hlast]
          congr 1; exact (h2 ⟨m, Nat.lt_succ_self m⟩).symm
        · have hi_lt : i.val < m * r := by omega
          have hne2 : r + i.val ≠ (m + 1) * r := by nlinarith
          rw [dite_eq_right hne2, dite_eq_right hlast]
          have hdiv : (r + i.val) / r = i.val / r + 1 := by
            rw [show r + i.val = i.val + r * 1 by ring, Nat.add_mul_div_left _ _ (by omega : 0 < r)]
          have hmod : (r + i.val) % r = i.val % r := Nat.add_mod_left r i.val
          have hbl : i.val / r < m := div_lt_of_lt_mul_left (by omega)
          exact fdEdgeStepVert_congr a r ha hr_ge2
            ((congrArg u.vert (Fin.ext (by dsimp; omega))).trans (h2 ⟨i.val / r, by omega⟩).symm)
            ((congrArg u.vert (Fin.ext (by dsimp; omega))).trans (h2 ⟨i.val / r + 1, by omega⟩).symm)
            _ _ (Fin.ext (by dsimp; exact hmod))
      let S : ℤ := ∑ j : Fin r, circleStep q (c (win j.castSucc)) (c (win j.succ))
      have hS_lo : (r : ℤ) ≤ S := by
        calc (r : ℤ) = ∑ _j : Fin r, (1 : ℤ) := by simp
          _ ≤ S := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).1
      have hS_hi : S ≤ 2 * (r : ℤ) := by
        calc S ≤ ∑ _j : Fin r, (2 : ℤ) := Finset.sum_le_sum fun j _ => (circleStep_bounds q _ _).2
          _ = 2 * (r : ℤ) := by simp [mul_comm]
      have hS_dvd : (p₀ : ℤ) ∣ (((c (initK w₂)).val : ℤ) - ((c (initK w₁)).val : ℤ) - S) := by
        have htel : ((c (initK w₂)).val : ℤ) - ((c (initK w₁)).val : ℤ) =
            ∑ j : Fin r, (((c (win j.succ)).val : ℤ) - ((c (win j.castSucc)).val : ℤ)) := by
          let sd (j : ℕ) : ℤ :=
            if hj : j < r then (((c (win ⟨j + 1, by omega⟩)).val : ℤ) - ((c (win ⟨j, by omega⟩)).val : ℤ)) else 0
          have hsum : ∀ (t : ℕ) (ht : t ≤ r),
              ∑ j ∈ Finset.range t, sd j = ((c (win ⟨t, by omega⟩)).val : ℤ) - ((c (win 0)).val : ℤ) := by
            intro t; induction t with
            | zero => intro _; simp
            | succ t iht => intro ht; rw [Finset.sum_range_succ, iht (by omega)]; dsimp [sd]; rw [dite_eq_left (by omega)]; ring
          have hr_eq := hsum r le_rfl
          rw [hwin0, hwinr] at hr_eq
          rw [← hr_eq, ← Fin.sum_univ_eq_sum_range sd]
          refine Finset.sum_congr rfl fun j _ => ?_; dsimp [sd]; rw [dite_eq_left j.isLt]; rfl
        rw [htel, show S = ∑ j : Fin r, circleStep q (c (win j.castSucc)) (c (win j.succ)) from rfl,
          ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => circleStep_mod hq2 (hc _ _ ?_)
        exact subWalkK_isWalkShift eu j.val (by have := j.isLt; nlinarith)
      intro heq
      have hdiv_eq : (c (initK w₁)).val / r = (c (initK w₂)).val / r := congrArg Fin.val heq
      have hclose : |((c (initK w₂)).val : ℤ) - ((c (initK w₁)).val : ℤ)| < (r : ℤ) := by
        have h1 := Nat.div_add_mod (c (initK w₁)).val r
        have h2 := Nat.div_add_mod (c (initK w₂)).val r
        have hmul : r * ((c (initK w₁)).val / r) = r * ((c (initK w₂)).val / r) := congrArg (r * ·) hdiv_eq
        have hm1 := Nat.mod_lt (c (initK w₁)).val (by omega : 0 < r)
        have hm2 := Nat.mod_lt (c (initK w₂)).val (by omega : 0 < r)
        rw [abs_lt]; constructor <;> omega
      obtain ⟨t0, ht0⟩ := hS_dvd
      rw [abs_lt] at hclose
      have hp₀_ge : (3 * r : ℤ) ≤ (p₀ : ℤ) := by exact_mod_cast h3r_le_p₀
      have ht_neg : t0 ≤ 0 := by nlinarith
      have ht_pos : 0 ≤ t0 := by nlinarith
      have ht_zero : t0 = 0 := by omega
      rw [ht_zero, mul_zero] at ht0; omega
    obtain ⟨g, hg⟩ := walkShift_properColor_pullback m H cH hcH_prop
    have hg_inj : Function.Injective (fun i : Fin a => g ⟨i.val, by have := i.isLt; dsimp [m₀]; omega⟩) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hadj : H.adj ⟨i.val, by have := i.isLt; dsimp [m₀]; omega⟩
            ⟨j.val, by have := j.isLt; dsimp [m₀]; omega⟩ = true := by
          dsimp [H, fdBaseH]; rw [decide_eq_true_iff]
          have hmod : (j.val + m₀ - i.val) % m₀ = j.val - i.val := by
            rw [show j.val + m₀ - i.val = (j.val - i.val) + m₀ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := j.isLt; dsimp [m₀]; omega)]
          rw [hmod]; omega
        exact hg _ _ hadj hij
      · have hadj : H.adj ⟨j.val, by have := j.isLt; dsimp [m₀]; omega⟩
            ⟨i.val, by have := i.isLt; dsimp [m₀]; omega⟩ = true := by
          dsimp [H, fdBaseH]; rw [decide_eq_true_iff]
          have hmod : (i.val + m₀ - j.val) % m₀ = i.val - j.val := by
            rw [show i.val + m₀ - j.val = (i.val - j.val) + m₀ by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by have := i.isLt; dsimp [m₀]; omega)]
          rw [hmod]; omega
        exact hg _ _ hadj hij.symm
    simpa using Fintype.card_le_of_injective _ hg_inj

/-! ### Part 3 — Restricted Word-Bound Equivalence at Compressed Depth (`V49` §5, Eq. 18) -/

private lemma minimal_strict_hostTower_isHostAntichain {q k : ℕ} (hq2 : 2 ≤ q) {b : ℝ} (hb : 0 < b)
    (S : Finset (Fin (hostTowerCard q hq2 k)))
    (hmin : IsMinimalStrictKernel
      ((inducedDigraph (hostTower q hq2 k) (fun t => (S.equivFin.symm t).1)).adjMat - b • allOnesMat S.card)) :
    IsHostAntichain q hq2 k S := by
  cases k with
  | zero => trivial
  | succ k' => exact minimal_strict_support_biclique_is_antichain (hostTower q hq2 k') hb hmin

/-- **Restricted Word-Bound Criterion at Compressed Depth (`V49` §5, Eq. 18):**
    For every `q ≥ 3`, `LiteralAllQCH q` holds if and only if for every `N ≥ q + 1`, setting
    `k = compressedHostDepth q N = O(q(1 + log* N))`, `B = 2*N + 1`, `t = 1/B`,
    `m = 64 * B^3 * Nat.clog 2 B`, every nonempty induced antichain `A` of `hostTower q hq k`
    of order `h ≤ N` satisfying:
    1. strong connectivity, `0 < (-1)^(h+1) * det A`, pairwise incomparable distinct rows & columns;
    2. positive solutions `x, y > 0` to `A x = 1` and `Aᵀ y = 1`;
    3. for every `k`-walk coloring `c` of `A`, existence of a nonzero `(q - 1)`-prefix alternating
       rectangle and the simultaneous Eq. (14) hitting-set bounds with `δ = 1 / (2q + 1)` for both
       `z = x` and `z = y`;
    satisfies `wordCountZm A t m * (1 + t)^(q * (m + 1)) ≤ 1`.
    Moreover, if `CH(q)` fails at order `n`, some such matrix at `N = n * (q + 1)` violates the
    bound by a strict factor `> 2`! -/
theorem restricted_wordBound_compressed_equiv_literalAllQCH {q : ℕ} (hq : 3 ≤ q) :
    let b₀ : ℝ := 2 / ((2 * q + 1 : ℕ) : ℝ)
    let δ₀ : ℝ := 1 / ((2 * q + 1 : ℕ) : ℝ)
    let RestrictedPred (N : ℕ) (S : Finset (Fin (hostTowerCard q (Nat.le_of_succ_le hq) (compressedHostDepth q N)))) : Prop :=
      let k := compressedHostDepth q N
      let A := inducedDigraph (hostTower q (Nat.le_of_succ_le hq) k) (fun i => (S.equivFin.symm i).1)
      S.Nonempty ∧ S.card ≤ N ∧ IsHostAntichain q (Nat.le_of_succ_le hq) k S ∧
      (∀ i j : Fin S.card, ∃ r : ℕ, 1 ≤ r ∧ A.hasWalk r i j) ∧
      0 < (-1 : ℝ) ^ (S.card + 1) * A.adjMat.det ∧
      (∀ i j : Fin S.card, i ≠ j → ¬∀ l, A.adjMat i l ≤ A.adjMat j l) ∧
      (∀ i j : Fin S.card, i ≠ j → ¬∀ l, A.adjMat l i ≤ A.adjMat l j) ∧
      ∃ (x y : Fin S.card → ℝ),
        (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
        (∀ i, (A.adjMat.mulVec x) i = 1) ∧ (∀ i, (A.adjMat.transpose.mulVec y) i = 1) ∧
        ∀ (c : WalkK A k → Fin (2 * q + 1)), IsWalkHom A (baseHost q (Nat.le_of_succ_le hq)) k c →
          (∃ (v : Fin S.card) (h₁ h₂ f₁ f₂ : WalkK A k)
              (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
              (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
              (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) ∧
              altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 ≠ 0) ∧
          (∀ B : Finset (Fin S.card × Fin S.card),
            (∀ (v : Fin S.card) (h₁ h₂ f₁ f₂ : WalkK A k)
              (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
              (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
              (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
              (∀ j : Fin k, (h₁.vert j.castSucc, h₁.vert j.succ) ∉ B ∧
                (h₂.vert j.castSucc, h₂.vert j.succ) ∉ B ∧
                (f₁.vert j.castSucc, f₁.vert j.succ) ∉ B ∧
                (f₂.vert j.castSucc, f₂.vert j.succ) ∉ B) →
              altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
            δ₀ ^ 2 / (2 * (1 - b₀)) ≤ (∑ i : Fin S.card, ∑ j : Fin S.card, if (i, j) ∈ B then x i * x j else 0) ∧
            δ₀ ^ 2 / (2 * (1 - b₀)) ≤ (∑ i : Fin S.card, ∑ j : Fin S.card, if (i, j) ∈ B then y i * y j else 0)) ∧
          (∀ V : Finset (Fin S.card),
            (∀ (v : Fin S.card) (h₁ h₂ f₁ f₂ : WalkK A k)
              (hh1 : h₁.vert ⟨k, Nat.lt_succ_self k⟩ = v) (hh2 : h₂.vert ⟨k, Nat.lt_succ_self k⟩ = v)
              (hf1 : f₁.vert 0 = v) (hf2 : f₂.vert 0 = v),
              (∀ t : Fin (k + 1), t.val ≤ min k (q - 1) → f₁.vert t = f₂.vert t) →
              (∀ t : Fin (k + 1), h₁.vert t ∉ V ∧ h₂.vert t ∉ V ∧ f₁.vert t ∉ V ∧ f₂.vert t ∉ V) →
              altRectDiff c h₁ h₂ f₁ f₂ hh1 hh2 hf1 hf2 = 0) →
            δ₀ / (1 - b₀) ≤ (∑ i ∈ V, x i) ∧ δ₀ / (1 - b₀) ≤ (∑ i ∈ V, y i))
    (LiteralAllQCH q ↔
      ∀ (N : ℕ), q + 1 ≤ N →
        let k := compressedHostDepth q N
        let B := 2 * N + 1
        let t := (1 : ℝ) / (B : ℝ)
        let m := 64 * B ^ 3 * Nat.clog 2 B
        ∀ (S : Finset (Fin (hostTowerCard q (Nat.le_of_succ_le hq) k))), RestrictedPred N S →
          let A := inducedDigraph (hostTower q (Nat.le_of_succ_le hq) k) (fun i => (S.equivFin.symm i).1)
          wordCountZm A t m * (1 + t) ^ (q * (m + 1)) ≤ 1) ∧
    (∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe q → (∀ v : Fin n, q * D.outDeg v ≥ n) →
      let N := n * (q + 1)
      let k := compressedHostDepth q N
      let B := 2 * N + 1
      let t := (1 : ℝ) / (B : ℝ)
      let m := 64 * B ^ 3 * Nat.clog 2 B
      ∃ (S : Finset (Fin (hostTowerCard q (Nat.le_of_succ_le hq) k))), RestrictedPred N S ∧
        let A := inducedDigraph (hostTower q (Nat.le_of_succ_le hq) k) (fun i => (S.equivFin.symm i).1)
        2 < wordCountZm A t m * (1 + t) ^ (q * (m + 1))) := by
  intro b₀ δ₀ RestrictedPred
  have hq2 : 2 ≤ q := Nat.le_of_succ_le hq
  -- Quantitative violation at compressed depth `k = compressedHostDepth q N`:
  have hviol : ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe q → (∀ v : Fin n, q * D.outDeg v ≥ n) →
      let N := n * (q + 1)
      let k := compressedHostDepth q N
      let B := 2 * N + 1
      let t := (1 : ℝ) / (B : ℝ)
      let m := 64 * B ^ 3 * Nat.clog 2 B
      ∃ (S : Finset (Fin (hostTowerCard q hq2 k))), RestrictedPred N S ∧
        let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
        2 < wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by
    intro n hn D hfree hdeg N k B t m
    have hN_ge : q + 1 ≤ N := by dsimp [N]; nlinarith
    obtain ⟨hN_pos, hSfree, hlaw, hmargin⟩ := strictify_uniform_margin hq2 hn D hfree hdeg
    obtain ⟨φ⟩ := qfree_hom_hostTower_compressed hq2 (strictify hq2 D) hSfree
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hBR : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by dsimp [B]; omega)
    let b : ℝ := (1 + 1 / (2 * (N : ℝ))) / (q : ℝ)
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hstrict_b : PassesStrictTest (strictify hq2 D).adjMat b (fun _ => (1 : ℝ) / N) := by
      refine ⟨hlaw, fun x _ => lt_of_lt_of_le ?_ (hmargin x)⟩
      dsimp [b]; field_simp [ne_of_gt hqR, ne_of_gt hNR]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      nlinarith
    have hpush := hstrict_b.pushforward φ
    let img : Finset (Fin (hostTowerCard q hq2 k)) := Finset.univ.image φ.map
    have himg_card : img.card ≤ N := (Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_fin])
    let embImg : Fin img.card → Fin (hostTowerCard q hq2 k) := fun i => (img.equivFin.symm i).1
    let Himg := inducedDigraph (hostTower q hq2 k) embImg
    have hHimg_strict : PassesStrictTest Himg.adjMat b
        (fun i => ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = embImg i), (1 : ℝ) / N) := by
      refine ⟨⟨fun i => Finset.sum_nonneg fun _ _ => by positivity, ?_⟩, fun i hi => ?_⟩
      · calc ∑ i : Fin img.card, ∑ x ∈ Finset.univ.filter (fun x => φ.map x = embImg i), (1 : ℝ) / N
            = ∑ y ∈ img, ∑ x ∈ Finset.univ.filter (fun x => φ.map x = y), (1 : ℝ) / N := by
                rw [← Finset.sum_coe_sort img]
                exact Equiv.sum_comp img.equivFin.symm fun j : img =>
                  ∑ x ∈ Finset.univ.filter (fun x => φ.map x = j.1), (1 : ℝ) / N
          _ = ∑ x : Fin N, (1 : ℝ) / N := by
                rw [← Finset.sum_biUnion]
                · congr 1; ext x; simp [img]
                · intro y1 _ y2 _ hne; show Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
                  exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          _ = 1 := hlaw.2
      · have hst := hpush.2 (embImg i) hi
        change b < ∑ j : Fin (hostTowerCard q hq2 k),
          (hostTower q hq2 k).adjMat (embImg i) j * (∑ x ∈ Finset.univ.filter (fun x => φ.map x = j), (1 : ℝ) / N) at hst
        rw [(hostTower q hq2 k).adjMat_mulVec_eq_sum_outNbrs _ (embImg i)] at hst
        change b < ∑ j : Fin img.card, Himg.adjMat i j * (∑ x ∈ Finset.univ.filter (fun x => φ.map x = embImg j), (1 : ℝ) / N)
        rw [Himg.adjMat_mulVec_eq_sum_outNbrs _ i]
        have heq : ∑ y ∈ (hostTower q hq2 k).outNbrs (embImg i),
              ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N =
            ∑ j ∈ Himg.outNbrs i,
              ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = embImg j), (1 : ℝ) / N := by
          symm
          calc ∑ j ∈ Himg.outNbrs i,
                  ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = embImg j), (1 : ℝ) / N
              = ∑ y ∈ (Himg.outNbrs i).image embImg,
                  ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N :=
                  (Finset.sum_image (f := fun y => ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N)
                    fun a _ b _ h => img.equivFin.symm.injective (Subtype.ext h)).symm
            _ = ∑ y ∈ (hostTower q hq2 k).outNbrs (embImg i),
                  ∑ x ∈ Finset.univ.filter (fun x : Fin N => φ.map x = y), (1 : ℝ) / N := by
                  refine Finset.sum_subset (fun y hy => by
                    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
                    (fun y hy hyn => Finset.sum_eq_zero fun x hx => by
                      have hyimg : y ∈ img := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
                      let j := img.equivFin ⟨y, hyimg⟩
                      have hj : embImg j = y := by simp [embImg, j]
                      exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by change (hostTower q hq2 k).adj (embImg i) (embImg j) = true
                           rw [hj]; exact (Finset.mem_filter.mp hy).2⟩, hj⟩) hyn)
        linarith
    obtain ⟨Ssub, hSsub_ne, hSsub_min⟩ := exists_minimal_strict_support Himg hHimg_strict
    let S : Finset (Fin (hostTowerCard q hq2 k)) := Ssub.image embImg
    have hS_ne : S.Nonempty := hSsub_ne.image embImg
    have hS_pos : 0 < S.card := hS_ne.card_pos
    have hS_card : S.card = Ssub.card :=
      Finset.card_image_of_injective Ssub fun a b h => img.equivFin.symm.injective (Subtype.ext h)
    have hS_le_N : S.card ≤ N := (hS_card ▸ (Finset.card_le_univ Ssub |>.trans (by simp))).trans himg_card
    let eMatch : Fin S.card ≃ Fin Ssub.card :=
      { toFun := fun i =>
          Ssub.equivFin ⟨(Finset.mem_image.mp (S.equivFin.symm i).2).choose,
            (Finset.mem_image.mp (S.equivFin.symm i).2).choose_spec.1⟩
        invFun := fun j =>
          S.equivFin ⟨embImg (Ssub.equivFin.symm j).1,
            Finset.mem_image.mpr ⟨(Ssub.equivFin.symm j).1, (Ssub.equivFin.symm j).2, rfl⟩⟩
        left_inv := fun i => by
          apply S.equivFin.symm.injective; apply Subtype.ext; simp only [Equiv.symm_apply_apply]
          exact (Finset.mem_image.mp (S.equivFin.symm i).2).choose_spec.2
        right_inv := fun j => by
          apply Ssub.equivFin.symm.injective; apply Subtype.ext; simp only [Equiv.symm_apply_apply]
          have hspec := (Finset.mem_image.mp (S.equivFin.symm
            (S.equivFin ⟨embImg (Ssub.equivFin.symm j).1,
              Finset.mem_image.mpr ⟨(Ssub.equivFin.symm j).1, (Ssub.equivFin.symm j).2, rfl⟩⟩)).2).choose_spec.2
          simp only [Equiv.symm_apply_apply] at hspec
          exact img.equivFin.symm.injective (Subtype.ext hspec) }
    have hmatch_adj : ∀ i1 i2 : Fin S.card,
        (inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)).adj i1 i2 =
        (inducedDigraph Himg (fun j => (Ssub.equivFin.symm j).1)).adj (eMatch i1) (eMatch i2) := fun i1 i2 => by
      have h1 : embImg (Ssub.equivFin.symm (eMatch i1)).1 = (S.equivFin.symm i1).1 := by
        simp only [eMatch, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact (Finset.mem_image.mp (S.equivFin.symm i1).2).choose_spec.2
      have h2 : embImg (Ssub.equivFin.symm (eMatch i2)).1 = (S.equivFin.symm i2).1 := by
        simp only [eMatch, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        exact (Finset.mem_image.mp (S.equivFin.symm i2).2).choose_spec.2
      simp only [inducedDigraph, Himg, h1, h2]
    let A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
    have hA_min : IsMinimalStrictKernel (A.adjMat - b • allOnesMat S.card) := by
      let Asub := inducedDigraph Himg (fun j => (Ssub.equivFin.symm j).1)
      have hM_eq : ∀ i1 i2, (A.adjMat - b • allOnesMat S.card) i1 i2 =
          (Asub.adjMat - b • allOnesMat Ssub.card) (eMatch i1) (eMatch i2) := fun i1 i2 => by
        dsimp only [A, Asub]
        simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul,
          OrientedDigraph.adjMat, hmatch_adj]
      obtain ⟨⟨u0, hu0_pos, hu0_gt⟩, hmin_sub⟩ := hSsub_min
      refine ⟨⟨fun i => u0 (eMatch i), fun i => hu0_pos (eMatch i), fun i => ?_⟩,
        fun T hT_ne hT_prop => ?_⟩
      · have h1 : ((A.adjMat - b • allOnesMat S.card).mulVec (fun j => u0 (eMatch j))) i =
            ((Asub.adjMat - b • allOnesMat Ssub.card).mulVec u0) (eMatch i) := by
          simp only [Matrix.mulVec, dotProduct, hM_eq]
          exact Equiv.sum_comp eMatch fun j => (Asub.adjMat - b • allOnesMat Ssub.card) (eMatch i) j * u0 j
        rw [h1]; exact hu0_gt (eMatch i)
      · dsimp only; rintro ⟨wT, hwT_pos, hwT_gt⟩
        let Tsub : Finset (Fin Ssub.card) := T.image eMatch
        have hTsub_ne : Tsub.Nonempty := hT_ne.image eMatch
        have hTsub_prop : Tsub ≠ Finset.univ := fun heq => hT_prop (by
          ext i; simp only [Finset.mem_univ, iff_true]
          have hm : eMatch i ∈ Tsub := heq.symm ▸ Finset.mem_univ _
          obtain ⟨i', hi', hEq⟩ := Finset.mem_image.mp hm
          rwa [eMatch.injective hEq] at hi')
        have hTsub_card : Tsub.card = T.card := Finset.card_image_of_injective T eMatch.injective
        let eT : Fin Tsub.card ≃ Fin T.card :=
          { toFun := fun j =>
              T.equivFin ⟨eMatch.symm (Tsub.equivFin.symm j).1, by
                obtain ⟨i', hi', hEq⟩ := Finset.mem_image.mp (Tsub.equivFin.symm j).2
                rwa [← hEq, Equiv.symm_apply_apply]⟩
            invFun := fun i =>
              Tsub.equivFin ⟨eMatch (T.equivFin.symm i).1,
                Finset.mem_image.mpr ⟨(T.equivFin.symm i).1, (T.equivFin.symm i).2, rfl⟩⟩
            left_inv := fun j => by
              apply Tsub.equivFin.symm.injective; apply Subtype.ext
              simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
            right_inv := fun i => by
              apply T.equivFin.symm.injective; apply Subtype.ext
              simp only [Equiv.symm_apply_apply, Equiv.symm_apply_apply] }
        refine hmin_sub Tsub hTsub_ne hTsub_prop ⟨fun j => wT (eT j), fun j => hwT_pos (eT j), fun j => ?_⟩
        have h1 : (((Asub.adjMat - b • allOnesMat Ssub.card).submatrix
              (fun r => (Tsub.equivFin.symm r).1) (fun r => (Tsub.equivFin.symm r).1)).mulVec
              (fun r => wT (eT r))) j =
            (((A.adjMat - b • allOnesMat S.card).submatrix
              (fun r => (T.equivFin.symm r).1) (fun r => (T.equivFin.symm r).1)).mulVec wT) (eT j) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
          rw [← Equiv.sum_comp eT (fun r => (A.adjMat - b • allOnesMat S.card)
            (T.equivFin.symm (eT j)).1 (T.equivFin.symm r).1 * wT r)]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hj_eq : eMatch (T.equivFin.symm (eT j)).1 = (Tsub.equivFin.symm j).1 := by
            simp only [eT, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          have hr_eq : eMatch (T.equivFin.symm (eT r)).1 = (Tsub.equivFin.symm r).1 := by
            simp only [eT, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          rw [hM_eq, hj_eq, hr_eq]
        rw [h1]; exact hwT_gt (eT j)
    have hprops := minimalStrictSupport_zeroDiag_properties (q := q) hS_pos A hb_pos hA_min
    obtain ⟨hdet_sign, hA_unit, hx_pos, hp_pos, ⟨hx_sum, hp_sum, hs_lt⟩, hsc, hrow_incomp, hcol_incomp, _, _⟩ := hprops
    have hS_antichain : IsHostAntichain q hq2 k S :=
      minimal_strict_hostTower_isHostAntichain hq2 hb_pos S hA_min
    set x := A.adjMat⁻¹.mulVec (fun _ => 1)
    set y := A.adjMat.transpose⁻¹.mulVec (fun _ => 1)
    have hAT_unit : IsUnit A.adjMat.transpose.det := by rwa [Matrix.det_transpose]
    have hAx : ∀ i, (A.adjMat.mulVec x) i = 1 := fun i => by
      dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA_unit, Matrix.one_mulVec]
    have hAy : ∀ j, (A.adjMat.transpose.mulVec y) j = 1 := fun j => by
      dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAT_unit, Matrix.one_mulVec]
    have hs_lt_q : ∑ i, x i < (q : ℝ) * (1 - t) := by
      have h1b : 1 / b = (q : ℝ) * (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by
        dsimp [b]; field_simp [ne_of_gt hqR, ne_of_gt hNR]
      have hqt : (q : ℝ) * (1 - t) = (q : ℝ) * (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by
        dsimp [t, B]; push_cast; field_simp [show (2 * (N : ℝ) + 1) ≠ 0 by positivity]; ring
      rw [hx_sum]; linarith
    have hs_lt_q_pure : ∑ i, x i < (q : ℝ) := by
      have ht_pos : 0 < t := by dsimp [t]; positivity
      nlinarith
    have hδ_gt : δ₀ < 1 - b₀ * ∑ i, x i := by
      have h1 : 1 - b₀ * (q : ℝ) = δ₀ := by
        dsimp [b₀, δ₀]; push_cast
        have hp : (0 : ℝ) < 2 * (q : ℝ) + 1 := by positivity
        field_simp [hp.ne']; ring
      have hb0_pos : 0 < b₀ := by dsimp [b₀]; positivity
      nlinarith
    have hb0_lt1 : b₀ < 1 := by
      dsimp [b₀]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 2 < 2 * q + 1)
    have hδ0_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    -- Word-count violation `> 2`:
    have hm_ge1 : 1 ≤ m := by
      have hclog : 1 ≤ Nat.clog 2 B := by
        by_contra h0; have h0' : Nat.clog 2 B = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) B; rw [h0'] at this; dsimp [B] at this; omega
      have hB1 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B (by dsimp [B]; omega)
      dsimp [m]; nlinarith
    have hlb := (wordCountZm_lower_bound (t := t) hS_pos A y hp_pos hAy (by dsimp [t]; positivity) hm_ge1).2
      (by rw [hp_sum, ← hx_sum]; exact hs_lt_q)
    have hcut := explicit_cutoff_gt_log_two hq2 hN_ge hS_pos hS_le_N
    have hlog_gt : Real.log 2 < Real.log (wordCountZm A t m * (1 + t) ^ (q * (m + 1))) :=
      lt_of_lt_of_le hcut hlb
    have hgt2 : 2 < wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by
      have hexp := Real.exp_lt_exp.mpr hlog_gt
      rw [Real.exp_log (by norm_num)] at hexp
      have hpos_prod : 0 < wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by
        have hpos_z : 0 < wordCountZm A t m := lt_of_lt_of_le (by positivity)
          (wordCountZm_lower_bound (q := q) (t := t) hS_pos A y hp_pos hAy (by dsimp [t]; positivity) hm_ge1).1
        have ht_pos : 0 < t := by dsimp [t]; positivity
        positivity
      rwa [Real.exp_log hpos_prod] at hexp
    -- Assemble `RestrictedPred N S` + `2 < ...`!
    refine ⟨S, ⟨hS_ne, hS_le_N, hS_antichain, hsc, hdet_sign, hrow_incomp, hcol_incomp,
      x, y, hx_pos, hp_pos, hAx, hAy, fun c hc => ?_⟩, hgt2⟩
    -- Nonzero `(q - 1)`-prefix rectangle + Eq. (14) bounds with `δ₀ = 1/(2q + 1)`!
    have hwb := winding_hitting_set_quantitative_bounds hS_pos hq2 A x y hx_pos hp_pos hAx hAy c hc
    refine ⟨?_, fun B0 hB0 => ?_, fun V0 hV0 => ?_⟩
    · -- If all `(q - 1)`-prefix rectangles vanished, `A` would have no strict `b₀`-test, contradicting `x / s`!
      by_contra hno_rect; push Not at hno_rect
      have hno_b0 := (long_prefix_zero_rect_implies_no_strict_test hq2 A c hc hno_rect).1
      set s := ∑ i, x i
      have hs_pos : 0 < s := Finset.sum_pos (fun i _ => hx_pos i) ⟨⟨0, hS_pos⟩, Finset.mem_univ _⟩
      refine hno_b0 (fun i => x i / s) ⟨⟨fun i => div_nonneg (hx_pos i).le hs_pos.le, by
        rw [← Finset.sum_div, div_self hs_pos.ne']⟩, fun i _ => ?_⟩
      have heq : (A.adjMat.mulVec (fun j => x j / s)) i = 1 / s := by
        change ∑ j, A.adjMat i j * (x j / s) = 1 / s
        simp_rw [← mul_div_assoc, ← Finset.sum_div]; exact congrArg (· / s) (hAx i)
      rw [heq, lt_div_iff₀ hs_pos]; linarith
    · have h1 := hwb.1 B0 hB0 (by linarith)
      have hsq : δ₀ ^ 2 / (2 * (1 - b₀)) ≤ (1 - b₀ * ∑ i, x i) ^ 2 / (2 * (1 - b₀)) :=
        div_le_div_of_nonneg_right (by nlinarith) (by linarith)
      exact ⟨hsq.trans h1.1, hsq.trans h1.2⟩
    · have h1 := hwb.2 V0 hV0
      have hlin : δ₀ / (1 - b₀) ≤ (1 - b₀ * ∑ i, x i) / (1 - b₀) :=
        div_le_div_of_nonneg_right hδ_gt.le (by linarith)
      exact ⟨hlin.trans h1.1, hlin.trans h1.2⟩
  refine ⟨⟨?_, ?_⟩, hviol⟩
  · -- Forward (`LiteralAllQCH q` ⇒ restricted word bound at compressed depth `k = compressedHostDepth q N`):
    intro hCH N hN k B t m S hPred
    obtain ⟨hS_ne, _, hS_anti, _, hdet_pos, _, _, _⟩ := hPred
    have hfull := (wordBound_criterion_equiv_literalAllQCH hq).1.mp hCH k S hS_ne hS_anti t
      (by dsimp [t, B]; positivity) m
    set A := inducedDigraph (hostTower q hq2 k) (fun i => (S.equivFin.symm i).1)
    have hdet_ne : A.adjMat.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet_pos; exact lt_irrefl _ hdet_pos
    have hdet_int : ∃ d : ℤ, A.adjMat.det = (d : ℝ) := by
      let Aint : Matrix (Fin S.card) (Fin S.card) ℤ := Matrix.of fun i j => if A.adj i j = true then 1 else 0
      refine ⟨Aint.det, ?_⟩
      have hmap : A.adjMat = (Int.castRingHom ℝ).mapMatrix Aint := by
        ext i j; simp only [OrientedDigraph.adjMat, Matrix.of_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, Aint]; split_ifs <;> simp
      rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ) Aint]; rfl
    obtain ⟨d, hd⟩ := hdet_int
    have hd_ne : d ≠ 0 := fun h0 => hdet_ne (by rw [hd, h0, Int.cast_zero])
    have habs_ge1 : (1 : ℝ) ≤ |A.adjMat.det| := by
      rw [hd]; exact_mod_cast Int.one_le_abs hd_ne
    have hprod_nn : 0 ≤ wordCountZm A t m * (1 + t) ^ (q * (m + 1)) :=
      mul_nonneg (wordCountZm_nonneg A (by dsimp [t, B]; positivity) m) (by dsimp [t, B]; positivity)
    have hle : wordCountZm A t m * (1 + t) ^ (q * (m + 1)) ≤
        |A.adjMat.det| * wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by
      calc wordCountZm A t m * (1 + t) ^ (q * (m + 1))
          = 1 * (wordCountZm A t m * (1 + t) ^ (q * (m + 1))) := (one_mul _).symm
        _ ≤ |A.adjMat.det| * (wordCountZm A t m * (1 + t) ^ (q * (m + 1))) :=
              mul_le_mul_of_nonneg_right habs_ge1 hprod_nn
        _ = |A.adjMat.det| * wordCountZm A t m * (1 + t) ^ (q * (m + 1)) := by ring
    exact hle.trans hfull
  · -- Backward (contrapositive via `hviol`!):
    intro hall n hn D hdeg
    by_contra hfree
    obtain ⟨S, hPred, hgt2⟩ := hviol n hn D hfree hdeg
    have hle1 := hall (n * (q + 1)) (by nlinarith) S hPred
    linarith

end DATG.Capstone
