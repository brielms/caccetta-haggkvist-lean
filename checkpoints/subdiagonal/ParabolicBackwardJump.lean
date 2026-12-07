import checkpoints.subdiagonal.UniformSubdiagDelta
import checkpoints.subdiagonal.TiltedBallWalkDelta

/-!
# Wave 4B Backward-Jumping Parabolic Cone Engine (`Δ ≤ c √q`)
(`checkpoints/subdiagonal/ParabolicBackwardJump.lean`)

Formalizes the bug-fixed, CP-SAT-verified **Backward-Jumping Parabolic Cone Engine** using ONLY
1-bit `(r - 1)`-tilted `TiltedBallWalkDelta` (`ψ(w) = 1 + (2 / (r - 1)) · 1_{F_full}(w)`),
`UniformSubdiagDelta` (`rootStratDelta_floor`), and `CHdegAt q 2` (`above_diagonal_all`) — with
**ZERO** `LC-Tri`, **ZERO** `LC-True`, **ZERO** `F_weak`, and **ZERO** `q`-by-`q` lookup tables!

Architecture (5 clean modular layers):
1. **Section 1 — Shortest-Path Primitives & Exact Linear Dirty-Vertex Lemma (`linear_dirty_vertex_bound`):**
   Exact 6-line shortest-path counting proof in `D[W ∪ {y*}]` (`|W| ≤ q + Δ`, `p_0 → ... → p_L = y*`):
   `|dirty| ≤ Δ - 1` when `S = W \ P = ∅`, and `|dirty| ≤ Δ + |S| ≤ 2 * Δ` when `S ≠ ∅`.
2. **Section 2 — General-`Δ` Minimal-Fan Core Lemmas (`minFanDelta_*`):**
   `parabolicFanN`, `minFanDelta_V1_card_ge` (`q - a ≤ |V₁|` and `|N' \ V₁| ≤ 2 * a + 1` via
   `CHdegAt q 2`), `minFanDelta_dist_V1_le`, `minFanDelta_V1_complete_T`, `minFanDelta_ball_disj`,
   and `minFanDelta_internal_puncture_ge`.
3. **Section 3 — Clean Layer Systems & Theorem 3.1' (`strong_at_most_one_back_arc`):**
   Inductive proof on `2 ≤ i ≤ b₁ - ⌈Δ / 2⌉` for any clean layer system `IsCleanLayerSystem`
   (covering BOTH `L = bfs D V v` on `v ∉ F_full` AND `L = setLayer2 D V T_w` on `v ∈ F_full`),
   combining Top-Down Case A, the zero-loss `CHdegAt q 2` backward pullback (NO `SuperRelV`!),
   both micro-gap seals (`w ≠ y_m*` via `A_{i-1}^{fast}` and `y* ↛ y_{i-1}*` via `T_0(i - 1)`),
   and Lemma A.1:
   - Drop layers `|L_i| = r - 1`: **0** back-arcs into `U_i`.
   - Non-drop layers `|L_i| = r`: **at most 1** back-arc vertex `y_i*`, while `T_0 = L_i \ {y_i*}`
     sends **0** arcs to `U_i ∪ {y_i*}`, `y_i*` reaches `C_clean` (`≥ q - 2 - 2 * Δ` vertices
     complete to `T_0`) in `≤ 2 * Δ + 1` steps, and `y_i*` sends `≥ 1` arc into `L_{i+1}`.
4. **Section 4 — Bug-Free Backward-Jumping Collision Theorem (`Theorem 3.2'`) & Continuous `g`:**
   Uses `ψ := coneTiltWeight (r - 1) F_full` (`ε = 2 / (r - 1)`, 100% immune to the consecutive-drop
   obstruction `G(b, Δ)` where `|L_j| = r - 1`), `B_{j_c} := V₁(M_{j_c})`, and
   `Y_i := {u ∈ L_i : outN(u) ∩ B_{i+1} = ∅}` (NO `\ J_hit` in `Y_i`!), proving:
   - Exact layer contraction `|Y_i| ≤ |Y_{i+1}| - 1[|L_i| = r - 1]`,
   - Exact `c`-independent Type-2 cap `2 * ∑ |R_{j_t} ∩ Y_{j_t}| ≤ 3 * Δ * (Δ - 1)`,
   - Exact `a`-tradeoff early+late cap `2 * (early + late) ≤ (3 * Δ - 4) * (Δ - 1)`,
   - Direct 3-piece disjoint ball + Padé lower bounds for EVERY `z* ∈ (R_{j_t} ∩ B_{j_t}) \ F_full`:
     `L_ψ(z*) ≥ 2 * b₁ - 2 * d₀(z*) - Δ - 2` (`z* ≠ y_{j_t}*`, distinct `d₀` on acyclic
     `R_{j_t} \ {y_{j_t}*}`) and `L_ψ(y_{j_t}*) ≥ 2 * b₁ - 3 * Δ + 2` (`z* = y_{j_t}*`),
   - Buffered continuous redistribution `g(z) := (L_ψ(z) - 2)_+ · 1_{V \ F_full}(z)` proving exact
     unpaid missing-tilt bill `(8 * Δ + 6) * (Δ - 1) / (r - 1)` and pointwise clean-`V₀^q` bounds
     `parabolic_clean_V0_bound_odd` (`-1 / 4 + d₁` / `-1 + d₁`) and `parabolic_clean_V0_bound_even`
     (`-3 / 10 + 2 * d₁` / `-2 + 2 * d₁`).
5. **Section 5 — Strong Drop-Base Firewall & Master Parabolic Cone Engines (`ballWalk_parabolic_odd`, `ballWalk_parabolic_even`):**
   Proves `strong_dropBase_firewall` (using ONLY `AboveDiagonalAll` + 6-term positive Bernstein
   certificate), exact stationary redistribution `tilted_expect_redistribution_eq`, and the master
   engines under `GeomSeriesPotentialR1` closing BOTH odd `q`
   (`((8 * Δ + 6) * (Δ - 1)) / (q + Δ - 1) < min (3 / 4) γ`, giving `Δ ≤ 0.23 √q` at `γ = 436 / 1000`)
   and even `q` (`((8 * Δ + 6) * (Δ - 1)) / (q + Δ - 1) < min (7 / 10) (2 * γ - 1)` for `γ > 1 / 2`),
   parameterized cleanly over the non-clean `V \ V₀^q` pointwise discharging hypothesis.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Shortest-Path Primitives & Exact Linear Dirty-Vertex Lemma (`Lemma A.1`) -/

/-- Build a directed walk of length `b - a` along a vertex path `p : ℕ → ℕ` inside `W`. -/
theorem walk_of_path_fun {D : CH.Digraph} {W : Finset ℕ} {p : ℕ → ℕ} {L : ℕ}
    (hp_mem : ∀ j, 1 ≤ j → j ≤ L → p j ∈ W)
    (hp_arc : ∀ j, j < L → D (p j) (p (j + 1)) = true) :
    ∀ a b, a ≤ b → b ≤ L → Walk D W (p a) (p b) (b - a) := by
  intro a b hab hbL
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => exact .refl (p a)
  | succ k ih =>
    exact (ih (by omega) (by omega)).snoc (hp_mem (a + k + 1) (by omega) hbL)
      (hp_arc (a + k) (by omega))

/-- Every subpath of a shortest `p 0`-to-`p L` path in `W` is itself shortest, and `p` is
injective on `0..L`. -/
theorem shortest_walk_subpath {D : CH.Digraph} {W : Finset ℕ} {p : ℕ → ℕ} {L : ℕ}
    (hp_mem : ∀ j, 1 ≤ j → j ≤ L → p j ∈ W)
    (hp_arc : ∀ j, j < L → D (p j) (p (j + 1)) = true)
    (hmin : ∀ m < L, ¬ Walk D W (p 0) (p L) m) :
    (∀ a b m, a ≤ b → b ≤ L → Walk D W (p a) (p b) m → b - a ≤ m) ∧
    (∀ a b, a ≤ L → b ≤ L → p a = p b → a = b) := by
  have hsub : ∀ a b m, a ≤ b → b ≤ L → Walk D W (p a) (p b) m → b - a ≤ m := by
    intro a b m hab hbL wk
    by_contra hlt
    have w1 : Walk D W (p 0) (p a) a := by
      simpa using walk_of_path_fun hp_mem hp_arc 0 a (Nat.zero_le a) (by omega)
    have w3 : Walk D W (p b) (p L) (L - b) :=
      walk_of_path_fun hp_mem hp_arc b L hbL le_rfl
    have wtot := (w1.append wk).append w3
    exact hmin (a + m + (L - b)) (by omega) wtot
  refine ⟨hsub, ?_⟩
  intro a b haL hbL hpeq
  rcases le_total a b with hab | hba
  · have h0 := hsub a b 0 hab hbL (hpeq ▸ .refl (p a))
    omega
  · have h0 := hsub b a 0 hba haL (hpeq.symm ▸ .refl (p b))
    omega

/-- In a set `dirty ⊆ range (L - 1)` of size `≤ K`, any window `[a, a + K]` inside `range (L - 1)`
contains a clean index `d ∉ dirty`. -/
theorem exists_clean_within {dirty : Finset ℕ} {L a K : ℕ}
    (hcard : dirty.card ≤ K) (_hwin : a + K < L - 1) :
    ∃ d, a ≤ d ∧ d ≤ a + K ∧ d ∉ dirty := by
  classical
  by_contra! hall
  have hsub : Icc a (a + K) ⊆ dirty := fun d hd =>
    hall d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega

/-- Extract a shortest walk in `W` between two vertices `u, v ∈ W` whenever some walk exists. -/
theorem exists_shortest_path_fun {D : CH.Digraph} {W : Finset ℕ} {u v : ℕ}
    (hu : u ∈ W) (hex : ∃ m, Walk D W u v m) :
    ∃ (L : ℕ) (p : ℕ → ℕ),
      p 0 = u ∧ p L = v ∧
      (∀ j ≤ L, p j ∈ W) ∧
      (∀ j < L, D (p j) (p (j + 1)) = true) ∧
      (∀ m < L, ¬ Walk D W u v m) := by
  classical
  let L := Nat.find hex
  have hwk : Walk D W u v L := Nat.find_spec hex
  have hmin : ∀ m < L, ¬ Walk D W u v m := fun m hm => Nat.find_min hex hm
  obtain ⟨p, hp0, hpL, hp_step⟩ := hwk.toFun
  refine ⟨L, p, hp0, hpL, ?_, fun j hj => (hp_step j hj).2, hmin⟩
  intro j hjL
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rwa [hp0]
  · have h := (hp_step (j - 1) (by omega)).1
    rwa [show j - 1 + 1 = j by omega] at h

/-- Recursive target-index selector along `nextS` so `dS x ≥ 2` inherits its target from `nextS x`. -/
private def targetKOf (k1S nextS : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => k1S x
  | 1, x => k1S x
  | m + 2, x => targetKOf k1S nextS (m + 1) (nextS x)

/-- **Lemma A.1 (Exact 6-Line Linear Dirty-Vertex Bound):**
Let `p 0 → p 1 → ... → p (L - 1) → p L = y` (`q ≤ L ≤ q + Δ`) be a shortest `p 0`-to-`y` walk
inside `insert y W` (`y ∉ W`, `|W| ≤ q + Δ`, `QFree D (insert y W) q`) with back-arc `y → p 0`.
Assuming every `x ∈ W` reaches `y` in `insert y W`, let `P := (range L).image p`, `S := W \ P`,
and `dirty := (range (L - 1)).filter (fun a => 2 ≤ (outN D (insert y W) (p a)).card)`. Then:
  `dirty.card ≤ if S.card = 0 then Δ - 1 else Δ + S.card` (and hence `dirty.card ≤ 2 * Δ`). -/
theorem linear_dirty_vertex_bound {D : CH.Digraph} {W : Finset ℕ} {p : ℕ → ℕ} {q Δ L y : ℕ}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (_hΔq : 2 * Δ + 1 < q)
    (hyW : y ∉ W) (hWcard : W.card ≤ q + Δ)
    (hqL : q ≤ L) (hLr : L ≤ q + Δ)
    (free : QFree D (insert y W) q)
    (hp_mem : ∀ a < L, p a ∈ W) (hp_y : p L = y)
    (hp_arc : ∀ a < L, D (p a) (p (a + 1)) = true)
    (hy_p0 : D y (p 0) = true)
    (hmin : ∀ m < L, ¬ Walk D (insert y W) (p 0) y m)
    (hreach : ∀ x ∈ W, ∃ m, Walk D (insert y W) x y m) :
    let P := (range L).image p
    let S := W \ P
    let dirty := (range (L - 1)).filter (fun a => 2 ≤ (outN D (insert y W) (p a)).card)
    dirty.card ≤ (if S.card = 0 then Δ - 1 else Δ + S.card) ∧ dirty.card ≤ 2 * Δ := by
  classical
  intro P S dirty
  set Wy := insert y W
  have hp_Wy : ∀ j, 1 ≤ j → j ≤ L → p j ∈ Wy := by
    intro j _ hjL
    rcases Nat.lt_or_eq_of_le hjL with hlt | rfl
    · exact mem_insert_of_mem (hp_mem j hlt)
    · rw [hp_y]; exact mem_insert_self y W
  have hp_Wy0 : ∀ j ≤ L, p j ∈ Wy := by
    intro j hjL
    rcases Nat.lt_or_eq_of_le hjL with hlt | rfl
    · exact mem_insert_of_mem (hp_mem j hlt)
    · rw [hp_y]; exact mem_insert_self y W
  obtain ⟨hshort, hinj⟩ := shortest_walk_subpath hp_Wy hp_arc (by rwa [hp_y])
  have hPsub : P ⊆ W := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hp_mem a (mem_range.mp ha)
  have hPcard : P.card = L := by
    dsimp only [P]
    rw [card_image_of_injOn (fun a ha b hb h => hinj a b (by have := mem_range.mp ha; omega)
      (by have := mem_range.mp hb; omega) h), card_range]
  have hScard_add : S.card + L = W.card := by
    have := card_sdiff_add_card_eq_card hPsub
    dsimp only [S] at this ⊢; omega
  have hScard_le : S.card ≤ Δ := by omega
  -- Helper: any arc `p a → p b` (`a < L - 1`, `b ≤ L`, `b ≠ a + 1`) forces `q ≤ a`!
  have hchord_ge_q : ∀ a < L - 1, ∀ b ≤ L, b ≠ a + 1 → D (p a) (p b) = true → q ≤ a := by
    intro a ha b hbL hne hab
    by_cases hba : a < b
    · have h1 := hshort a b 1 (by omega) hbL (.step (hp_Wy0 b hbL) hab (.refl (p b)))
      omega
    · by_cases heq : a = b
      · subst heq
        exact absurd (.step (hp_Wy0 a (by omega)) hab (.refl (p a)))
          (free (p a) 1 le_rfl (by omega))
      · have hlt : b < a := by omega
        have w_ba := walk_of_path_fun hp_Wy hp_arc b a (by omega) (by omega)
        have w_cyc : Walk D Wy (p b) (p b) (a - b + 1) :=
          w_ba.snoc (hp_Wy0 b hbL) hab
        by_contra ha_lt
        exact free (p b) (a - b + 1) (by omega) (by omega) w_cyc
  -- Helper: every `a ∈ dirty` has some out-neighbor `u ∈ Wy` with `u ≠ p (a + 1)`!
  have hdirty_witness : ∀ a ∈ dirty, ∃ u ∈ Wy, u ≠ p (a + 1) ∧ D (p a) u = true := by
    intro a ha
    obtain ⟨haR, hdeg⟩ := mem_filter.mp ha
    have hne : ((outN D Wy (p a)).erase (p (a + 1))).Nonempty := by
      apply card_pos.mp
      have hmem : p (a + 1) ∈ outN D Wy (p a) :=
        mem_outN.mpr ⟨hp_Wy0 (a + 1) (by have := mem_range.mp haR; omega),
          hp_arc a (by have := mem_range.mp haR; omega)⟩
      dsimp only [Wy] at hmem ⊢
      rw [card_erase_of_mem hmem]; omega
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, (mem_outN.mp (mem_of_mem_erase hu)).1, (mem_erase.mp hu).1,
      (mem_outN.mp (mem_of_mem_erase hu)).2⟩
  -- Case `S.card = 0` (`W = P`): every `a ∈ dirty` lies in `Ico q (L - 1)` of size `≤ Δ - 1`!
  by_cases hS0 : S.card = 0
  · rw [ite_eq_left hS0]
    have hSemp : S = ∅ := card_eq_zero.mp hS0
    have hsub : dirty ⊆ Ico q (L - 1) := by
      intro a ha
      have haL : a < L - 1 := mem_range.mp (mem_filter.mp ha).1
      obtain ⟨u, huWy, hune, hau⟩ := hdirty_witness a ha
      have hub : ∃ b ≤ L, u = p b := by
        rcases mem_insert.mp huWy with rfl | huW
        · exact ⟨L, le_rfl, hp_y.symm⟩
        · have huP : u ∈ P := by
            by_contra hnotP
            have : u ∈ S := mem_sdiff.mpr ⟨huW, hnotP⟩
            rw [hSemp] at this; exact notMem_empty u this
          obtain ⟨b, hbR, rfl⟩ := mem_image.mp huP
          exact ⟨b, (mem_range.mp hbR).le, rfl⟩
      obtain ⟨b, hbL, rfl⟩ := hub
      have hne_idx : b ≠ a + 1 := fun h => hune (by rw [h])
      exact mem_Ico.mpr ⟨hchord_ge_q a haL b hbL hne_idx hau, haL⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    exact ⟨by omega, by omega⟩
  · -- Case `S.card ≥ 1`: forward-bypass intervals `I x` + backward-wrap window `W_back`!
    rw [ite_eq_right hS0]
    -- Every `x ∈ S` reaches `insert y P` in `≥ 1` steps inside `Wy`:
    have hex_S : ∀ x ∈ S, ∃ m, 1 ≤ m ∧ ∃ k ≤ L, Walk D Wy x (p k) m := by
      intro x hxS
      have hxW : x ∈ W := (mem_sdiff.mp hxS).1
      obtain ⟨m, wk⟩ := hreach x hxW
      have hm1 : 1 ≤ m := by
        cases wk with
        | refl => exact (hyW hxW).elim
        | step _ _ _ => omega
      exact ⟨m, hm1, L, le_rfl, by rwa [hp_y]⟩
    let dS : ℕ → ℕ := fun x => if hx : x ∈ S then Nat.find (hex_S x hx) else 0
    have hdS_spec : ∀ x ∈ S, 1 ≤ dS x ∧ ∃ k ≤ L, Walk D Wy x (p k) (dS x) := by
      intro x hxS
      dsimp only [dS]; rw [dite_eq_left hxS]; exact Nat.find_spec (hex_S x hxS)
    have hdS_min : ∀ x ∈ S, ∀ m, 1 ≤ m → m < dS x → ∀ k ≤ L, ¬ Walk D Wy x (p k) m := by
      intro x hxS m hm1 hlt k hkL wk
      have hfind := Nat.find_min (hex_S x hxS) (by dsimp only [dS] at hlt; rw [dite_eq_left hxS] at hlt; exact hlt)
      exact hfind ⟨hm1, k, hkL, wk⟩
    -- Recursive choice of target `kS m x ≤ L` so that `dS x ≥ 2` inherits `kS` from its 1st step `q₁ ∈ S`!
    have hstep_S : ∀ x ∈ S, 2 ≤ dS x →
        ∃ q₁ ∈ S, D x q₁ = true ∧ dS q₁ = dS x - 1 := by
      intro x hxS hd2
      obtain ⟨_, k, hkL, wk⟩ := hdS_spec x hxS
      obtain ⟨m', hm'⟩ : ∃ m', dS x = m' + 1 := ⟨dS x - 1, by omega⟩
      rw [hm'] at wk
      cases wk with
      | @step _ q₁ _ _ hq₁Wy hxq₁ wk' =>
        have hq₁S : q₁ ∈ S := by
          rcases mem_insert.mp hq₁Wy with hq₁y | hq₁W
          · exact (hdS_min x hxS 1 le_rfl (by omega) L le_rfl
              (by rw [hp_y, ← hq₁y]; exact .step hq₁Wy hxq₁ (.refl q₁))).elim
          · by_contra hnotS
            have hq₁P : q₁ ∈ P := by
              by_contra hnotP; exact hnotS (mem_sdiff.mpr ⟨hq₁W, hnotP⟩)
            obtain ⟨b, hbR, rfl⟩ := mem_image.mp hq₁P
            exact hdS_min x hxS 1 le_rfl (by omega) b (mem_range.mp hbR).le
              (.step hq₁Wy hxq₁ (.refl (p b)))
        have hdq₁_le : dS q₁ ≤ m' := by
          dsimp only [dS]; rw [dite_eq_left hq₁S]
          exact Nat.find_min' (hex_S q₁ hq₁S) ⟨by omega, k, hkL, wk'⟩
        have hdq₁_ge : m' ≤ dS q₁ := by
          by_contra hlt
          obtain ⟨hq1, k', hk'L, wkq⟩ := hdS_spec q₁ hq₁S
          exact hdS_min x hxS (dS q₁ + 1) (by omega) (by omega) k' hk'L (.step hq₁Wy hxq₁ wkq)
        exact ⟨q₁, hq₁S, hxq₁, by omega⟩
    -- Build canonical parent `nextS x` (for `x ∈ S` with `dS x ≥ 2`) and canonical target `kS m x`:
    let nextS : ℕ → ℕ := fun x =>
      if h : x ∈ S ∧ 2 ≤ dS x then Classical.choose (hstep_S x h.1 h.2) else x
    have hnextS : ∀ x ∈ S, 2 ≤ dS x →
        nextS x ∈ S ∧ D x (nextS x) = true ∧ dS (nextS x) = dS x - 1 := by
      intro x hxS hd2
      dsimp only [nextS]; rw [dite_eq_left ⟨hxS, hd2⟩]
      exact Classical.choose_spec (hstep_S x hxS hd2)
    have hex_k1 : ∀ x ∈ S, dS x = 1 → ∃ k ≤ L, D x (p k) = true := by
      intro x hxS hd1
      obtain ⟨_, k, hkL, wk⟩ := hdS_spec x hxS
      rw [hd1] at wk
      cases wk with
      | step _ hxk w0 => cases w0; exact ⟨k, hkL, hxk⟩
    let k1S : ℕ → ℕ := fun x =>
      if h : x ∈ S ∧ dS x = 1 then Classical.choose (hex_k1 x h.1 h.2) else 0
    have hk1S : ∀ x ∈ S, dS x = 1 → k1S x ≤ L ∧ D x (p (k1S x)) = true := by
      intro x hxS hd1
      dsimp only [k1S]; rw [dite_eq_left ⟨hxS, hd1⟩]
      exact Classical.choose_spec (hex_k1 x hxS hd1)
    let targetK : ℕ → ℕ → ℕ := targetKOf k1S nextS
    have htargetK : ∀ m, ∀ x ∈ S, dS x = m →
        targetK m x ≤ L ∧ Walk D Wy x (p (targetK m x)) m := by
      intro m
      induction m with
      | zero =>
        intro x hxS h0; have := (hdS_spec x hxS).1; omega
      | succ m' ih =>
        intro x hxS hm
        cases m' with
        | zero =>
          obtain ⟨hkL, hxk⟩ := hk1S x hxS hm
          exact ⟨hkL, .step (hp_Wy0 _ hkL) hxk (.refl _)⟩
        | succ m'' =>
          obtain ⟨hqS, hxq, hdq⟩ := hnextS x hxS (by omega)
          obtain ⟨hkL, wkq⟩ := ih (nextS x) hqS (by omega)
          exact ⟨hkL, .step (mem_insert_of_mem (mem_sdiff.mp hqS).1) hxq wkq⟩
    let S₁ := S.filter (fun x => dS x = 1)
    let S₂ := S.filter (fun x => 2 ≤ dS x)
    have hS12 : S₁.card + S₂.card = S.card := by
      have hdj : Disjoint S₁ S₂ := disjoint_left.mpr fun x h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hun : S₁ ∪ S₂ = S := by
        ext x; simp only [S₁, S₂, mem_union, mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; have := (hdS_spec x hx).1
          by_cases h1 : dS x = 1
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← card_union_of_disjoint hdj, hun]
    -- Claim 3a: `dS x ≤ S₂.card + 1` for every `x ∈ S`!
    have hdS_le : ∀ x ∈ S, dS x ≤ S₂.card + 1 := by
      intro x hxS
      -- Iterating `nextS` `t` times (`t < dS x - 1`) stays in `S₂` with strictly decreasing `dS`:
      let iterN : ℕ → ℕ := fun t => Nat.iterate nextS t x
      have hiter : ∀ t, t ≤ dS x - 1 → iterN t ∈ S ∧ dS (iterN t) = dS x - t := by
        intro t
        induction t with
        | zero => intro _; exact ⟨hxS, by simp [iterN]⟩
        | succ t ih =>
          intro ht
          obtain ⟨htS, htd⟩ := ih (by omega)
          have hnxt := hnextS (iterN t) htS (by omega)
          have heq : iterN (t + 1) = nextS (iterN t) := Function.iterate_succ_apply' nextS t x
          rw [heq]; exact ⟨hnxt.1, by omega⟩
      have hsub : (range (dS x - 1)).image iterN ⊆ S₂ := by
        intro z hz
        obtain ⟨t, htR, rfl⟩ := mem_image.mp hz
        have ht := mem_range.mp htR
        obtain ⟨htS, htd⟩ := hiter t (by omega)
        exact mem_filter.mpr ⟨htS, by omega⟩
      have hinj_it : Set.InjOn iterN (range (dS x - 1) : Set ℕ) := by
        intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' := mem_range.mp ht₁
        have ht₂' := mem_range.mp ht₂
        have h1 := (hiter t₁ (by omega)).2
        have h2 := (hiter t₂ (by omega)).2
        rw [heq] at h1; omega
      have hc := card_le_card hsub
      rw [card_image_of_injOn hinj_it, card_range] at hc
      omega
    -- Claim 3b: Forward-bypass intervals `I x` have union cardinality `≤ 2 * S₁.card + S₂.card`!
    let kOf : ℕ → ℕ := fun x => targetK (dS x) x
    let I : ℕ → Finset ℕ := fun x =>
      (range (L - 1)).filter (fun a => a < kOf x ∧ kOf x ≤ a + 1 + dS x)
    have hI_S1 : ∀ x ∈ S₁, (I x).card ≤ 2 := by
      intro x hx1
      have hd1 : dS x = 1 := (mem_filter.mp hx1).2
      have hsub : I x ⊆ {kOf x - 2, kOf x - 1} := by
        intro a ha
        obtain ⟨_, hlt, hle⟩ := mem_filter.mp ha
        simp only [mem_insert, mem_singleton]; omega
      exact (card_le_card hsub).trans (card_insert_le _ _)
    have hI_step : ∀ x ∈ S, 2 ≤ dS x →
        I x ⊆ insert (kOf x - dS x - 1) (I (nextS x)) := by
      intro x hxS hd2 a ha
      obtain ⟨haR, hlt, hle⟩ := mem_filter.mp ha
      obtain ⟨_, _, hdn⟩ := hnextS x hxS hd2
      have hk_eq : kOf x = kOf (nextS x) := by
        dsimp only [kOf]
        obtain ⟨m'', hm''⟩ : ∃ m'', dS x = m'' + 2 := ⟨dS x - 2, by omega⟩
        rw [hm'', show dS (nextS x) = m'' + 1 by omega]; rfl
      by_cases hbd : kOf x ≤ a + 1 + dS (nextS x)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨haR, by omega, by omega⟩)
      · exact mem_insert.mpr (Or.inl (by omega))
    have hU_bound : ∀ m, ((S.filter (fun x => dS x ≤ m)).biUnion I).card ≤
        2 * S₁.card + (S.filter (fun x => 2 ≤ dS x ∧ dS x ≤ m)).card := by
      intro m
      induction m with
      | zero =>
        have hemp : S.filter (fun x => dS x ≤ 0) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hx; have := (hdS_spec x hx).1; omega
        rw [hemp, biUnion_empty, card_empty]; omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          have hfeq : S.filter (fun x => dS x ≤ 1) = S₁ := by
            ext x; simp only [S₁, mem_filter]
            constructor
            · rintro ⟨hx, hle⟩; exact ⟨hx, by have := (hdS_spec x hx).1; omega⟩
            · rintro ⟨hx, heq⟩; exact ⟨hx, by omega⟩
          rw [hfeq]
          calc (S₁.biUnion I).card ≤ ∑ x ∈ S₁, (I x).card := card_biUnion_le
            _ ≤ ∑ _x ∈ S₁, 2 := sum_le_sum hI_S1
            _ = 2 * S₁.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
            _ ≤ 2 * S₁.card + _ := Nat.le_add_right _ _
        · set A := S.filter (fun x => dS x ≤ m)
          set B := S.filter (fun x => dS x = m + 1)
          have hsplit : S.filter (fun x => dS x ≤ m + 1) = A ∪ B := by
            ext x; simp only [A, B, mem_union, mem_filter, ← and_or_left]
            exact and_congr_right fun _ => by omega
          rw [hsplit, union_biUnion]
          have hnew_sub : B.biUnion I ⊆ A.biUnion I ∪ B.image (fun x => kOf x - dS x - 1) := by
            intro a ha
            obtain ⟨x, hxB, haI⟩ := mem_biUnion.mp ha
            obtain ⟨hxS, hdx⟩ := mem_filter.mp hxB
            have hst := hI_step x hxS (by omega) haI
            rcases mem_insert.mp hst with rfl | haN
            · exact mem_union_right _ (mem_image.mpr ⟨x, hxB, rfl⟩)
            · have hnx := hnextS x hxS (by omega)
              exact mem_union_left _ (mem_biUnion.mpr ⟨nextS x,
                mem_filter.mpr ⟨hnx.1, by omega⟩, haN⟩)
          have hcard1 : (A.biUnion I ∪ B.biUnion I).card ≤ (A.biUnion I).card + B.card := by
            have hsub2 : A.biUnion I ∪ B.biUnion I ⊆
                A.biUnion I ∪ B.image (fun x => kOf x - dS x - 1) :=
              union_subset subset_union_left hnew_sub
            exact (card_le_card hsub2).trans ((card_union_le _ _).trans
              (Nat.add_le_add_left card_image_le _))
          have hS2_split : (S.filter (fun x => 2 ≤ dS x ∧ dS x ≤ m + 1)).card =
              (S.filter (fun x => 2 ≤ dS x ∧ dS x ≤ m)).card + B.card := by
            have hun : S.filter (fun x => 2 ≤ dS x ∧ dS x ≤ m + 1) =
                S.filter (fun x => 2 ≤ dS x ∧ dS x ≤ m) ∪ B := by
              ext x; simp only [B, mem_union, mem_filter, ← and_or_left]
              exact and_congr_right fun _ => by omega
            have hdj : Disjoint (S.filter (fun x => 2 ≤ dS x ∧ dS x ≤ m)) B :=
              disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2; omega
            rw [hun, card_union_of_disjoint hdj]
          omega
    have hF_card : (S.biUnion I).card ≤ 2 * S₁.card + S₂.card := by
      have h1 := hU_bound (S₂.card + 1)
      have hfeq1 : S.filter (fun x => dS x ≤ S₂.card + 1) = S := by
        ext x; simp only [mem_filter, and_iff_left_iff_imp]; exact hdS_le x
      have hfeq2 : S.filter (fun x => 2 ≤ dS x ∧ dS x ≤ S₂.card + 1) = S₂ := by
        ext x; simp only [S₂, mem_filter]
        constructor
        · rintro ⟨hx, h2, _⟩; exact ⟨hx, h2⟩
        · rintro ⟨hx, h2⟩; exact ⟨hx, h2, hdS_le x hx⟩
      rw [hfeq1, hfeq2] at h1; exact h1
    -- Claim 3c: Every `a ∈ dirty` lies in `(S.biUnion I) ∪ Ico (q - (S₂.card + 1)) (L - 1)`!
    let W_back := Ico (q - (S₂.card + 1)) (L - 1)
    have hdirty_sub : dirty ⊆ S.biUnion I ∪ W_back := by
      intro a ha
      have haL : a < L - 1 := mem_range.mp (mem_filter.mp ha).1
      obtain ⟨u, huWy, hune, hau⟩ := hdirty_witness a ha
      by_cases huS : u ∈ S
      · obtain ⟨hkL, wku⟩ := htargetK (dS u) u huS rfl
        have hdu_le := hdS_le u huS
        by_cases hak : a < kOf u
        · have w_ak : Walk D Wy (p a) (p (kOf u)) (1 + dS u) := by
            have := Walk.step (mem_insert_of_mem (mem_sdiff.mp huS).1) hau wku
            rwa [Nat.add_comm]
          have hsh := hshort a (kOf u) (1 + dS u) (by omega) hkL w_ak
          exact mem_union_left _ (mem_biUnion.mpr ⟨u, huS, mem_filter.mpr ⟨mem_range.mpr haL, hak, by omega⟩⟩)
        · have hka : kOf u ≤ a := by omega
          have w_ka := walk_of_path_fun hp_Wy hp_arc (kOf u) a hka (by omega)
          have w_cyc : Walk D Wy (p (kOf u)) (p (kOf u)) ((a - kOf u) + (dS u + 1)) :=
            w_ka.append (.step (mem_insert_of_mem (mem_sdiff.mp huS).1) hau wku)
          have hcyc_gt : q < (a - kOf u) + (dS u + 1) := by
            by_contra hle
            exact free (p (kOf u)) ((a - kOf u) + (dS u + 1)) (by omega) (by omega) w_cyc
          exact mem_union_right _ (mem_Ico.mpr ⟨by omega, haL⟩)
      · have hub : ∃ b ≤ L, u = p b := by
          rcases mem_insert.mp huWy with rfl | huW
          · exact ⟨L, le_rfl, hp_y.symm⟩
          · have huP : u ∈ P := by
              by_contra hnotP; exact huS (mem_sdiff.mpr ⟨huW, hnotP⟩)
            obtain ⟨b, hbR, rfl⟩ := mem_image.mp huP
            exact ⟨b, (mem_range.mp hbR).le, rfl⟩
        obtain ⟨b, hbL, rfl⟩ := hub
        have hne_idx : b ≠ a + 1 := fun h => hune (by rw [h])
        have hqa := hchord_ge_q a haL b hbL hne_idx hau
        exact mem_union_right _ (mem_Ico.mpr ⟨by omega, haL⟩)
    have hWb_card : W_back.card ≤ Δ - S₁.card := by
      dsimp only [W_back]; rw [Nat.card_Ico]; omega
    have hc := (card_le_card hdirty_sub).trans (card_union_le _ _)
    exact ⟨by omega, by omega⟩

/-! ### 2. General-`Δ` Minimal-Fan Core Lemmas (`minFanDelta_*`) -/

/-- All vertices belonging to some minimal `Δ`-collar fan inside `(D, V)`. -/
noncomputable def parabolicFanN (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) : Finset ℕ := by
  classical exact V.filter (fun w => ∃ N' T, IsMinFanDelta D V q Δ N' T ∧ w ∈ N')

theorem mem_parabolicFanN {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ w : ℕ}
    (hfan : IsMinFanDelta D V q Δ N' T) (hw : w ∈ N') : w ∈ parabolicFanN D V q Δ := by
  classical exact mem_filter.mpr ⟨hfan.1 hw, N', T, hfan, hw⟩

theorem parabolicFanN_subset (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) :
    parabolicFanN D V q Δ ⊆ V := by
  classical exact filter_subset _ V

/-- Every minimal `Δ`-fan is sink-free. -/
theorem minFanDelta_sinkFree {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ : ℕ}
    (hq : 1 ≤ q) (hfan : IsMinFanDelta D V q Δ N' T) :
    ∀ z ∈ N', 1 ≤ (outN D N' z).card := by
  classical
  intro z hz
  have hne : (N'.erase z).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hz]; have := hfan.2.2.2.1; omega)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨m, wk⟩ := hfan.2.2.2.2.2.2.1 z hz y (mem_of_mem_erase hy)
  cases wk with
  | refl => exact absurd rfl (mem_erase.mp hy).1
  | @step _ b _ _ hb hzb _ => exact card_pos.mpr ⟨b, mem_outN.mpr ⟨hb, hzb⟩⟩

/-- Every vertex of a minimal `Δ`-fan has internal out-degree `≤ Δ`. -/
theorem minFanDelta_outdeg_le {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ w : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q Δ N' T) (hw : w ∈ N') :
    (outN D N' w).card ≤ Δ :=
  sc_qfree_outdeg_le_delta hq (free.mono_set hfan.1) (by have := hfan.2.2.2.1; omega)
    hfan.2.2.2.2.1 hfan.2.2.2.2.2.2.1 hw

/-- **6-Line `CHdegAt q 2` Core Size Bound (`minFanDelta_V1_card_ge`):**
For any minimal `Δ`-fan `(N', T)` with `a := N'.card - (q + 1)` (`0 ≤ a ≤ Δ - 1`) and
`V₁ := N'.filter (fun w => (outN D N' w).card = 1)`:
`q - a ≤ V₁.card ∧ (N' \ V₁).card ≤ 2 * a + 1` (and when `a = 0`, `V₁.card = q + 1`). -/
theorem minFanDelta_V1_card_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q Δ N' T) :
    let a := N'.card - (q + 1)
    let V1 := N'.filter (fun w => (outN D N' w).card = 1)
    q - a ≤ V1.card ∧ (N' \ V1).card ≤ 2 * a + 1 ∧ (a = 0 → V1.card = q + 1) := by
  intro a V1
  have hmin1 := minFanDelta_sinkFree (by omega) hfan
  have hN'ge := hfan.2.2.2.1
  have hN'ne : N'.Nonempty := card_pos.mp (by omega)
  have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
    (free.mono_set hfan.1) hmin1 hN'ne
  have hsum_eq : ∑ x ∈ N', (2 - (outN D N' x).card) = V1.card := by
    have hpt : ∀ x ∈ N', 2 - (outN D N' x).card = if (outN D N' x).card = 1 then 1 else 0 := by
      intro x hx; have := hmin1 x hx; split_ifs <;> omega
    rw [sum_congr rfl hpt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq] at hdef
  have hsdiff : (N' \ V1).card + V1.card = N'.card :=
    card_sdiff_add_card_eq_card (filter_subset _ N')
  refine ⟨by omega, by omega, ?_⟩
  intro ha0
  have hcard1 : N'.card = q + 1 := by omega
  have hdeg1 := qfree_card_succ_outdeg_one (by omega) (free.mono_set hfan.1) hcard1 hmin1
  have hV1eq : V1 = N' := by
    ext x; simp only [V1, mem_filter, and_iff_left_iff_imp]; exact hdeg1 x
  rw [hV1eq, hcard1]

private theorem bfs_nonempty_of_le_p {D : CH.Digraph} {W : Finset ℕ} {u : ℕ} (hu : u ∈ W) :
    ∀ {L i}, i ≤ L → (bfs D W u L).Nonempty → (bfs D W u i).Nonempty
  | 0, i, hi, hne => by rw [Nat.le_zero.mp hi]; exact hne
  | L + 1, i, hi, hne => by
      by_cases heq : i = L + 1
      · rw [heq]; exact hne
      · obtain ⟨z, hz⟩ := hne
        obtain ⟨p, hp, _⟩ := bfs_parent hu (by omega : 1 ≤ L + 1) hz
        rw [Nat.add_sub_cancel] at hp
        exact bfs_nonempty_of_le_p hu (by omega) ⟨p, hp⟩

/-- Every vertex `x ∈ N'` reaches a `V₁` vertex within `≤ 2 * (N'.card - (q + 1)) + 1` steps inside `N'`. -/
theorem minFanDelta_dist_V1_le {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ x : ℕ}
    (hq2 : 2 ≤ q) (hΔq : Δ < q) (free : QFree D V q) (hfan : IsMinFanDelta D V q Δ N' T)
    (hx : x ∈ N') :
    ∃ v₁ ∈ N', (outN D N' v₁).card = 1 ∧
      ∃ m ≤ 2 * (N'.card - (q + 1)) + 1, Walk D N' x v₁ m := by
  let V1 := N'.filter (fun w => (outN D N' w).card = 1)
  obtain ⟨hV1ge, hHle, _⟩ := minFanDelta_V1_card_ge hq2 free hfan
  have hN'le := hfan.2.2.2.2.1
  classical
  obtain ⟨v0, hv0⟩ := card_pos.mp (by dsimp only [V1]; omega : 0 < V1.card)
  have hex : ∃ l, (ball D N' x l ∩ V1).Nonempty := by
    obtain ⟨l, wk⟩ := hfan.2.2.2.2.2.2.1 x hx v0 (mem_filter.mp hv0).1
    exact ⟨l, v0, mem_inter.mpr ⟨mem_ball.mpr ⟨(mem_filter.mp hv0).1, l, le_rfl, wk⟩, hv0⟩⟩
  let d := Nat.find hex
  obtain ⟨v₁, hv₁⟩ := Nat.find_spec hex
  obtain ⟨hv₁B, hv₁V1⟩ := mem_inter.mp hv₁
  have hd_le : d ≤ 2 * (N'.card - (q + 1)) + 1 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · omega
    · have hnotPrev : ¬ (ball D N' x (d - 1) ∩ V1).Nonempty := Nat.find_min hex (by omega)
      have hv₁NotPrev : v₁ ∉ ball D N' x (d - 1) := fun hm =>
        hnotPrev ⟨v₁, mem_inter.mpr ⟨hm, hv₁V1⟩⟩
      have hv₁Layer : v₁ ∈ bfs D N' x d := by
        rw [bfs_pos (by omega)]; exact mem_sdiff.mpr ⟨hv₁B, hv₁NotPrev⟩
      have hsub : (range d).biUnion (bfs D N' x) ⊆ N' \ V1 := by
        refine biUnion_subset.mpr fun i hi z hz => ?_
        have hid : i ≤ d - 1 := by have := mem_range.mp hi; omega
        have hzB : z ∈ ball D N' x (d - 1) := by
          have hzBi : z ∈ ball D N' x i := by
            cases i with
            | zero => rw [bfs_zero, mem_singleton] at hz; subst hz; exact self_mem_ball hx
            | succ i' => rw [bfs_pos (Nat.succ_ne_zero i')] at hz; exact (mem_sdiff.mp hz).1
          exact ball_mono hid hzBi
        have hzNotV1 : z ∉ V1 := fun hm => hnotPrev ⟨z, mem_inter.mpr ⟨hzB, hm⟩⟩
        exact mem_sdiff.mpr ⟨bfs_sub hx i hz, hzNotV1⟩
      have hle := card_le_card hsub
      rw [card_biUnion (fun i _ j _ hne => bfs_disj i j hne)] at hle
      have hge : d ≤ ∑ i ∈ range d, (bfs D N' x i).card := by
        calc d = ∑ _i ∈ range d, 1 := by rw [sum_const, card_range, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ range d, (bfs D N' x i).card :=
              sum_le_sum fun i hi =>
                card_pos.mpr (bfs_nonempty_of_le_p hx (by have := mem_range.mp hi; omega) ⟨v₁, hv₁Layer⟩)
      have hN'ge := hfan.2.2.2.1
      dsimp only [V1] at hle
      omega
  obtain ⟨_, m, hmd, wk⟩ := mem_ball.mp hv₁B
  exact ⟨v₁, (mem_filter.mp hv₁V1).1, (mem_filter.mp hv₁V1).2, m, by omega, wk⟩

/-- Every `v₁ ∈ V₁(N')` is complete to `T`. -/
theorem minFanDelta_V1_complete_T {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ v₁ : ℕ}
    (hfan : IsMinFanDelta D V q Δ N' T) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hv₁ : v₁ ∈ N') (hd1 : (outN D N' v₁).card = 1) :
    T ⊆ outN D V v₁ := by
  classical
  have hsplit : outN D V v₁ ⊆ outN D N' v₁ ∪ outN D T v₁ := by
    intro y hy
    rcases mem_union.mp (hfan.2.2.2.2.2.2.2 v₁ hv₁ hy) with hyN' | hyT
    · exact mem_union_left _ (mem_outN.mpr ⟨hyN', (mem_outN.mp hy).2⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
  have hc := (reg v₁ (hfan.1 hv₁)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
  rw [hd1] at hc
  have hTeq : outN D T v₁ = T :=
    eq_of_subset_of_card_le outN_subset (by rw [hfan.2.2.2.2.2.1]; omega)
  intro t ht
  rw [← hTeq] at ht
  exact mem_outN.mpr ⟨hfan.2.1 (mem_outN.mp ht).1, (mem_outN.mp ht).2⟩

/-- No walk of length `m` with `m + 2 * Δ ≤ q` leads from `T` back into `N'`. -/
theorem minFanDelta_no_short_walk_T_to_N' {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ t x m : ℕ}
    (hq2 : 2 ≤ q) (hΔq : Δ < q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hfan : IsMinFanDelta D V q Δ N' T) (ht : t ∈ T) (hx : x ∈ N') (hm : m + 2 * Δ ≤ q) :
    ¬ Walk D V t x m := by
  intro wk1
  obtain ⟨v₁, hv₁N', hd1, j, hj_le, wk2⟩ := minFanDelta_dist_V1_le hq2 hΔq free hfan hx
  have hN'ge := hfan.2.2.2.1
  have hN'le := hfan.2.2.2.2.1
  have hv₁t : D v₁ t = true := (mem_outN.mp (minFanDelta_V1_complete_T hfan reg hv₁N' hd1 ht)).2
  exact free v₁ (m + j + 1) (by omega) (by omega)
    (.step (hfan.2.1 ht) hv₁t (wk1.append (wk2.mono hfan.1)))

/-- For `T₀ ⊆ T` and `s + 2 * Δ - 1 ≤ q`, `setBall2 D V T₀ (s - 1)` is disjoint from `N'`. -/
theorem minFanDelta_ball_disj {D : CH.Digraph} {V N' T T₀ : Finset ℕ} {q Δ s : ℕ}
    (hq2 : 2 ≤ q) (hΔq : Δ < q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hfan : IsMinFanDelta D V q Δ N' T) (hT₀ : T₀ ⊆ T) (hs1 : 1 ≤ s) (hsq : s + 2 * Δ ≤ q + 1) :
    Disjoint (setBall2 D V T₀ (s - 1)) N' := by
  refine disjoint_left.mpr fun x hxb hxN' => ?_
  obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk (hT₀.trans hfan.2.1) (s - 1) x hxb
  exact minFanDelta_no_short_walk_T_to_N' hq2 hΔq free reg hfan (hT₀ ht) hxN' (by omega) wk

/-- Internal ball growth inside any minimal `Δ`-fan: `k_w + s - 1 ≤ (puncture D N' w s).card`. -/
theorem minFanDelta_internal_puncture_ge {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ w : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hfan : IsMinFanDelta D V q Δ N' T) (hw : w ∈ N') :
    ∀ s, 1 ≤ s → (outN D N' w).card + s - 1 ≤ q →
      (outN D N' w).card + s - 1 ≤ (puncture D N' w s).card := by
  classical
  have hfreeN' : QFree D N' q := free.mono_set hfan.1
  have hmin1 := minFanDelta_sinkFree (by omega) hfan
  intro s hs1
  induction s, hs1 using Nat.le_induction with
  | base =>
    intro _
    rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hfreeN' (by omega) hw]
    omega
  | succ s hs1 ih =>
    intro hcap
    have hprev := ih (by omega)
    by_cases hbig : (outN D N' w).card + s ≤ (puncture D N' w s).card
    · exact hbig.trans (card_le_card (puncture_mono (by omega)))
    · have hBcard : (ball D N' w s).card ≤ q := by
        rw [ball_card_puncture hw s]; omega
      obtain ⟨u, huB, hsink⟩ := exists_sink (hfreeN'.mono_set ball_subset)
        ⟨w, self_mem_ball hw⟩ hBcard
      have huN' : u ∈ N' := ball_subset huB
      obtain ⟨y, hy⟩ := card_pos.mp (hmin1 u huN')
      obtain ⟨hyN', huy⟩ := mem_outN.mp hy
      have hyNotB : y ∉ ball D N' w s := fun hm => hsink y hm huy
      have hyNext : y ∈ ball D N' w (s + 1) := by
        obtain ⟨_, l, hl, wk⟩ := mem_ball.mp huB
        exact mem_ball.mpr ⟨hyN', l + 1, by omega, wk.snoc hyN' huy⟩
      have hyNew : y ∈ puncture D N' w (s + 1) \ puncture D N' w s := by
        have hyNotW : y ≠ w := fun he => by subst he; exact hyNotB (self_mem_ball hw)
        rw [ball_eq_insert_puncture hw (s + 1), mem_insert] at hyNext
        have hyNotPs : y ∉ puncture D N' w s := fun hm =>
          hyNotB (by rw [ball_eq_insert_puncture hw s]; exact mem_insert_of_mem hm)
        exact mem_sdiff.mpr ⟨hyNext.resolve_left hyNotW, hyNotPs⟩
      have hsub : insert y (puncture D N' w s) ⊆ puncture D N' w (s + 1) :=
        insert_subset (mem_sdiff.mp hyNew).1 (puncture_mono (by omega))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (mem_sdiff.mp hyNew).2] at hc
      omega

/-- Internal puncture `puncture D N' w s` embeds into `puncture D V w s ∩ N'`. -/
theorem minFanDelta_internal_puncture_sub {D : CH.Digraph} {V N' : Finset ℕ} {w s : ℕ}
    (hN'V : N' ⊆ V) (hw : w ∈ N') :
    puncture D N' w s ⊆ puncture D V w s ∩ N' :=
  minFan2_internal_puncture_sub hN'V hw

/-- Every `x ∈ setLayer2 D V T₀ i` (`2 ≤ i`) has a parent in `setLayer2 D V T₀ (i - 1)`. -/
theorem setLayer2_parent {D : CH.Digraph} {V T₀ : Finset ℕ} {i x : ℕ}
    (hi : 2 ≤ i) (hx : x ∈ setLayer2 D V T₀ i) :
    ∃ p ∈ setLayer2 D V T₀ (i - 1), D p x = true := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  have h1 : x ∈ setBall2 D V T₀ (m + 1) \ setBall2 D V T₀ m := hx
  obtain ⟨hx1, hx0⟩ := mem_sdiff.mp h1
  unfold setBall2 at hx1
  rcases mem_union.mp hx1 with hprev | hnew
  · exact (hx0 hprev).elim
  · obtain ⟨_, p, hpB, hpx⟩ := mem_filter.mp hnew
    rw [show m + 2 - 1 = m + 1 by omega]
    cases m with
    | zero =>
      exact ⟨p, hpB, hpx⟩
    | succ m' =>
      have hpNot : p ∉ setBall2 D V T₀ m' := by
        intro hpm'
        have hxprev : x ∈ setBall2 D V T₀ (m' + 1) := by
          unfold setBall2
          exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hnew).1, p, hpm', hpx⟩)
        exact hx0 hxprev
      exact ⟨p, mem_sdiff.mpr ⟨hpB, hpNot⟩, hpx⟩

/-! ### 3. Clean Layer Systems & Theorem 3.1' (Strong At-Most-One Back-Arc Theorem) -/

/-- A closed `(q + Δ + 1)`-superfan `(C', T₀)`: strongly connected, `q`-free, size `q + Δ + 1`,
disjoint from `T₀` (`|T₀| = q + Δ - 1`), and closed into `C' ∪ T₀`.
(Exact `H_{spiral-closed}` obstruction to `Theorem 3.1'(d)` when `|L (i - 1) ∪ {y*}| = r + 1`.) -/
def IsSuperFanPlus (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) (C' T₀ : Finset ℕ) : Prop :=
  C' ⊆ V ∧ T₀ ⊆ V ∧ Disjoint C' T₀ ∧
  C'.card = q + Δ + 1 ∧ T₀.card = q + Δ - 1 ∧
  (∀ x ∈ C', ∀ y ∈ C', ∃ m, Walk D C' x y m) ∧
  (∀ z ∈ C', outN D V z ⊆ C' ∪ T₀)

/-- Every `(q + Δ + 1)`-superfan has `|V₁(C')| ≥ q - Δ` vertices of internal out-degree `1`
(each complete to `T₀`). -/
theorem superFanPlus_V1_card_ge {D : CH.Digraph} {V C' T₀ : Finset ℕ} {q Δ : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q) (hsf : IsSuperFanPlus D V q Δ C' T₀) :
    let V1 := C'.filter (fun w => (outN D C' w).card = 1)
    q - Δ ≤ V1.card := by
  intro V1
  have hCne : C'.Nonempty := card_pos.mp (by have := hsf.2.2.2.1; omega)
  have hmin1 : ∀ z ∈ C', 1 ≤ (outN D C' z).card := by
    classical
    intro z hz
    have hne : (C'.erase z).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hz]; have := hsf.2.2.2.1; omega)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨m, wk⟩ := hsf.2.2.2.2.2.1 z hz y (mem_of_mem_erase hy)
    cases wk with
    | refl => exact absurd rfl (mem_erase.mp hy).1
    | @step _ b _ _ hb hzb _ => exact card_pos.mpr ⟨b, mem_outN.mpr ⟨hb, hzb⟩⟩
  have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := 2) hq2)
    (free.mono_set hsf.1) hmin1 hCne
  have hsum_eq : ∑ x ∈ C', (2 - (outN D C' x).card) = V1.card := by
    have hpt : ∀ x ∈ C', 2 - (outN D C' x).card = if (outN D C' x).card = 1 then 1 else 0 := by
      intro x hx; have := hmin1 x hx; split_ifs <;> omega
    rw [sum_congr rfl hpt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq, hsf.2.2.2.1] at hdef
  omega

/-- **Clean Layer System (`IsCleanLayerSystem`):**
Encapsulates the `V₀^q` BFS structure uniformly for BOTH `L = bfs D V v` (`shift = 0`, `v ∉ F_full`)
AND `L = setLayer2 D V T_w` (`shift = k_w ≤ Δ`, `v ∈ F_full`), up to layer `b₁ + 1`. -/
structure IsCleanLayerSystem (D : CH.Digraph) (V : Finset ℕ) (q Δ b₁ shift : ℕ)
    (L : ℕ → Finset ℕ) : Prop where
  hshift : shift ≤ Δ
  sub : ∀ i, 1 ≤ i → i ≤ b₁ + 1 → L i ⊆ V
  disj : ∀ i j, 1 ≤ i → i ≤ b₁ + 1 → 1 ≤ j → j ≤ b₁ + 1 → i ≠ j → Disjoint (L i) (L j)
  stepL : ∀ i, 1 ≤ i → i ≤ b₁ → ∀ x ∈ L i, outN D V x ⊆ (Icc 1 (i + 1)).biUnion L
  parentL : ∀ i, 2 ≤ i → i ≤ b₁ + 1 → ∀ x ∈ L i, ∃ p ∈ L (i - 1), D p x = true
  hL1 : (L 1).card = q + Δ - shift
  hDrop : ∀ i, 1 ≤ i → i ≤ b₁ →
    (HasMinFanDelta D V q Δ (L i) (L (i + 1)) → (L (i + 1)).card = q + Δ - 1) ∧
    (¬ HasMinFanDelta D V q Δ (L i) (L (i + 1)) → (L (i + 1)).card = q + Δ)
  hnoNdf : ∀ i, 1 ≤ i → i ≤ b₁ →
    ¬ HasMinFanDelta D V q Δ (L i) (L (i + 1)) → (L i ∩ parabolicFanN D V q Δ).card < q
  hnoSuperFan : ∀ i, 2 ≤ i → i ≤ b₁ → ∀ y ∈ L i,
    ¬ IsSuperFanPlus D V q Δ (insert y (L (i - 1))) ((L i).erase y)

private theorem clean_card_bounds {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ} (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    {i : ℕ} (hi1 : 1 ≤ i) (hib : i ≤ b₁ + 1) :
    (L i).card ≤ q + Δ ∧ (2 ≤ i → q + Δ - 1 ≤ (L i).card) := by
  by_cases hi2 : 2 ≤ i
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hd := hC.hDrop m (by omega) (by omega)
    by_cases hf : HasMinFanDelta D V q Δ (L m) (L (m + 1))
    · have := hd.1 hf; exact ⟨by omega, fun _ => by omega⟩
    · have := hd.2 hf; exact ⟨by omega, fun _ => by omega⟩
  · have hi_eq : i = 1 := by omega
    subst hi_eq; exact ⟨by rw [hC.hL1]; omega, fun h => absurd h (by omega)⟩

private theorem clean_parent_walk {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ} (hC : IsCleanLayerSystem D V q Δ b₁ shift L) :
    ∀ {m i x}, 1 ≤ m → m ≤ i → i ≤ b₁ + 1 → x ∈ L i →
      ∃ u ∈ L m, Walk D ((Icc m i).biUnion L) u x (i - m) := by
  intro m i x hm1 hmi hib hx
  obtain ⟨k, rfl⟩ : ∃ k, i = m + k := ⟨i - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  clear hmi
  induction k generalizing x with
  | zero => exact ⟨x, hx, .refl x⟩
  | succ k ih =>
    obtain ⟨p, hp, hpx⟩ := hC.parentL (m + k + 1) (by omega) hib x hx
    rw [show m + k + 1 - 1 = m + k by omega] at hp
    obtain ⟨u, hu, wk⟩ := ih (by omega) hp
    have hsub : (Icc m (m + k)).biUnion L ⊆ (Icc m (m + k + 1)).biUnion L :=
      biUnion_subset_biUnion_of_subset_left L (Icc_subset_Icc_right (by omega))
    have hx_mem : x ∈ (Icc m (m + k + 1)).biUnion L :=
      mem_biUnion.mpr ⟨m + k + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, hx⟩
    exact ⟨u, hu, (wk.mono hsub).snoc hx_mem hpx⟩

/-- **Inductive Back-Arc Invariant (`LayerBackInv`) for Theorem 3.1':**
At layer `i`: at most one back-arc vertex `yOpt : Option ℕ` (`none` on every drop layer);
`T₀(i) = L i \ {y*}` sends `0` arcs to `U_i ∪ {y*}`; and whenever `yOpt = some y*`, `y*` sends
`0` arcs to `Icc 1 (i - 2)`, sends `≥ 1` arc to `L (i + 1)`, and sits on an injective path
`p 0 → ... → p len = y*` (`q ≤ len ≤ r`, `p a ∈ L (i - 1)`) with `≤ 2 * Δ` dirty indices whose
clean indices are complete to `T₀(i)`. -/
def LayerBackInv (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) (L : ℕ → Finset ℕ) (i : ℕ) : Prop :=
  ∃ (yOpt : Option ℕ),
    (∀ y, yOpt = some y → y ∈ L i ∧ (L i).card = q + Δ) ∧
    (∀ x ∈ L i, (∀ y, yOpt = some y → x ≠ y) →
      Disjoint (outN D V x) ((Icc 1 (i - 1)).biUnion L) ∧
      (∀ y, yOpt = some y → D x y ≠ true)) ∧
    (∀ y, yOpt = some y →
      2 ≤ i ∧
      Disjoint (outN D V y) ((Icc 1 (i - 2)).biUnion L) ∧
      (outN D V y ∩ L (i + 1)).Nonempty ∧
      (∃ (len : ℕ) (p : ℕ → ℕ) (dirty : Finset ℕ),
        q ≤ len ∧ len ≤ q + Δ ∧ p len = y ∧
        (∀ a < len, p a ∈ L (i - 1)) ∧
        (∀ a b, a ≤ len → b ≤ len → p a = p b → a = b) ∧
        (∀ a < len, D (p a) (p (a + 1)) = true) ∧
        D y (p 0) = true ∧
        dirty.card ≤ 2 * Δ ∧
        (∀ a < len - 1, a ∉ dirty →
          ∀ x ∈ L i, x ≠ y → D (p a) x = true)))

/-- From `LayerBackInv`, `y*` reaches every `x ∈ L i \ {y*}` in `≤ 2 * Δ + 2` steps inside
`L (i - 1) ∪ L i`. -/
private theorem layerBackInv_ystar_reaches_T0 {D : CH.Digraph} {q Δ i y x : ℕ}
    {L : ℕ → Finset ℕ}
    (hΔq : 2 * Δ + 2 < q)
    (hbi : ∃ (len : ℕ) (p : ℕ → ℕ) (dirty : Finset ℕ),
      q ≤ len ∧ len ≤ q + Δ ∧ p len = y ∧
      (∀ a < len, p a ∈ L (i - 1)) ∧
      (∀ a b, a ≤ len → b ≤ len → p a = p b → a = b) ∧
      (∀ a < len, D (p a) (p (a + 1)) = true) ∧
      D y (p 0) = true ∧
      dirty.card ≤ 2 * Δ ∧
      (∀ a < len - 1, a ∉ dirty → ∀ z ∈ L i, z ≠ y → D (p a) z = true))
    (hxL : x ∈ L i) (hxne : x ≠ y) :
    ∃ m ≤ 2 * Δ + 2, Walk D (L (i - 1) ∪ L i) y x m := by
  obtain ⟨len, p, dirty, hqL, _, _, hpL, _, hparc, hyp0, hdcard, hclean⟩ := hbi
  obtain ⟨d, _, hd_le, hd_not⟩ := exists_clean_within (L := len) (a := 0) (K := 2 * Δ)
    hdcard (by omega)
  have hmemU : ∀ j, 1 ≤ j → j ≤ d → p j ∈ L (i - 1) ∪ L i := fun j _ hjd =>
    mem_union_left _ (hpL j (by omega))
  have w0d : Walk D (L (i - 1) ∪ L i) (p 0) (p d) d := by
    simpa using walk_of_path_fun hmemU (fun j hj => hparc j (by omega)) 0 d (Nat.zero_le d) le_rfl
  have hpdx : D (p d) x = true := hclean d (by omega) hd_not x hxL hxne
  have wtot : Walk D (L (i - 1) ∪ L i) y x (d + 2) := by
    have w1 : Walk D (L (i - 1) ∪ L i) y (p d) (d + 1) :=
      .step (mem_union_left _ (hpL 0 (by omega))) hyp0 w0d
    exact w1.snoc (mem_union_right _ hxL) hpdx
  exact ⟨d + 2, by omega, wtot⟩

/-- **Zero-Loss `CHdegAt q 2` Backward Pullback (`clean_layer_pullback_ch2`):**
Requires ONLY `CHdegAt q 2` (`above_diagonal_all`) and `LayerBackInv` on layer `s` — ZERO
`SuperRelV` or `Route1BConservation` needed! Proves
`min A.card (if s = 1 then q + Δ - shift else q + Δ - 1) ≤ |{u ∈ L s : (outN D V u ∩ A).Nonempty}|`. -/
theorem clean_layer_pullback_ch2 {D : CH.Digraph} {V A : Finset ℕ} {q Δ b₁ shift s : ℕ}
    {L : ℕ → Finset ℕ}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (hΔq : Δ < q)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (hs1 : 1 ≤ s) (hsb : s ≤ b₁)
    (hInv : LayerBackInv D V q Δ L s)
    (hAsub : A ⊆ L (s + 1)) :
    let S := (L s).filter (fun u => (outN D V u ∩ A).Nonempty)
    min A.card (if s = 1 then q + Δ - shift else q + Δ - 1) ≤ S.card := by
  classical
  intro S
  set r := q + Δ
  obtain ⟨yOpt, hySpec, hT0_clean, hyProp⟩ := hInv
  set W' := (L s \ S).filter (fun u => ∀ y, yOpt = some y → u ≠ y)
  by_contra hlt
  have hS_lt_A : S.card < A.card := by omega
  have hS_lt_cap : S.card < (if s = 1 then r - shift else r - 1) := by omega
  have hW'_ne : W'.Nonempty := by
    apply card_pos.mp
    have hLS : (L s \ S).card + S.card = (L s).card :=
      card_sdiff_add_card_eq_card (filter_subset _ (L s))
    cases hy : yOpt with
    | none =>
      have hWeq : W' = L s \ S := by
        ext u; simp only [W', hy, mem_filter, and_iff_left_iff_imp]; intro _ y h; cases h
      rw [hWeq]
      by_cases hs_eq : s = 1
      · subst hs_eq; have := hC.hL1; simp only [↓reduceIte] at hS_lt_cap; omega
      · have := (clean_card_bounds hC hs1 (by omega)).2 (by omega)
        simp only [hs_eq, ↓reduceIte] at hS_lt_cap; omega
    | some y =>
      have hLs_eq : (L s).card = r := (hySpec y hy).2
      have hWsub : (L s \ S).erase y ⊆ W' := by
        intro u hu
        refine mem_filter.mpr ⟨mem_of_mem_erase hu, fun y' hy' => ?_⟩
        rw [hy] at hy'; cases hy'; exact (mem_erase.mp hu).1
      have her := card_le_card hWsub
      have h1 : (L s \ S).card - 1 ≤ ((L s \ S).erase y).card := pred_card_le_card_erase
      by_cases hs_eq : s = 1
      · subst hs_eq; have := (hyProp y hy).1; omega
      · simp only [hs_eq, ↓reduceIte] at hS_lt_cap; omega
  set T_out := S ∪ (L (s + 1) \ A)
  have hW'subL : W' ⊆ L s := (filter_subset _ _).trans sdiff_subset
  have hW'V : W' ⊆ V := hW'subL.trans (hC.sub s hs1 (by omega))
  have hToutV : T_out ⊆ V := union_subset
    ((filter_subset _ (L s)).trans (hC.sub s hs1 (by omega)))
    (sdiff_subset.trans (hC.sub (s + 1) (by omega) (by omega)))
  have hW'disjT : Disjoint W' T_out := by
    refine disjoint_union_right.mpr ⟨?_, ?_⟩
    · exact disjoint_sdiff_self_left.mono_left (filter_subset _ _)
    · exact (hC.disj s (s + 1) hs1 (by omega) (by omega) (by omega) (by omega)).mono hW'subL sdiff_subset
  have hTout_card : T_out.card = S.card + (L (s + 1)).card - A.card := by
    have hdj : Disjoint S (L (s + 1) \ A) :=
      (hC.disj s (s + 1) hs1 (by omega) (by omega) (by omega) (by omega)).mono
        (filter_subset _ _) sdiff_subset
    rw [card_union_of_disjoint hdj]
    have := card_sdiff_add_card_eq_card hAsub
    omega
  have hLs1_le : (L (s + 1)).card ≤ r := (clean_card_bounds hC (by omega) (by omega)).1
  have hW'_cl : ∀ u ∈ W', outN D V u ⊆ W' ∪ T_out := by
    intro u hu x hx
    obtain ⟨huSD, huNotY⟩ := mem_filter.mp hu
    have huL : u ∈ L s := (mem_sdiff.mp huSD).1
    have huNotS : u ∉ S := (mem_sdiff.mp huSD).2
    obtain ⟨hnoBack, hnoY⟩ := hT0_clean u huL huNotY
    have hst := hC.stepL s hs1 hsb u huL hx
    obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hst
    obtain ⟨hj1, hjs⟩ := mem_Icc.mp hj
    by_cases hjb : j ≤ s - 1
    · exfalso
      exact disjoint_left.mp hnoBack hx (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, hxj⟩)
    · by_cases hjeq : j = s
      · have hxL : x ∈ L s := hjeq ▸ hxj
        by_cases hxS : x ∈ S
        · exact mem_union_right _ (mem_union_left _ hxS)
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxL, hxS⟩, fun y hy => ?_⟩)
          intro hxy; rw [hxy] at hx; exact hnoY y hy (mem_outN.mp hx).2
      · have hj1eq : j = s + 1 := by omega
        have hxL1 : x ∈ L (s + 1) := hj1eq ▸ hxj
        have hxNotA : x ∉ A := fun hxA =>
          huNotS (mem_filter.mpr ⟨huL, ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩⟩)
        exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hxL1, hxNotA⟩))
  have hW'_deg : ∀ u ∈ W', r - T_out.card ≤ (outN D W' u).card := by
    intro u hu
    have hsplit : outN D V u ⊆ outN D W' u ∪ T_out := fun x hx => by
      rcases mem_union.mp (hW'_cl u hu hx) with hxW | hxT
      · exact mem_union_left _ (mem_outN.mpr ⟨hxW, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ hxT
    have hc := (reg u (hW'V hu)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
    omega
  have hW'_le : W'.card ≤ r := (card_le_card hW'subL).trans (clean_card_bounds hC hs1 (by omega)).1
  by_cases hTlt : T_out.card + 1 < r
  · have hbig := above_diagonal_all (q := q) (r := 2) hq2 D W' hW'_ne
      (fun u hu => by have := hW'_deg u hu; omega) (free.mono_set hW'V)
    omega
  · have hTeq : T_out.card = r - 1 := by omega
    have hLs1_eq : (L (s + 1)).card = r := by omega
    have hnoMF : ¬ HasMinFanDelta D V q Δ (L s) (L (s + 1)) := by
      intro hmf; have := (hC.hDrop s hs1 hsb).1 hmf; omega
    obtain ⟨N', hN'W', hN'fan⟩ := exists_minFanDelta_of_closed_sinkFree hq2 (by omega)
      free hW'V hToutV hW'disjT hW'_ne hW'_le (by omega)
      (fun u hu => by have := hW'_deg u hu; omega) hW'_cl (fun u hu => (reg u (hW'V hu)).ge)
    have hN'inter : N' ⊆ L s ∩ parabolicFanN D V q Δ := fun w hw =>
      mem_inter.mpr ⟨hW'subL (hN'W' hw), mem_parabolicFanN hN'fan hw⟩
    have hc1 := hN'fan.2.2.2.1.trans (card_le_card hN'inter)
    have hc2 := hC.hnoNdf s hs1 hsb hnoMF
    omega

/-- Iterated `CHdegAt q 2` pullback across `t` consecutive clean layers (`m + t = j`). -/
private theorem clean_layer_pullback_iter {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (hΔq : Δ < q)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L) :
    ∀ t m (A : Finset ℕ), 1 ≤ m → m + t ≤ b₁ + 1 →
      (∀ s, m ≤ s → s < m + t → LayerBackInv D V q Δ L s) →
      A ⊆ L (m + t) →
      ∃ S ⊆ L m,
        min A.card (if m = 1 then min (q + Δ - shift) (q + Δ - 1) else q + Δ - 1) ≤ S.card ∧
        (∀ u ∈ S, ∃ x ∈ A, Walk D V u x t) := by
  intro t
  induction t with
  | zero =>
    intro m A _ _ _ hA
    refine ⟨A, hA, min_le_left _ _, fun u hu => ⟨u, hu, .refl u⟩⟩
  | succ t ih =>
    intro m A hm1 hmt hInvs hA
    have hstep := clean_layer_pullback_ch2 hq2 hΔ1 hΔq free reg hC (s := m + t) (by omega) (by omega)
      (hInvs (m + t) (by omega) (by omega)) hA
    set S1 := (L (m + t)).filter (fun u => (outN D V u ∩ A).Nonempty)
    obtain ⟨S0, hS0L, hS0card, hS0wk⟩ := ih m S1 hm1 (by omega)
      (fun s hms hsmt => hInvs s hms (by omega)) (filter_subset _ _)
    refine ⟨S0, hS0L, ?_, ?_⟩
    · by_cases hm_eq : m = 1
      · subst hm_eq
        have hshift := hC.hshift
        by_cases ht0 : t = 0
        · subst ht0; simp only [Nat.add_zero, ↓reduceIte] at hstep hS0card ⊢; omega
        · simp only [show 1 + t ≠ 1 by omega, ↓reduceIte] at hstep
          simp only [↓reduceIte] at hS0card ⊢; omega
      · simp only [show m + t ≠ 1 by omega, hm_eq, ↓reduceIte] at hstep hS0card ⊢; omega
    · intro u hu
      obtain ⟨w, hwS1, wk0⟩ := hS0wk u hu
      obtain ⟨x, hx⟩ := (mem_filter.mp hwS1).2
      obtain ⟨hxout, hxA⟩ := mem_inter.mp hx
      exact ⟨x, hxA, wk0.snoc (mem_outN.mp hxout).1 (mem_outN.mp hxout).2⟩

open Classical in
/-- **Shortest-Distance Ball Counting Lemma:**
If every `u ∈ T` (`y ∉ T`) reaches `y` inside `insert y T`, then for every `K ≤ T.card`,
at least `K` vertices of `T` reach `y` in `≤ K` steps inside `insert y T`. -/
private theorem reach_target_ball_card_ge {D : CH.Digraph} {T : Finset ℕ} {y K : ℕ}
    (hyT : y ∉ T) (hK : K ≤ T.card)
    (hreach : ∀ u ∈ T, ∃ m, Walk D (insert y T) u y m) :
    K ≤ (T.filter (fun u => ∃ m ≤ K, Walk D (insert y T) u y m)).card := by
  classical
  set A := T.filter (fun u => ∃ m ≤ K, Walk D (insert y T) u y m)
  by_contra hlt
  have hpos : ∀ (u : ℕ) (hu : u ∈ T), 1 ≤ Nat.find (hreach u hu) := by
    intro u hu
    by_contra h0
    have hzero : Nat.find (hreach u hu) = 0 := by omega
    have wk := Nat.find_spec (hreach u hu)
    rw [hzero] at wk
    cases wk
    exact hyT hu
  let distY : ℕ → ℕ := fun u => if hu : u ∈ T then Nat.find (hreach u hu) else 0
  have hA_im : A.image distY ⊆ Icc 1 K := by
    intro d hd
    obtain ⟨u, huA, rfl⟩ := mem_image.mp hd
    obtain ⟨huT, m, hmK, wk⟩ := mem_filter.mp huA
    have hd_le : distY u ≤ m := by dsimp only [distY]; rw [dite_eq_left huT]; exact Nat.find_min' (hreach u huT) wk
    have hd_ge : 1 ≤ distY u := by dsimp only [distY]; rw [dite_eq_left huT]; exact hpos u huT
    exact mem_Icc.mpr ⟨hd_ge, hd_le.trans hmK⟩
  have hmiss : (Icc 1 K \ A.image distY).Nonempty := by
    apply card_pos.mp
    have h1 := card_sdiff_add_card_eq_card hA_im
    have h2 : (A.image distY).card ≤ A.card := card_image_le
    rw [Nat.card_Icc] at h1; omega
  obtain ⟨d0, hd0⟩ := hmiss
  obtain ⟨hd0I, hd0Not⟩ := mem_sdiff.mp hd0
  obtain ⟨hd0_1, hd0_K⟩ := mem_Icc.mp hd0I
  have hex_out : (T \ A).Nonempty := by
    apply card_pos.mp
    have : (T \ A).card + A.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ T)
    omega
  obtain ⟨u0, hu0⟩ := hex_out
  obtain ⟨hu0T, hu0NotA⟩ := mem_sdiff.mp hu0
  have hd0_lt : d0 < distY u0 := by
    by_contra hle
    have hleK : Nat.find (hreach u0 hu0T) ≤ K := by
      dsimp only [distY] at hle; rw [dite_eq_left hu0T] at hle; omega
    exact hu0NotA (mem_filter.mpr ⟨hu0T, Nat.find (hreach u0 hu0T), hleK, Nat.find_spec (hreach u0 hu0T)⟩)
  obtain ⟨L, p, hp0, hpL, hpMem, hparc, hmin⟩ :=
    exists_shortest_path_fun (mem_insert_of_mem hu0T) (hreach u0 hu0T)
  have hL_eq : L = distY u0 := by
    dsimp only [distY]; rw [dite_eq_left hu0T]
    have hle1 : Nat.find (hreach u0 hu0T) ≤ L := by
      have hwk := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc 0 L (Nat.zero_le L) le_rfl
      rw [hp0, hpL, Nat.sub_zero] at hwk
      exact Nat.find_min' (hreach u0 hu0T) hwk
    have hle2 : L ≤ Nat.find (hreach u0 hu0T) := by
      by_contra hgt; exact hmin _ (by omega) (Nat.find_spec (hreach u0 hu0T))
    omega
  set w := p (L - d0)
  have hwMem : w ∈ insert y T := hpMem (L - d0) (by omega)
  have hw_walk : Walk D (insert y T) w y d0 := by
    have h1 := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc (L - d0) L (by omega) le_rfl
    rw [hpL, show L - (L - d0) = d0 by omega] at h1; exact h1
  have hw_ne_y : w ≠ y := by
    intro hwy
    dsimp only [w] at hwy
    have wpref := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc 0 (L - d0) (Nat.zero_le _) (by omega)
    rw [hp0, show L - d0 - 0 = L - d0 by omega, hwy] at wpref
    exact hmin (L - d0) (by omega) wpref
  have hwT : w ∈ T := (mem_insert.mp hwMem).resolve_left hw_ne_y
  have hw_dist : distY w = d0 := by
    dsimp only [distY]; rw [dite_eq_left hwT]
    have hle1 : Nat.find (hreach w hwT) ≤ d0 := Nat.find_min' (hreach w hwT) hw_walk
    have hle2 : d0 ≤ Nat.find (hreach w hwT) := by
      by_contra hlt2
      have wpref := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc 0 (L - d0) (Nat.zero_le _) (by omega)
      rw [hp0, show L - d0 - 0 = L - d0 by omega] at wpref
      exact hmin ((L - d0) + Nat.find (hreach w hwT)) (by omega) (wpref.append (Nat.find_spec (hreach w hwT)))
    omega
  have hwA : w ∈ A := mem_filter.mpr ⟨hwT, d0, hd0_K, hw_walk⟩
  exact hd0Not (mem_image.mpr ⟨w, hwA, hw_dist⟩)

set_option maxHeartbeats 1000000 in
/-- **Theorem 3.1' (Strong At-Most-One Back-Arc Theorem on Clean Layer Systems):**
For EVERY clean layer system `IsCleanLayerSystem D V q Δ b₁ shift L` (`2 * b₁ ≤ q`, `5 * Δ + 6 ≤ q`,
`1 ≤ Δ`), EVERY layer `i` with `1 ≤ i ≤ b₁ - (Δ + 1) / 2` satisfies `LayerBackInv D V q Δ L i`:
- Every drop layer `(L i).card = q + Δ - 1` has **ZERO** back-arcs into `U_i`.
- Every non-drop layer `(L i).card = q + Δ` has **AT MOST ONE** back-arc vertex `y_i*`, while
  `T₀(i) = L i \ {y_i*}` sends **0** arcs to `U_i ∪ {y_i*}`, `y_i*` sends `0` arcs to `Icc 1 (i - 2)`,
  `y_i*` sends `≥ 1` arc into `L (i + 1)`, and `y_i*` sits on a shortest path in `L (i - 1) ∪ {y_i*}`
  with `≤ 2 * Δ` dirty vertices whose clean vertices are complete to `T₀(i)`. -/
theorem strong_at_most_one_back_arc {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ}
    (hΔ1 : 1 ≤ Δ) (h5Δ : 5 * Δ + 6 ≤ q) (hb1q : 2 * b₁ ≤ q)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L) :
    ∀ i, 1 ≤ i → i ≤ b₁ - (Δ + 1) / 2 → LayerBackInv D V q Δ L i := by
  classical
  set r := q + Δ
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi1 hib'
    by_cases hi_eq1 : i = 1
    · subst hi_eq1
      refine ⟨none, (fun _ h => nomatch h), (fun x _ _ => ⟨?_, (fun _ h => nomatch h)⟩),
        (fun _ h => nomatch h)⟩
      simp
    · have hi2 : 2 ≤ i := by omega
      have hPrev : ∀ s, 1 ≤ s → s < i → LayerBackInv D V q Δ L s :=
        fun s hs1 hsi => ih s hsi hs1 (by omega)
      have hPrev_i1 := hPrev (i - 1) (by omega) (by omega)
      obtain ⟨yOptP, hyPSpec, hT0P_clean, hT0P_ystar⟩ := hPrev_i1
      set T₀P := (L (i - 1)).filter (fun u => ∀ y, yOptP = some y → u ≠ y)
      have hT0P_sub : T₀P ⊆ L (i - 1) := filter_subset _ _
      have hT0P_V : T₀P ⊆ V := hT0P_sub.trans (hC.sub (i - 1) (by omega) (by omega))
      have hT0P_card_ge : (if i = 2 then r - shift else r - 1) ≤ T₀P.card := by
        cases hy : yOptP with
        | none =>
          have hTeq : T₀P = L (i - 1) := by
            ext u; simp only [T₀P, hy, mem_filter, and_iff_left_iff_imp]; intro _ y h; cases h
          rw [hTeq]
          by_cases hi_2 : i = 2
          · subst hi_2; simpa using hC.hL1.ge
          · simp only [hi_2, ↓reduceIte]; exact (clean_card_bounds hC (by omega) (by omega)).2 (by omega)
        | some yp =>
          have hLp_eq : (L (i - 1)).card = r := (hyPSpec yp hy).2
          have hsub : (L (i - 1)).erase yp ⊆ T₀P := fun u hu =>
            mem_filter.mpr ⟨mem_of_mem_erase hu, fun y' hy' => by rw [hy] at hy'; cases hy'; exact (mem_erase.mp hu).1⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem (hyPSpec yp hy).1, hLp_eq] at hc
          by_cases hi_2 : i = 2
          · subst hi_2; have := (hT0P_ystar yp hy).1; omega
          · simp only [hi_2, ↓reduceIte]; omega
      have hT0P_card_le : T₀P.card ≤ r :=
        (card_le_card hT0P_sub).trans (clean_card_bounds hC (by omega) (by omega)).1
      -- Step A (Micro-Gap 2): For ANY `y ∈ L i`, `∃ u ∈ T₀P, D u y = true`, and every `u ∈ T₀P` reaches `y`
      -- inside `insert y T₀P`, AND if `yOptP = some yp`, then `D y yp ≠ true` and `yp` reaches `y` in `U_i ∪ {y}`!
      have hT0P_reach : ∀ y ∈ L i,
          (∀ u ∈ T₀P, ∃ m, Walk D (insert y T₀P) u y m) ∧
          (∀ yp, yOptP = some yp → D y yp ≠ true ∧ ∃ m, Walk D (insert y ((Icc 1 (i - 1)).biUnion L)) yp y m) := by
        intro y hyL
        have hy_not_T0P : y ∉ T₀P := fun hm =>
          disjoint_left.mp (hC.disj i (i - 1) hi1 (by omega) (by omega) (by omega) (by omega))
            hyL (hT0P_sub hm)
        set B := T₀P.filter (fun u => ¬ ∃ m, Walk D (insert y T₀P) u y m)
        have hB_emp : B = ∅ := by
          by_contra hne
          have hBne : B.Nonempty := nonempty_iff_ne_empty.mpr hne
          have hBsubL : B ⊆ L (i - 1) := (filter_subset _ _).trans hT0P_sub
          have hBV : B ⊆ V := hBsubL.trans (hC.sub (i - 1) (by omega) (by omega))
          set T_e := (L i).erase y
          have hTeV : T_e ⊆ V := (erase_subset _ _).trans (hC.sub i hi1 (by omega))
          have hBdisjTe : Disjoint B T_e :=
            (hC.disj (i - 1) i (by omega) (by omega) hi1 (by omega) (by omega)).mono hBsubL (erase_subset _ _)
          have hB_cl : ∀ u ∈ B, outN D V u ⊆ B ∪ T_e := by
            intro u hu x hx
            obtain ⟨huT, huNo⟩ := mem_filter.mp hu
            obtain ⟨huL, huNotY⟩ := mem_filter.mp huT
            obtain ⟨hnoBack, hnoY⟩ := hT0P_clean u huL huNotY
            have hst := hC.stepL (i - 1) (by omega) (by omega) u huL hx
            obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hst
            obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
            by_cases hjb : j ≤ i - 2
            · exfalso; exact disjoint_left.mp hnoBack hx
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, by omega⟩, hxj⟩)
            · by_cases hjeq : j = i - 1
              · have hxL : x ∈ L (i - 1) := hjeq ▸ hxj
                have hxT : x ∈ T₀P := mem_filter.mpr ⟨hxL, fun yp hyp => by
                  intro hxy; rw [hxy] at hx; exact hnoY yp hyp (mem_outN.mp hx).2⟩
                have hxNo : ¬ ∃ m, Walk D (insert y T₀P) x y m := by
                  rintro ⟨m, wk⟩
                  exact huNo ⟨m + 1, .step (mem_insert_of_mem hxT) (mem_outN.mp hx).2 wk⟩
                exact mem_union_left _ (mem_filter.mpr ⟨hxT, hxNo⟩)
              · have hji_eq : j = i := by omega
                have hxLi : x ∈ L i := hji_eq ▸ hxj
                have hxne : x ≠ y := by
                  intro hxy; rw [hxy] at hx
                  exact huNo ⟨1, .step (mem_insert_self y T₀P) (mem_outN.mp hx).2 (.refl y)⟩
                exact mem_union_right _ (mem_erase.mpr ⟨hxne, hxLi⟩)
          have hTe_card : T_e.card = (L i).card - 1 := card_erase_of_mem hyL
          have hLi_le : (L i).card ≤ r := (clean_card_bounds hC hi1 (by omega)).1
          have hB_deg : ∀ u ∈ B, r - T_e.card ≤ (outN D B u).card := by
            intro u hu
            have hsplit : outN D V u ⊆ outN D B u ∪ T_e := fun x hx => by
              rcases mem_union.mp (hB_cl u hu hx) with hxB | hxT
              · exact mem_union_left _ (mem_outN.mpr ⟨hxB, (mem_outN.mp hx).2⟩)
              · exact mem_union_right _ hxT
            have hc := (reg u (hBV hu)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
            omega
          have hBle : B.card ≤ r := (card_le_card hBsubL).trans (clean_card_bounds hC (by omega) (by omega)).1
          by_cases hLi_drop : (L i).card < r
          · have hbig := above_diagonal_all (q := q) (r := 2) (by omega) D B hBne
              (fun u hu => by have := hB_deg u hu; omega) (free.mono_set hBV)
            omega
          · have hLi_eq : (L i).card = r := by omega
            have hnoMF : ¬ HasMinFanDelta D V q Δ (L (i - 1)) (L (i - 1 + 1)) := by
              intro hmf
              have hdrop := (hC.hDrop (i - 1) (by omega) (by omega)).1 hmf
              rw [show i - 1 + 1 = i by omega] at hdrop; omega
            obtain ⟨N', hN'B, hN'fan⟩ := exists_minFanDelta_of_closed_sinkFree (by omega) (by omega)
              free hBV hTeV hBdisjTe hBne hBle (by omega)
              (fun u hu => by have := hB_deg u hu; omega) hB_cl (fun u hu => (reg u (hBV hu)).ge)
            have hN'inter : N' ⊆ L (i - 1) ∩ parabolicFanN D V q Δ := fun w hw =>
              mem_inter.mpr ⟨hBsubL (hN'B hw), mem_parabolicFanN hN'fan hw⟩
            have hc1 := hN'fan.2.2.2.1.trans (card_le_card hN'inter)
            have hc2 := hC.hnoNdf (i - 1) (by omega) (by omega) hnoMF
            omega
        have hall_reach : ∀ u ∈ T₀P, ∃ m, Walk D (insert y T₀P) u y m := by
          intro u hu
          by_contra hno
          have : u ∈ B := mem_filter.mpr ⟨hu, hno⟩
          rw [hB_emp] at this; exact notMem_empty u this
        refine ⟨hall_reach, ?_⟩
        intro yp hyp
        have hT0P_ne : T₀P.Nonempty := card_pos.mp (by
          have := hC.hshift; by_cases hi_2 : i = 2 <;> simp [hi_2] at hT0P_card_ge <;> omega)
        obtain ⟨u0, hu0⟩ := hT0P_ne
        obtain ⟨m, wk0⟩ := hall_reach u0 hu0
        have hm1 : 1 ≤ m := by
          cases wk0 with
          | refl => exact (hy_not_T0P hu0).elim
          | step _ _ _ => omega
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨u, wku, _, huy⟩ := wk0.unsnoc
        have huT0P : u ∈ T₀P := by
          rcases wku.end_mem_or with rfl | huM
          · exact hu0
          · rcases mem_insert.mp huM with huy_eq | huT
            · rw [huy_eq] at huy
              exact absurd (.step (hC.sub i hi1 (by omega) hyL) huy (.refl y))
                (free y 1 le_rfl (by omega))
            · exact huT
        obtain ⟨hi3, _, _, hbi⟩ := hT0P_ystar yp hyp
        obtain ⟨m1, hm1_le, wk1⟩ := layerBackInv_ystar_reaches_T0 (by omega) hbi
          (mem_filter.mp huT0P).1 ((mem_filter.mp huT0P).2 yp hyp)
        have hsubU : L (i - 1 - 1) ∪ L (i - 1) ⊆ insert y ((Icc 1 (i - 1)).biUnion L) :=
          union_subset
            (fun z hz => mem_insert_of_mem (mem_biUnion.mpr ⟨i - 1 - 1, mem_Icc.mpr ⟨by omega, by omega⟩, hz⟩))
            (fun z hz => mem_insert_of_mem (mem_biUnion.mpr ⟨i - 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, hz⟩))
        have wk_ypy : Walk D (insert y ((Icc 1 (i - 1)).biUnion L)) yp y (m1 + 1) :=
          (wk1.mono hsubU).snoc (mem_insert_self y _) huy
        refine ⟨?_, m1 + 1, wk_ypy⟩
        intro hyyp
        have hUsubV : insert y ((Icc 1 (i - 1)).biUnion L) ⊆ V :=
          insert_subset (hC.sub i hi1 (by omega) hyL)
            (biUnion_subset.mpr fun j hj => hC.sub j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
        exact free y (m1 + 2) (by omega) (by omega)
          (.step (hC.sub (i - 1) (by omega) (by omega) (hyPSpec yp hyp).1) hyyp (wk_ypy.mono hUsubV))
      -- Step B (Case B1): NO `y ∈ L i` can send a back-arc to `Icc 1 (i - 2)`!
      have hno_long_back : ∀ y ∈ L i, Disjoint (outN D V y) ((Icc 1 (i - 2)).biUnion L) := by
        intro y hyL
        refine disjoint_left.mpr fun w hwy hwU => ?_
        obtain ⟨m, hmI, hwm⟩ := mem_biUnion.mp hwU
        obtain ⟨hm1, hmi2⟩ := mem_Icc.mp hmI
        have hwy_arc : D y w = true := (mem_outN.mp hwy).2
        set d₁ := i - 1 - m
        have hd₁_pos : 1 ≤ d₁ := by dsimp only [d₁]; omega
        have hd₁_le : d₁ ≤ b₁ - (Δ + 1) / 2 - 2 := by dsimp only [d₁]; omega
        have hreach_y := (hT0P_reach y hyL).1
        have hy_not_T0P : y ∉ T₀P := fun hm =>
          disjoint_left.mp (hC.disj i (i - 1) hi1 (by omega) (by omega) (by omega) (by omega))
            hyL (hT0P_sub hm)
        have hT0P_ge_r1 : r - 1 ≤ T₀P.card := by
          have hi_ne2 : i ≠ 2 := by omega
          simpa [hi_ne2] using hT0P_card_ge
        -- Helper: for any `K ≤ r - 1`, `A(K) ⊆ L (i - 1)` has `K ≤ (A K).card` and every `u ∈ A K` reaches `y` in `≤ K` steps in `V`:
        have hA_reach : ∀ K, K ≤ r - 1 →
            let AK := T₀P.filter (fun u => ∃ l ≤ K, Walk D (insert y T₀P) u y l)
            K ≤ AK.card ∧ AK ⊆ L (i - 1) ∧ ∀ u ∈ AK, ∃ l ≤ K, Walk D V u y l := by
          intro K hK AK
          have hc := reach_target_ball_card_ge hy_not_T0P (hK.trans hT0P_ge_r1) hreach_y
          have hsubV : insert y T₀P ⊆ V := insert_subset (hC.sub i hi1 (by omega) hyL) hT0P_V
          exact ⟨hc, (filter_subset _ _).trans hT0P_sub, fun u hu => by
            obtain ⟨l, hlK, wk⟩ := (mem_filter.mp hu).2
            exact ⟨l, hlK, wk.mono hsubV⟩⟩
        -- Micro-Gap 1: `w` is NOT `y_m*`, so `w` sends `0` back-arcs to `U_m ∪ {y_m*}`!
        obtain ⟨yOptM, hyMSpec, hT0M_clean, hT0M_ystar⟩ := hPrev m hm1 (by omega)
        have hw_not_ym : ∀ ym, yOptM = some ym → w ≠ ym := by
          intro ym hym hwym
          rw [hwym] at hwm hwy_arc
          obtain ⟨hm2, _, _, hbiM⟩ := hT0M_ystar ym hym
          set Kfast := q - d₁ - 2 * Δ - 5
          obtain ⟨hAK_card, hAK_sub, hAK_wk⟩ := hA_reach Kfast (by omega)
          obtain ⟨Sfast, hSfL, hSf_card, hSf_wk⟩ := clean_layer_pullback_iter (by omega) hΔ1 (by omega)
            free reg hC d₁ m _ hm1 (by omega) (fun s hms hsm => hPrev s (by omega) (by omega))
            (by simpa [show m + d₁ = i - 1 by omega] using hAK_sub)
          have hSf_ge2 : 2 ≤ Sfast.card := by
            have hm_ne1 : m ≠ 1 := by omega
            simp only [hm_ne1, ↓reduceIte] at hSf_card; omega
          have hex_u : (Sfast.erase ym).Nonempty := by
            apply card_pos.mp
            have : Sfast.card - 1 ≤ (Sfast.erase ym).card := pred_card_le_card_erase
            omega
          obtain ⟨u, hu⟩ := hex_u
          have hune : u ≠ ym := (mem_erase.mp hu).1
          have huS : u ∈ Sfast := mem_of_mem_erase hu
          obtain ⟨v1, hv1AK, wk_uv1⟩ := hSf_wk u huS
          obtain ⟨l1, hl1, wk_v1y⟩ := hAK_wk v1 hv1AK
          obtain ⟨m2, hm2_le, wk_ymu⟩ := layerBackInv_ystar_reaches_T0 (by omega) hbiM (hSfL huS) hune
          have hsubV2 : L (m - 1) ∪ L m ⊆ V :=
            union_subset (hC.sub (m - 1) (by omega) (by omega)) (hC.sub m hm1 (by omega))
          have wtot : Walk D V y y (1 + m2 + d₁ + l1) := by
            have w1 := Walk.step (hC.sub m hm1 (by omega) hwm) hwy_arc
              (((wk_ymu.mono hsubV2).append wk_uv1).append wk_v1y)
            rwa [show m2 + d₁ + l1 + 1 = 1 + m2 + d₁ + l1 by omega] at w1
          exact free y (1 + m2 + d₁ + l1) (by omega) (by omega) wtot
        -- Pull back `A(q - d₁ - 2)` to `S₂ ⊆ L m` and `A(q - d₁ - 1)` to `A₁ ⊆ L (m + 1)`!
        obtain ⟨hA2_card, hA2_sub, hA2_wk⟩ := hA_reach (q - d₁ - 2) (by omega)
        obtain ⟨S₂, hS2L, hS2_card, hS2_wk⟩ := clean_layer_pullback_iter (by omega) hΔ1 (by omega)
          free reg hC d₁ m _ hm1 (by omega) (fun s hms hsm => hPrev s (by omega) (by omega))
          (by simpa [show m + d₁ = i - 1 by omega] using hA2_sub)
        obtain ⟨hA1_card, hA1_sub, hA1_wk⟩ := hA_reach (q - d₁ - 1) (by omega)
        obtain ⟨A₁, hA1L, hA1_card', hA1_wk'⟩ := clean_layer_pullback_iter (by omega) hΔ1 (by omega)
          free reg hC (d₁ - 1) (m + 1) _ (by omega) (by omega)
          (fun s hms hsm => hPrev s (by omega) (by omega))
          (by simpa [show m + 1 + (d₁ - 1) = i - 1 by omega] using hA1_sub)
        have hA1_ge : q - d₁ - 1 ≤ A₁.card := by
          simp only [show m + 1 ≠ 1 by omega, ↓reduceIte] at hA1_card'; omega
        have hw_no_A1 : Disjoint (outN D V w) A₁ := disjoint_left.mpr fun x hxw hxA1 => by
          obtain ⟨v1, hv1, wk_xv1⟩ := hA1_wk' x hxA1
          obtain ⟨l1, hl1, wk_v1y⟩ := hA1_wk v1 hv1
          have wcyc : Walk D V y y (1 + 1 + (d₁ - 1) + l1) := by
            have w1 := Walk.step (hC.sub m hm1 (by omega) hwm) hwy_arc
              (.step (mem_outN.mp hxw).1 (mem_outN.mp hxw).2 (wk_xv1.append wk_v1y))
            rwa [show d₁ - 1 + l1 + 1 + 1 = 1 + 1 + (d₁ - 1) + l1 by omega] at w1
          exact free y (1 + 1 + (d₁ - 1) + l1) (by omega) (by omega) wcyc
        have hw_not_S2 : w ∉ S₂ := fun hwS2 => by
          obtain ⟨v1, hv1, wk_wv1⟩ := hS2_wk w hwS2
          obtain ⟨l1, hl1, wk_v1y⟩ := hA2_wk v1 hv1
          have wcyc : Walk D V y y (1 + d₁ + l1) := by
            have w1 := Walk.step (hC.sub m hm1 (by omega) hwm) hwy_arc (wk_wv1.append wk_v1y)
            rwa [show d₁ + l1 + 1 = 1 + d₁ + l1 by omega] at w1
          exact free y (1 + d₁ + l1) (by omega) (by omega) wcyc
        have hw_out_disj_S2 : Disjoint (outN D (L m) w) S₂ := disjoint_left.mpr fun x hxw hxS2 => by
          obtain ⟨v1, hv1, wk_xv1⟩ := hS2_wk x hxS2
          obtain ⟨l1, hl1, wk_v1y⟩ := hA2_wk v1 hv1
          have wcyc : Walk D V y y (1 + 1 + d₁ + l1) := by
            have w1 := Walk.step (hC.sub m hm1 (by omega) hwm) hwy_arc
              (.step (hC.sub m hm1 (by omega) (mem_outN.mp hxw).1) (mem_outN.mp hxw).2
                (wk_xv1.append wk_v1y))
            rwa [show d₁ + l1 + 1 + 1 = 1 + 1 + d₁ + l1 by omega] at w1
          exact free y (1 + 1 + d₁ + l1) (by omega) (by omega) wcyc
        have hw_not_out : w ∉ outN D (L m) w := fun h =>
          free w 1 le_rfl (by omega) (.step (hC.sub m hm1 (by omega) hwm) (mem_outN.mp h).2 (.refl w))
        have hw_out_ge : q - d₁ - 1 ≤ (outN D (L m) w).card := by
          obtain ⟨hnoBack, _⟩ := hT0M_clean w hwm hw_not_ym
          have hsplit : outN D V w ⊆ outN D (L m) w ∪ (L (m + 1) \ A₁) := by
            intro x hx
            have hst := hC.stepL m hm1 (by omega) w hwm hx
            obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hst
            obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
            by_cases hjb : j ≤ m - 1
            · exact (disjoint_left.mp hnoBack hx
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, hxj⟩)).elim
            · by_cases hjeq : j = m
              · exact mem_union_left _ (mem_outN.mpr ⟨hjeq ▸ hxj, (mem_outN.mp hx).2⟩)
              · have hj1eq : j = m + 1 := by omega
                have hxNotA1 : x ∉ A₁ := fun hxA => disjoint_left.mp hw_no_A1 hx hxA
                exact mem_union_right _ (mem_sdiff.mpr ⟨hj1eq ▸ hxj, hxNotA1⟩)
          have hc1 := (reg w (hC.sub m hm1 (by omega) hwm)).ge.trans
            ((card_le_card hsplit).trans (card_union_le _ _))
          have hL1_le := (clean_card_bounds hC (i := m + 1) (by omega) (by omega)).1
          have hsdiff := card_sdiff_add_card_eq_card hA1L
          omega
        have hsubLm : insert w (outN D (L m) w) ∪ S₂ ⊆ L m :=
          union_subset (insert_subset hwm outN_subset) hS2L
        have hdjLm : Disjoint (insert w (outN D (L m) w)) S₂ :=
          disjoint_insert_left.mpr ⟨hw_not_S2, hw_out_disj_S2⟩
        have hcLm := card_le_card hsubLm
        rw [card_union_of_disjoint hdjLm, card_insert_of_notMem hw_not_out] at hcLm
        by_cases hm_eq1 : m = 1
        · subst hm_eq1
          have hL1eq := hC.hL1
          simp only [↓reduceIte] at hS2_card
          omega
        · have hLm_le := (clean_card_bounds hC hm1 (by omega)).1
          simp only [hm_eq1, ↓reduceIte] at hS2_card
          omega
      -- Step C (Case B2): Either 0 vertices of `L i` send back-arcs, OR unique `y*` via Lemma A.1!
      by_cases hnone : ∀ y ∈ L i, Disjoint (outN D V y) ((Icc 1 (i - 1)).biUnion L)
      · exact ⟨none, (fun _ h => nomatch h),
          (fun x hx _ => ⟨hnone x hx, (fun _ h => nomatch h)⟩),
          (fun _ h => nomatch h)⟩
      · push Not at hnone
        obtain ⟨y, hyL, hnotDisj⟩ := hnone
        obtain ⟨p0, hp0out, hp0U⟩ := Finset.not_disjoint_iff.mp hnotDisj
        have hp0_in_prev : p0 ∈ L (i - 1) := by
          obtain ⟨m, hmI, hpm⟩ := mem_biUnion.mp hp0U
          obtain ⟨hm1, hmi1⟩ := mem_Icc.mp hmI
          by_cases hmi2 : m ≤ i - 2
          · exact (disjoint_left.mp (hno_long_back y hyL) hp0out
              (mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmi2⟩, hpm⟩)).elim
          · have hmeq : m = i - 1 := by omega
            exact hmeq ▸ hpm
        have hp0_T0P : p0 ∈ T₀P := mem_filter.mpr ⟨hp0_in_prev, fun yp hyp => by
          intro hp0yp; rw [hp0yp] at hp0out; exact (hT0P_reach y hyL).2 yp hyp |>.1 (mem_outN.mp hp0out).2⟩
        have hy_not_T0P : y ∉ T₀P := fun hm =>
          disjoint_left.mp (hC.disj i (i - 1) hi1 (by omega) (by omega) (by omega) (by omega))
            hyL (hT0P_sub hm)
        have hsubV_yT : insert y T₀P ⊆ V := insert_subset (hC.sub i hi1 (by omega) hyL) hT0P_V
        obtain ⟨len, p, hp0_eq, hplen_eq, hpMem, hparc, hmin⟩ :=
          exists_shortest_path_fun (mem_insert_of_mem hp0_T0P) ((hT0P_reach y hyL).1 p0 hp0_T0P)
        have hyp0 : D y (p 0) = true := by rw [hp0_eq]; exact (mem_outN.mp hp0out).2
        have hqlen : q ≤ len := by
          by_contra hlt
          have w0L := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc 0 len (Nat.zero_le len) le_rfl
          rw [hplen_eq] at w0L
          have wcyc : Walk D (insert y T₀P) y y (len + 1) :=
            .step (hpMem 0 (Nat.zero_le len)) hyp0 w0L
          exact free y (len + 1) (by omega) (by omega) (wcyc.mono hsubV_yT)
        obtain ⟨hshort_p, hinj_p⟩ := shortest_walk_subpath (fun j _ hj => hpMem j hj) hparc
          (by rw [hp0_eq, hplen_eq]; exact hmin)
        have hp_in_T0P : ∀ a < len, p a ∈ T₀P := by
          intro a ha
          rcases mem_insert.mp (hpMem a ha.le) with hpy | hpt
          · have : a = len := hinj_p a len ha.le le_rfl (hpy.trans hplen_eq.symm)
            omega
          · exact hpt
        have hlen_le : len ≤ r := by
          have hsub : (range len).image p ⊆ T₀P := fun z hz => by
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hz; exact hp_in_T0P a (mem_range.mp ha)
          have hc := card_le_card hsub
          rw [card_image_of_injOn (fun a ha b hb h => hinj_p a b (by have := mem_range.mp ha; omega)
            (by have := mem_range.mp hb; omega) h), card_range] at hc
          exact hc.trans hT0P_card_le
        -- Apply Lemma A.1 (`linear_dirty_vertex_bound`) on `W = T₀P`!
        obtain ⟨_, hdirty_le⟩ := linear_dirty_vertex_bound (q := q) (Δ := Δ) (L := len) (y := y)
          (by omega) hΔ1 (by omega) hy_not_T0P hT0P_card_le hqlen hlen_le
          (free.mono_set hsubV_yT) hp_in_T0P hplen_eq hparc hyp0
          (by rw [hp0_eq]; exact hmin) ((hT0P_reach y hyL).1)
        set dirty := (range (len - 1)).filter (fun a => 2 ≤ (outN D (insert y T₀P) (p a)).card)
        -- Every clean `p a` (`a < len - 1`, `a ∉ dirty`) sends `r - 1` arcs into `(L i).erase y`!
        have hclean_deg : ∀ a < len - 1, a ∉ dirty → r - 1 ≤ (outN D ((L i).erase y) (p a)).card := by
          intro a ha hnotD
          have haT : p a ∈ T₀P := hp_in_T0P a (by omega)
          have haL : p a ∈ L (i - 1) := hT0P_sub haT
          have hd_le1 : (outN D (insert y T₀P) (p a)).card ≤ 1 := by
            by_contra h2; exact hnotD (mem_filter.mpr ⟨mem_range.mpr ha, by omega⟩)
          obtain ⟨hnoBack, hnoY⟩ := hT0P_clean (p a) haL (mem_filter.mp haT).2
          have hsplit : outN D V (p a) ⊆ outN D (insert y T₀P) (p a) ∪ outN D ((L i).erase y) (p a) := by
            intro x hx
            have hst := hC.stepL (i - 1) (by omega) (by omega) (p a) haL hx
            obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hst
            obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
            by_cases hjb : j ≤ i - 2
            · exact (disjoint_left.mp hnoBack hx
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, by omega⟩, hxj⟩)).elim
            · by_cases hjeq : j = i - 1
              · have hxT : x ∈ T₀P := mem_filter.mpr ⟨hjeq ▸ hxj, fun yp hyp => by
                  intro hxyp; rw [hxyp] at hx; exact hnoY yp hyp (mem_outN.mp hx).2⟩
                exact mem_union_left _ (mem_outN.mpr ⟨mem_insert_of_mem hxT, (mem_outN.mp hx).2⟩)
              · have hji_eq : j = i := by omega
                have hxLi : x ∈ L i := hji_eq ▸ hxj
                by_cases hxy : x = y
                · exact mem_union_left _ (mem_outN.mpr ⟨hxy ▸ mem_insert_self y T₀P, (mem_outN.mp hx).2⟩)
                · exact mem_union_right _ (mem_outN.mpr ⟨mem_erase.mpr ⟨hxy, hxLi⟩, (mem_outN.mp hx).2⟩)
          have hc := (reg (p a) (hT0P_V haT)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
          omega
        -- Existence of a clean vertex forces `(L i).card = r` (killing drop layers!) and completeness to `(L i).erase y`!
        obtain ⟨d0, _, hd0_le, hd0_not⟩ := exists_clean_within (L := len) (a := 0) (K := 2 * Δ)
          hdirty_le (by omega)
        have hLi_eq : (L i).card = r := by
          have h1 := hclean_deg d0 (by omega) hd0_not
          have h2 : (outN D ((L i).erase y) (p d0)).card ≤ ((L i).erase y).card := card_le_card outN_subset
          rw [card_erase_of_mem hyL] at h2
          have h3 := (clean_card_bounds hC hi1 (by omega)).1
          omega
        have hclean_comp : ∀ a < len - 1, a ∉ dirty → ∀ x ∈ L i, x ≠ y → D (p a) x = true := by
          intro a ha hnotD x hxL hxne
          have h1 := hclean_deg a ha hnotD
          have hcardE : ((L i).erase y).card = r - 1 := by rw [card_erase_of_mem hyL, hLi_eq]
          have heq : outN D ((L i).erase y) (p a) = (L i).erase y :=
            eq_of_subset_of_card_le outN_subset (by omega)
          have hxE : x ∈ outN D ((L i).erase y) (p a) := by rw [heq]; exact mem_erase.mpr ⟨hxne, hxL⟩
          exact (mem_outN.mp hxE).2
        -- Proof of (c): every `x ∈ L i \ {y}` sends `0` arcs to `U_i ∪ {y}`!
        have hT0_zero : ∀ x ∈ L i, x ≠ y →
            Disjoint (outN D V x) ((Icc 1 (i - 1)).biUnion L) ∧ D x y ≠ true := by
          intro x hxL hxne
          -- First: any `u ∈ insert y T₀P` reaches some clean `p d` in `≤ 5 * Δ + 3` steps inside `insert y T₀P`!
          have hreach_clean : ∀ u ∈ insert y T₀P, ∃ d < len - 1, d ∉ dirty ∧
              ∃ l ≤ 5 * Δ + 3, Walk D (insert y T₀P) u (p d) l := by
            intro u hu
            -- First walk `u` to some `p k` (`k ≤ len`) in `≤ Δ` steps (0 if `u ∈ insert y P`, else via `S = T₀P \ P` of size `≤ Δ`!):
            have htoP : ∃ k ≤ len, ∃ l0 ≤ Δ, Walk D (insert y T₀P) u (p k) l0 := by
              by_cases huP : ∃ k ≤ len, u = p k
              · obtain ⟨k, hkL, rfl⟩ := huP; exact ⟨k, hkL, 0, Nat.zero_le Δ, .refl _⟩
              · have huT : u ∈ T₀P := by
                  rcases mem_insert.mp hu with rfl | ht
                  · exact (huP ⟨len, le_rfl, hplen_eq.symm⟩).elim
                  · exact ht
                have hex_p : ∃ m, ∃ k ≤ len, Walk D (insert y T₀P) u (p k) m := by
                  obtain ⟨m, wk⟩ := (hT0P_reach y hyL).1 u huT
                  exact ⟨m, len, le_rfl, by rwa [hplen_eq]⟩
                let m0 := Nat.find hex_p
                obtain ⟨k0, hk0L, wk0⟩ := Nat.find_spec hex_p
                have hm0_le : m0 ≤ Δ := by
                  obtain ⟨f, hf0, hfm, hfstep⟩ := wk0.toFun
                  -- `f 0, ..., f (m0 - 1)` are pairwise distinct vertices of `T₀P \ P` (`|T₀P \ P| ≤ Δ`)!
                  have hf_in_S : ∀ t < m0, f t ∈ T₀P \ (range len).image p := by
                    intro t ht
                    have hfmem : f t ∈ insert y T₀P := by
                      rcases Nat.eq_zero_or_pos t with rfl | htpos
                      · rw [hf0]; exact hu
                      · have := (hfstep (t - 1) (by omega)).1; rwa [show t - 1 + 1 = t by omega] at this
                    have hfnotP : ∀ k ≤ len, f t ≠ p k := by
                      intro k hk heq
                      have wpref : Walk D (insert y T₀P) u (p k) t := by
                        rw [← hf0, ← heq]
                        simpa using walk_of_path_fun (fun j _ hj => by
                          have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                          (fun j hj => (hfstep j (by omega)).2) 0 t (Nat.zero_le t) le_rfl
                      exact Nat.find_min hex_p ht ⟨k, hk, wpref⟩
                    refine mem_sdiff.mpr ⟨(mem_insert.mp hfmem).resolve_left (by rw [← hplen_eq]; exact hfnotP len le_rfl), ?_⟩
                    intro hmemP
                    obtain ⟨k, hkR, hkeq⟩ := mem_image.mp hmemP
                    exact hfnotP k (mem_range.mp hkR).le hkeq.symm
                  have hfinj : Set.InjOn f (range m0 : Set ℕ) := by
                    have hlt_contra : ∀ t1 < m0, ∀ t2 < m0, t1 < t2 → f t1 = f t2 → False := by
                      intro t1 ht1' t2 ht2' hlt heq
                      have w1 : Walk D (insert y T₀P) u (f t1) t1 := by
                        rw [← hf0]
                        simpa using walk_of_path_fun (fun j _ hj => by
                          have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                          (fun j hj => (hfstep j (by omega)).2) 0 t1 (Nat.zero_le t1) le_rfl
                      have w2 : Walk D (insert y T₀P) (f t2) (p k0) (m0 - t2) := by
                        rw [← hfm]
                        exact walk_of_path_fun (fun j _ hj => by
                          have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                          (fun j hj => (hfstep j (by omega)).2) t2 m0 (by omega) le_rfl
                      rw [← heq] at w2
                      exact Nat.find_min hex_p (by omega : t1 + (m0 - t2) < m0)
                        ⟨k0, hk0L, w1.append w2⟩
                    intro t1 ht1 t2 ht2 heq
                    by_contra hne
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · exact hlt_contra t1 (mem_range.mp ht1) t2 (mem_range.mp ht2) hlt heq
                    · exact hlt_contra t2 (mem_range.mp ht2) t1 (mem_range.mp ht1) hgt heq.symm
                  have hsub : (range m0).image f ⊆ T₀P \ (range len).image p := fun z hz => by
                    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz; exact hf_in_S t (mem_range.mp ht)
                  have hc1 := card_le_card hsub
                  rw [card_image_of_injOn hfinj, card_range] at hc1
                  have hPsub : (range len).image p ⊆ T₀P := fun z hz => by
                    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz; exact hp_in_T0P a (mem_range.mp ha)
                  have hPcard : ((range len).image p).card = len := by
                    rw [card_image_of_injOn (fun a ha b hb h => hinj_p a b (by have := mem_range.mp ha; omega)
                      (by have := mem_range.mp hb; omega) h), card_range]
                  have hsdiff := card_sdiff_add_card_eq_card hPsub
                  omega
                exact ⟨k0, hk0L, m0, hm0_le, wk0⟩
            obtain ⟨k, hkL, l0, hl0, wk0⟩ := htoP
            by_cases hwin : k + 2 * Δ < len - 1
            · obtain ⟨d, hkd, hd_le, hd_not⟩ := exists_clean_within (L := len) (a := k) (K := 2 * Δ)
                hdirty_le hwin
              have wkd := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc k d hkd (by omega)
              exact ⟨d, by omega, hd_not, l0 + (d - k), by omega, wk0.append wkd⟩
            · have wk_y := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc k len hkL le_rfl
              rw [hplen_eq] at wk_y
              have w0d0 := walk_of_path_fun (fun j _ hj => hpMem j hj) hparc 0 d0 (Nat.zero_le d0) (by omega)
              have w_yd0 : Walk D (insert y T₀P) y (p d0) (1 + d0) := by
                have := Walk.step (hpMem 0 (Nat.zero_le len)) hyp0 w0d0
                rwa [Nat.add_comm]
              exact ⟨d0, by omega, hd0_not, l0 + (len - k) + (1 + d0), by omega,
                (wk0.append wk_y).append w_yd0⟩
          have hno_yT : ∀ u ∈ insert y T₀P, D x u ≠ true := by
            intro u hu hxu
            obtain ⟨d, hdL, hd_not, l, hl_le, wk⟩ := hreach_clean u hu
            have hpdx : D (p d) x = true := hclean_comp d hdL hd_not x hxL hxne
            have wcyc : Walk D V x x (1 + l + 1) := by
              have w1 := Walk.step (hsubV_yT hu) hxu (wk.mono hsubV_yT)
              have w2 := w1.snoc (hC.sub i hi1 (by omega) hxL) hpdx
              rwa [show l + 1 + 1 = 1 + l + 1 by omega] at w2
            exact free x (1 + l + 1) (by omega) (by omega) wcyc
          refine ⟨disjoint_left.mpr fun u hxu huU => ?_, hno_yT y (mem_insert_self y T₀P)⟩
          obtain ⟨m, hmI, hum⟩ := mem_biUnion.mp huU
          obtain ⟨hm1, hmi1⟩ := mem_Icc.mp hmI
          by_cases hmi2 : m ≤ i - 2
          · exact disjoint_left.mp (hno_long_back x hxL) hxu
              (mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmi2⟩, hum⟩)
          · have hmeq : m = i - 1 := by omega
            have huL : u ∈ L (i - 1) := hmeq ▸ hum
            have huT : u ∈ T₀P := mem_filter.mpr ⟨huL, fun yp hyp => by
              intro huyp; rw [huyp] at hxu; exact (hT0P_reach x hxL).2 yp hyp |>.1 (mem_outN.mp hxu).2⟩
            exact hno_yT u (mem_insert_of_mem huT) (mem_outN.mp hxu).2
        -- Proof of (d): `(outN D V y ∩ L (i + 1)).Nonempty` (using `hnoSuperFan` to rule out `H_{spiral-closed}`!)
        have hy_fwd : (outN D V y ∩ L (i + 1)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          set C' := insert y T₀P
          set T_e := (L i).erase y
          have hC'V : C' ⊆ V := hsubV_yT
          have hTeV : T_e ⊆ V := (erase_subset _ _).trans (hC.sub i hi1 (by omega))
          have hC'disjTe : Disjoint C' T_e := by
            refine disjoint_insert_left.mpr ⟨notMem_erase y (L i), ?_⟩
            exact (hC.disj (i - 1) i (by omega) (by omega) hi1 (by omega) (by omega)).mono hT0P_sub (erase_subset _ _)
          have hC'_cl : ∀ z ∈ C', outN D V z ⊆ C' ∪ T_e := by
            intro z hz x hx
            rcases mem_insert.mp hz with hzy | hzT
            · rw [hzy] at hx
              have hst := hC.stepL i hi1 (by omega) y hyL hx
              obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hst
              obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
              by_cases hj2 : j ≤ i - 2
              · exact (disjoint_left.mp (hno_long_back y hyL) hx
                  (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hj2⟩, hxj⟩)).elim
              · by_cases hj1eq : j = i - 1
                · have hxT : x ∈ T₀P := mem_filter.mpr ⟨hj1eq ▸ hxj, fun yp hyp => by
                    intro hxyp; rw [hxyp] at hx; exact (hT0P_reach y hyL).2 yp hyp |>.1 (mem_outN.mp hx).2⟩
                  exact mem_union_left _ (mem_insert_of_mem hxT)
                · by_cases hji_eq : j = i
                  · have hxLi : x ∈ L i := hji_eq ▸ hxj
                    have hxne : x ≠ y := by
                      intro hxy; rw [hxy] at hx
                      exact free y 1 le_rfl (by omega)
                        (.step (hC.sub i hi1 (by omega) hyL) (mem_outN.mp hx).2 (.refl y))
                    exact mem_union_right _ (mem_erase.mpr ⟨hxne, hxLi⟩)
                  · have hji1 : j = i + 1 := by omega
                    have : x ∈ outN D V y ∩ L (i + 1) := mem_inter.mpr ⟨hx, hji1 ▸ hxj⟩
                    rw [hemp] at this; exact (notMem_empty x this).elim
            · obtain ⟨hzL, hzNotY⟩ := mem_filter.mp hzT
              obtain ⟨hnoBack, hnoY⟩ := hT0P_clean z hzL hzNotY
              have hst := hC.stepL (i - 1) (by omega) (by omega) z hzL hx
              obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hst
              obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
              by_cases hj2 : j ≤ i - 2
              · exact (disjoint_left.mp hnoBack hx
                  (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, by omega⟩, hxj⟩)).elim
              · by_cases hj1eq : j = i - 1
                · have hxT : x ∈ T₀P := mem_filter.mpr ⟨hj1eq ▸ hxj, fun yp hyp => by
                    intro hxyp; rw [hxyp] at hx; exact hnoY yp hyp (mem_outN.mp hx).2⟩
                  exact mem_union_left _ (mem_insert_of_mem hxT)
                · have hji_eq : j = i := by omega
                  have hxLi : x ∈ L i := hji_eq ▸ hxj
                  by_cases hxy : x = y
                  · exact mem_union_left _ (hxy ▸ mem_insert_self y T₀P)
                  · exact mem_union_right _ (mem_erase.mpr ⟨hxy, hxLi⟩)
          have hTe_card : T_e.card = r - 1 := by rw [card_erase_of_mem hyL, hLi_eq]
          have hC'_nosink : ∀ z ∈ C', 1 ≤ (outN D C' z).card := by
            intro z hz
            have hsplit : outN D V z ⊆ outN D C' z ∪ T_e := fun x hx => by
              rcases mem_union.mp (hC'_cl z hz hx) with hxC | hxT
              · exact mem_union_left _ (mem_outN.mpr ⟨hxC, (mem_outN.mp hx).2⟩)
              · exact mem_union_right _ hxT
            have hc := (reg z (hC'V hz)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
            omega
          -- Pick a minimal nonempty `C'`-out-closed subset (sink SCC) `K ⊆ C'`:
          let fam := C'.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, outN D C' z ⊆ A)
          have hC'fam : C' ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
            ⟨y, mem_insert_self y T₀P⟩, fun _ _ => outN_subset⟩
          obtain ⟨K, hKfam, hKmin⟩ := exists_min_image fam Finset.card ⟨C', hC'fam⟩
          obtain ⟨hKpow, hKne, hKcl⟩ := mem_filter.mp hKfam
          have hKsub : K ⊆ C' := mem_powerset.mp hKpow
          have hKV : K ⊆ V := hKsub.trans hC'V
          have hKsc : ∀ a ∈ K, ∀ b ∈ K, ∃ m, Walk D K a b m := by
            intro a ha
            let R := K.filter (fun b => ∃ m, Walk D K a b m)
            have hRsub : R ⊆ K := filter_subset _ _
            have hRne : R.Nonempty := ⟨a, mem_filter.mpr ⟨ha, 0, .refl a⟩⟩
            have hRcl : ∀ z ∈ R, outN D C' z ⊆ R := by
              intro z hz w hw
              obtain ⟨hzK, m, wk⟩ := mem_filter.mp hz
              have hwK : w ∈ K := hKcl z hzK hw
              exact mem_filter.mpr ⟨hwK, m + 1, wk.snoc hwK (mem_outN.mp hw).2⟩
            have hReq : R = K := eq_of_subset_of_card_le hRsub
              (hKmin R (mem_filter.mpr ⟨mem_powerset.mpr (hRsub.trans hKsub), hRne, hRcl⟩))
            intro b hb; rw [← hReq] at hb; exact (mem_filter.mp hb).2
          have hKout : ∀ z ∈ K, outN D V z ⊆ K ∪ T_e := by
            intro z hz x hx
            rcases mem_union.mp (hC'_cl z (hKsub hz) hx) with hxC | hxT
            · exact mem_union_left _ (hKcl z hz (mem_outN.mpr ⟨hxC, (mem_outN.mp hx).2⟩))
            · exact mem_union_right _ hxT
          have hKge : q + 1 ≤ K.card := by
            by_contra hlt
            obtain ⟨s, hs, hsk⟩ := exists_sink (free.mono_set hKV) hKne (by omega : K.card ≤ q)
            obtain ⟨x, hx⟩ := card_pos.mp (hC'_nosink s (hKsub hs))
            exact hsk x (hKcl s hs hx) (mem_outN.mp hx).2
          have hC'card : C'.card ≤ r + 1 := by
            rw [card_insert_of_notMem hy_not_T0P]; omega
          by_cases hKle : K.card ≤ r
          · -- `K` is an `IsMinFanDelta` facing `T_e`, forcing `|K ∩ L (i - 1)| ≥ q`, contradicting `hnoNdf`!
            have hKfan : IsMinFanDelta D V q Δ K T_e :=
              ⟨hKV, hTeV, hC'disjTe.mono_left hKsub, hKge, hKle, hTe_card, hKsc, hKout⟩
            have hKinter : K.erase y ⊆ L (i - 1) ∩ parabolicFanN D V q Δ := by
              intro w hw
              have hwK : w ∈ K := mem_of_mem_erase hw
              have hwT : w ∈ T₀P := (mem_insert.mp (hKsub hwK)).resolve_left (mem_erase.mp hw).1
              exact mem_inter.mpr ⟨hT0P_sub hwT, mem_parabolicFanN hKfan hwK⟩
            have hKe : K.card - 1 ≤ (K.erase y).card := pred_card_le_card_erase
            have hnoMF : ¬ HasMinFanDelta D V q Δ (L (i - 1)) (L (i - 1 + 1)) := by
              intro hmf
              have hdrop := (hC.hDrop (i - 1) (by omega) (by omega)).1 hmf
              rw [show i - 1 + 1 = i by omega] at hdrop; omega
            have hc1 := hC.hnoNdf (i - 1) (by omega) (by omega) hnoMF
            have hc2 := card_le_card hKinter
            omega
          · -- `K.card = r + 1`: then `K = C' = insert y (L (i - 1))`, contradicting `hC.hnoSuperFan`!
            have hKeqC' : K = C' := eq_of_subset_of_card_le hKsub (by omega)
            have hKcard : K.card = C'.card := congrArg Finset.card hKeqC'
            have hT0P_eq : T₀P = L (i - 1) := eq_of_subset_of_card_le hT0P_sub (by
              have h1 := (clean_card_bounds hC (i := i - 1) (by omega) (by omega)).1
              have h2 : C'.card = T₀P.card + 1 := card_insert_of_notMem hy_not_T0P
              omega)
            have hKeq : K = insert y (L (i - 1)) := by rw [hKeqC']; dsimp only [C']; rw [hT0P_eq]
            exact hC.hnoSuperFan i hi2 (by omega) y hyL
              ⟨hKeq ▸ hKV, hTeV, hKeq ▸ hC'disjTe.mono_left hKsub,
                by rw [← hKeq]; dsimp only [r] at hKle hC'card ⊢; omega, hTe_card, hKeq ▸ hKsc, hKeq ▸ hKout⟩
        -- Package `yOpt = some y` into `LayerBackInv D V q Δ L i`!
        refine ⟨some y, fun y' hy' => by cases hy'; exact ⟨hyL, hLi_eq⟩,
          fun x hxL hne => hT0_zero x hxL (hne y rfl) |>.imp_right (fun h y' hy' => by cases hy'; exact h),
          fun y' hy' => ?_⟩
        cases hy'
        exact ⟨hi2, hno_long_back y hyL, hy_fwd, len, p, dirty, hqlen, hlen_le, hplen_eq,
          fun a ha => hT0P_sub (hp_in_T0P a ha), hinj_p, hparc, hyp0, hdirty_le, hclean_comp⟩

/-! ### 4. Theorem 3.2' (Bug-Free Backward-Jumping Collision), Continuous `g`, & Exact `a`-Tradeoff -/

/-- Reusable `hL12` base step for `rootStratDelta_floor` on `L' = setLayer2 D V T₀` (`|T₀| = q + Δ - shift`). -/
theorem setLayer2_hL12 {D : CH.Digraph} {V T₀ : Finset ℕ} {q Δ shift : ℕ}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (hΔq : Δ < q) (hshift : shift ≤ Δ)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hT0V : T₀ ⊆ V) (hT0card : T₀.card = q + Δ - shift) :
    let L' := setLayer2 D V T₀
    2 * (q + Δ) - shift - layerFanDeltaCount D V q Δ L' 2 ≤ ((Icc 1 2).biUnion L').card := by
  classical
  intro L'
  have hIcc2 : Icc 1 2 = {1, 2} := by decide
  have hdj12 : Disjoint (L' 1) (L' 2) := setLayer2_disj D V T₀ 1 2 le_rfl (by decide) (by decide)
  have hcard12 : ((Icc 1 2).biUnion L').card = (L' 1).card + (L' 2).card := by
    rw [hIcc2, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdj12]
  have hL1eq : L' 1 = T₀ := rfl
  have hL2V : L' 2 ⊆ V := by
    dsimp only [L', setLayer2]; exact sdiff_subset.trans (setBall2_sub hT0V 1)
  have hcl1 : ∀ z ∈ L' 1, outN D V z ⊆ L' 1 ∪ L' 2 := fun z hz y hy => by
    have hst := setLayer2_step D V T₀ 1 le_rfl z hz hy
    rwa [hIcc2, biUnion_insert, singleton_biUnion] at hst
  rw [hcard12]
  by_cases hL2big : q + Δ ≤ (L' 2).card
  · rw [hL1eq, hT0card]; omega
  · have hL2le : (L' 2).card ≤ q + Δ - 1 := by omega
    have hnosink : ∀ z ∈ L' 1, 1 ≤ (outN D (L' 1) z).card := by
      intro z hz
      by_contra h0
      have hsub2 : outN D V z ⊆ L' 2 := fun y hy => by
        rcases mem_union.mp (hcl1 z hz hy) with hy1 | hy2
        · have : y ∈ outN D (L' 1) z := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
          have := card_pos.mpr ⟨y, this⟩; omega
        · exact hy2
      have := (reg z (hT0V (hL1eq ▸ hz))).ge.trans (card_le_card hsub2); omega
    have hmf : HasMinFanDelta D V q Δ (L' 1) (L' 2) :=
      exists_minFanDelta_of_closed_sinkFree hq2 (by omega) free (hL1eq ▸ hT0V) hL2V hdj12
        (card_pos.mp (by rw [hL1eq, hT0card]; omega)) (by rw [hL1eq, hT0card]; omega) hL2le
        hnosink hcl1 (fun z hz => (reg z (hT0V (hL1eq ▸ hz))).ge)
    have ⟨_, _, hfan⟩ := hmf
    have hL2eq : (L' 2).card = q + Δ - 1 := hfan.2.2.2.2.2.1
    have hfc2 := layerFanDeltaCount_succ_of_fan D V q Δ L' (s := 1) le_rfl hmf
    rw [layerFanDeltaCount_one, Nat.zero_add] at hfc2
    rw [hfc2, hL1eq, hT0card, hL2eq]; omega

/-- Reusable `hL12` base step for `rootStratDelta_floor` on `L = bfs D V v` (`shift = 0`). -/
theorem bfs_hL12 {D : CH.Digraph} {V : Finset ℕ} {q Δ v : ℕ}
    (hq2 : 2 ≤ q) (_hΔ1 : 1 ≤ Δ) (hΔq : Δ < q)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ) (hv : v ∈ V) :
    let L := bfs D V v
    2 * (q + Δ) - 0 - layerFanDeltaCount D V q Δ L 2 ≤ ((Icc 1 2).biUnion L).card := by
  classical
  intro L
  have hIcc2 : Icc 1 2 = {1, 2} := by decide
  have hdj12 : Disjoint (L 1) (L 2) := bfs_disj 1 2 (by decide)
  have hcard12 : ((Icc 1 2).biUnion L).card = (L 1).card + (L 2).card := by
    rw [hIcc2, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdj12]
  have hL1card : (L 1).card = q + Δ := by dsimp only [L]; rw [bfs_one_eq_outN free (by omega) hv, reg v hv]
  rw [hcard12]
  by_cases hL2big : q + Δ ≤ (L 2).card
  · omega
  · have hcl1 : ∀ z ∈ L 1, outN D V z ⊆ L 1 ∪ L 2 := fun z hz y hy => by
      have hst := puncture_step (k := 1) free hv (by omega)
        (mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hz⟩) hy
      obtain ⟨j, hj, hyj⟩ := mem_biUnion.mp hst
      rcases (by have := mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl
      · exact mem_union_left _ hyj
      · exact mem_union_right _ hyj
    have hnosink : ∀ z ∈ L 1, 1 ≤ (outN D (L 1) z).card := by
      intro z hz
      by_contra h0
      have hsub2 : outN D V z ⊆ L 2 := fun y hy => by
        rcases mem_union.mp (hcl1 z hz hy) with hy1 | hy2
        · have : y ∈ outN D (L 1) z := mem_outN.mpr ⟨hy1, (mem_outN.mp hy).2⟩
          have := card_pos.mpr ⟨y, this⟩; omega
        · exact hy2
      have := (reg z (bfs_sub hv 1 hz)).ge.trans (card_le_card hsub2); omega
    have hmf : HasMinFanDelta D V q Δ (L 1) (L 2) :=
      exists_minFanDelta_of_closed_sinkFree hq2 (by omega) free (bfs_sub hv 1) (bfs_sub hv 2) hdj12
        (card_pos.mp (by omega)) (by omega) (by omega) hnosink hcl1
        (fun z hz => (reg z (bfs_sub hv 1 hz)).ge)
    have ⟨_, _, hfan⟩ := hmf
    have hL2eq : (L 2).card = q + Δ - 1 := hfan.2.2.2.2.2.1
    have hfc2 := layerFanDeltaCount_succ_of_fan D V q Δ L (s := 1) le_rfl hmf
    rw [layerFanDeltaCount_one, Nat.zero_add] at hfc2
    rw [hfc2, hL1card, hL2eq]; omega

/-- **Padé Lower Bound for Type-1 Non-`y*` Vertices (`L_ψ(z*) ≥ 2 * b - 2 * k - Δ - 2`):**
Unified across BOTH odd `q` (`b₂ = b + 1`) and even `q` (`b₂ = b`) with `ε = 2 / (r - 1) ≥ 2 / r`,
allowing `c₁ ≤ b` (`c_mid + 1 + c_tail(t₁)` can reach `b`)! -/
theorem pade_Lpsi_type1_non_ystar {bR rR DR kR c1R d1R P1R P2mR F1R : ℝ}
    (hb : 32 ≤ bR) (hD3 : 3 ≤ DR) (hDb : 2 * DR ≤ bR) (hr_lo : 2 * bR + DR ≤ rR)
    (hk1 : 1 ≤ kR) (hkD : kR ≤ DR - 1)
    (hc1_0 : 2 ≤ c1R) (hc1_le : c1R ≤ bR) (hd1 : d1R = 0 ∨ d1R = 1)
    (hP1 : bR * rR + (bR - kR + 1) - c1R ≤ P1R)
    (hP2 : (bR + 1 - kR) - c1R ≤ P2mR)
    (hF1 : (bR - kR + 1) + (rR - (DR - 1)) * (c1R + d1R - 1) ≤ F1R) :
    2 * bR - 2 * kR - DR - 2 ≤
      P2mR + (bR * rR) * Real.log ((P1R + (2 / (rR - 1)) * F1R) / (bR * rR)) := by
  set M₁R := bR * rR
  have hr_pos : 0 < rR := by linarith
  have hr1_pos : 0 < rR - 1 := by linarith
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; positivity
  have hd1_0 : 0 ≤ d1R := by rcases hd1 with rfl | rfl <;> norm_num
  have hd1_1 : d1R ≤ 1 := by rcases hd1 with rfl | rfl <;> norm_num
  have hF1_nn : 0 ≤ F1R := by
    have h1 : 0 ≤ (rR - (DR - 1)) * (c1R + d1R - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hdiv_mono : (2 / rR) * F1R ≤ (2 / (rR - 1)) * F1R :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hr1_pos (by linarith)) hF1_nn
  set X_lo : ℝ := (bR - kR + 1) + c1R + 2 * d1R - 2 - (DR - 1)
  have hXlo_pos : 0 < X_lo := by dsimp only [X_lo]; linarith
  have hZ_ge : M₁R + X_lo ≤ P1R + (2 / (rR - 1)) * F1R := by
    have hmulF := mul_le_mul_of_nonneg_left hF1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr_pos.le)
    have hsplit : (2 / rR) * ((bR - kR + 1) + (rR - (DR - 1)) * (c1R + d1R - 1)) =
        2 * (bR - kR + 1) / rR + 2 * (c1R + d1R - 1) - 2 * (DR - 1) * (c1R + d1R - 1) / rR := by
      field_simp [hr_pos.ne']; ring
    have hpos1 : 0 ≤ 2 * (bR - kR + 1) / rR := div_nonneg (by linarith) hr_pos.le
    have hcap2 : 2 * (DR - 1) * (c1R + d1R - 1) / rR ≤ DR - 1 := by
      rw [div_le_iff₀ hr_pos]
      have : 2 * (c1R + d1R - 1) ≤ rR := by linarith
      nlinarith only [hD3, this]
    dsimp only [M₁R, X_lo]
    linarith only [hP1, hdiv_mono, hmulF, hsplit, hpos1, hcap2]
  have hlog_mono : M₁R * Real.log ((M₁R + X_lo) / M₁R) ≤
      M₁R * Real.log ((P1R + (2 / (rR - 1)) * F1R) / M₁R) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (by linarith) hM1_pos) (div_le_div_of_nonneg_right hZ_ge hM1_pos.le))
      hM1_pos.le
  set y : ℝ := X_lo / M₁R
  have hy0 : 0 ≤ y := div_nonneg hXlo_pos.le hM1_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (M₁R + X_lo) / M₁R := by dsimp only [y]; field_simp [hM1_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * M₁R + X_lo := by linarith
  have hpade_eq : M₁R * (2 * y / (2 + y)) = 2 * M₁R * X_lo / (2 * M₁R + X_lo) := by
    dsimp only [y]; field_simp [hM1_pos.ne', hden_pos.ne']
  have hnum_nn : 0 ≤ (kR + DR + 3 - bR - c1R) * (2 * M₁R + X_lo) + 2 * M₁R * X_lo := by
    have hid : (kR + DR + 3 - bR - c1R) * (2 * M₁R + X_lo) + 2 * M₁R * X_lo =
        M₁R * (4 * d1R + 6) -
          (bR + c1R + 2 * d1R - kR - DR) * (bR + c1R - kR - DR - 3) := by
      dsimp only [X_lo]; ring
    rw [hid]
    have hM1_lo : 2 * bR ^ 2 ≤ M₁R := by dsimp only [M₁R]; nlinarith only [hb, hD3, hr_lo]
    have hA1 : 0 ≤ bR + c1R + 2 * d1R - kR - DR := by linarith
    have hA2 : bR + c1R + 2 * d1R - kR - DR ≤ 2 * bR := by linarith
    have hB2 : bR + c1R - kR - DR - 3 ≤ 2 * bR := by linarith
    have hprod : (bR + c1R + 2 * d1R - kR - DR) * (bR + c1R - kR - DR - 3) ≤ 4 * bR ^ 2 := by
      nlinarith only [hb, hA1, hA2, hB2]
    have hMterm : 6 * M₁R ≤ M₁R * (4 * d1R + 6) := by nlinarith only [hM1_pos, hd1_0]
    nlinarith only [hM1_lo, hprod, hMterm]
  have hfrac : 2 * bR - 2 * kR - DR - 2 ≤
      ((bR + 1 - kR) - c1R) + 2 * M₁R * X_lo / (2 * M₁R + X_lo) := by
    have hdiff : ((bR + 1 - kR) - c1R) + 2 * M₁R * X_lo / (2 * M₁R + X_lo) -
        (2 * bR - 2 * kR - DR - 2) =
        ((kR + DR + 3 - bR - c1R) * (2 * M₁R + X_lo) + 2 * M₁R * X_lo) / (2 * M₁R + X_lo) := by
      field_simp [hden_pos.ne']; ring
    have hnn := div_nonneg hnum_nn hden_pos.le
    linarith only [hdiff, hnn]
  have hmul := mul_le_mul_of_nonneg_left hpade hM1_pos.le
  linarith only [hP2, hlog_mono, hmul, hpade_eq, hfrac]

/-- **Padé Lower Bound for Type-1 `y*` Vertex (`L_ψ(y*) ≥ 2 * b - 3 * Δ + 2`):**
Unified across BOTH odd and even `q` with `ε = 2 / (r - 1) ≥ 2 / r`! -/
theorem pade_Lpsi_type1_ystar {bR rR DR c1R d1R P1R P2mR F1R : ℝ}
    (hb : 32 ≤ bR) (hD3 : 3 ≤ DR) (hDb : 2 * DR ≤ bR)
    (hr_lo : 2 * bR + DR ≤ rR)
    (hc1_0 : 0 ≤ c1R) (hc1_le : c1R ≤ bR - 1) (hd1 : d1R = 0 ∨ d1R = 1)
    (hP1 : bR * rR + (bR + 1 - DR) - c1R ≤ P1R)
    (hP2 : (bR + 2 - DR) - (c1R + d1R) ≤ P2mR)
    (hF1 : (rR - (DR - 1)) + (rR - (DR - 1)) * (c1R + d1R) ≤ F1R) :
    2 * bR - 3 * DR + 2 ≤
      P2mR + (bR * rR) * Real.log ((P1R + (2 / (rR - 1)) * F1R) / (bR * rR)) := by
  set M₁R := bR * rR
  have hr_pos : 0 < rR := by linarith
  have hr1_pos : 0 < rR - 1 := by linarith
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; positivity
  have hd1_0 : 0 ≤ d1R := by rcases hd1 with rfl | rfl <;> norm_num
  have hd1_1 : d1R ≤ 1 := by rcases hd1 with rfl | rfl <;> norm_num
  have hF1_nn : 0 ≤ F1R := by
    have h1 : 0 ≤ (rR - (DR - 1)) * (c1R + d1R) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hdiv_mono : (2 / rR) * F1R ≤ (2 / (rR - 1)) * F1R :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hr1_pos (by linarith)) hF1_nn
  set X_lo : ℝ := (bR + 1 - DR) + c1R + 2 * d1R + 1 - (DR - 1)
  have hXlo_pos : 0 < X_lo := by dsimp only [X_lo]; linarith
  have hZ_ge : M₁R + X_lo ≤ P1R + (2 / (rR - 1)) * F1R := by
    have hmulF := mul_le_mul_of_nonneg_left hF1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr_pos.le)
    have hsplit : (2 / rR) * ((rR - (DR - 1)) + (rR - (DR - 1)) * (c1R + d1R)) =
        2 * (rR - (DR - 1)) / rR + 2 * (c1R + d1R) - 2 * (DR - 1) * (c1R + d1R) / rR := by
      field_simp [hr_pos.ne']; ring
    have hge1 : 1 ≤ 2 * (rR - (DR - 1)) / rR := by
      rw [le_div_iff₀ hr_pos]; linarith
    have hcap2 : 2 * (DR - 1) * (c1R + d1R) / rR ≤ DR - 1 := by
      rw [div_le_iff₀ hr_pos]
      have : 2 * (c1R + d1R) ≤ rR := by linarith
      nlinarith only [hD3, this]
    dsimp only [M₁R, X_lo]
    linarith only [hP1, hdiv_mono, hmulF, hsplit, hge1, hcap2]
  have hlog_mono : M₁R * Real.log ((M₁R + X_lo) / M₁R) ≤
      M₁R * Real.log ((P1R + (2 / (rR - 1)) * F1R) / M₁R) :=
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (by linarith) hM1_pos) (div_le_div_of_nonneg_right hZ_ge hM1_pos.le))
      hM1_pos.le
  set y : ℝ := X_lo / M₁R
  have hy0 : 0 ≤ y := div_nonneg hXlo_pos.le hM1_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (M₁R + X_lo) / M₁R := by dsimp only [y]; field_simp [hM1_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * M₁R + X_lo := by linarith
  have hpade_eq : M₁R * (2 * y / (2 + y)) = 2 * M₁R * X_lo / (2 * M₁R + X_lo) := by
    dsimp only [y]; field_simp [hM1_pos.ne', hden_pos.ne']
  have hnum_nn : 0 ≤ (2 * DR - bR - c1R - d1R) * (2 * M₁R + X_lo) + 2 * M₁R * X_lo := by
    have hid : (2 * DR - bR - c1R - d1R) * (2 * M₁R + X_lo) + 2 * M₁R * X_lo =
        M₁R * (2 * d1R + 6) -
          (bR + c1R + d1R - 2 * DR) * (bR + c1R + 2 * d1R - 2 * DR + 3) := by
      dsimp only [X_lo]; ring
    rw [hid]
    have hM1_lo : 2 * bR ^ 2 ≤ M₁R := by dsimp only [M₁R]; nlinarith only [hb, hD3, hr_lo]
    have hA1 : 0 ≤ bR + c1R + d1R - 2 * DR := by linarith
    have hA2 : bR + c1R + d1R - 2 * DR ≤ 2 * bR := by linarith
    have hB2 : bR + c1R + 2 * d1R - 2 * DR + 3 ≤ 2 * bR + 3 := by linarith
    have hprod : (bR + c1R + d1R - 2 * DR) * (bR + c1R + 2 * d1R - 2 * DR + 3) ≤
        2 * bR * (2 * bR + 3) := by
      nlinarith only [hb, hA1, hA2, hB2]
    have hMterm : 6 * M₁R ≤ M₁R * (2 * d1R + 6) := by nlinarith only [hM1_pos, hd1_0]
    nlinarith only [hb, hM1_lo, hprod, hMterm]
  have hfrac : 2 * bR - 3 * DR + 2 ≤
      ((bR + 2 - DR) - (c1R + d1R)) + 2 * M₁R * X_lo / (2 * M₁R + X_lo) := by
    have hdiff : ((bR + 2 - DR) - (c1R + d1R)) + 2 * M₁R * X_lo / (2 * M₁R + X_lo) -
        (2 * bR - 3 * DR + 2) =
        ((2 * DR - bR - c1R - d1R) * (2 * M₁R + X_lo) + 2 * M₁R * X_lo) / (2 * M₁R + X_lo) := by
      field_simp [hden_pos.ne']; ring
    have hnn := div_nonneg hnum_nn hden_pos.le
    linarith only [hdiff, hnn]
  have hmul := mul_le_mul_of_nonneg_left hpade hM1_pos.le
  linarith only [hP2, hlog_mono, hmul, hpade_eq, hfrac]

/-- **Theorem 3.2'(1) — Exact Layer-by-Layer Contraction (NO `\ J_hit` in `Y_i`!):**
For `Y_i := (L i).filter (fun u => Disjoint (outN D V u) B_{i+1})` and `Y_{i+1} := L (i + 1) \ B_{i+1}`
with `Y_{i+1}.card ≤ 2 * Δ - 1`: `Y_i.card ≤ (L (i + 1) \ B_next).card - (q + Δ - (L i).card)`. -/
theorem layer_contraction_clean {D : CH.Digraph} {V B_next : Finset ℕ} {q Δ b₁ shift i : ℕ}
    {L : ℕ → Finset ℕ}
    (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (h2Δ : 2 * Δ ≤ q)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (hi1 : 1 ≤ i) (hib : i ≤ b₁)
    (hInv : LayerBackInv D V q Δ L i)
    (hYnext_le : (L (i + 1) \ B_next).card ≤ 2 * Δ - 1) :
    let Y_i := (L i).filter (fun u => Disjoint (outN D V u) B_next)
    Y_i.card ≤ (L (i + 1) \ B_next).card - (q + Δ - (L i).card) := by
  classical
  intro Y_i
  by_cases hY0 : Y_i = ∅
  · rw [hY0, card_empty]; exact Nat.zero_le _
  · set r := q + Δ
    set Y_next := L (i + 1) \ B_next
    obtain ⟨yOpt, hySpec, hT0_clean, hT0_ystar⟩ := hInv
    set Y'_i := Y_i.filter (fun u => ∀ y, yOpt = some y → u ≠ y)
    by_cases hY'emp : Y'_i = ∅
    · cases hy : yOpt with
      | none =>
        exfalso
        obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hY0
        have : u ∈ Y'_i := mem_filter.mpr ⟨hu, fun _ h => by rw [hy] at h; cases h⟩
        rw [hY'emp] at this; exact notMem_empty u this
      | some y =>
        have hLi_eq : (L i).card = q + Δ := (hySpec y hy).2
        have hYsub : Y_i ⊆ {y} := fun u hu => by
          rw [mem_singleton]; by_contra hne
          have : u ∈ Y'_i := mem_filter.mpr ⟨hu, fun y' hy' => by rw [hy] at hy'; cases hy'; exact hne⟩
          rw [hY'emp] at this; exact notMem_empty u this
        have hyY : y ∈ Y_i := by
          obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hY0
          have := mem_singleton.mp (hYsub hu); rwa [← this]
        obtain ⟨_, _, ⟨u1, hu1⟩, _⟩ := hT0_ystar y hy
        obtain ⟨hu1out, hu1L⟩ := mem_inter.mp hu1
        have hu1_notB : u1 ∉ B_next := fun hm => disjoint_left.mp (mem_filter.mp hyY).2 hu1out hm
        have hYn_pos : 1 ≤ Y_next.card := card_pos.mpr ⟨u1, mem_sdiff.mpr ⟨hu1L, hu1_notB⟩⟩
        have hc := card_le_card hYsub
        rw [card_singleton] at hc; rw [hLi_eq, Nat.sub_self, Nat.sub_zero]
        omega
    · have hY'ne : Y'_i.Nonempty := nonempty_iff_ne_empty.mpr hY'emp
      have hY'subL : Y'_i ⊆ L i := (filter_subset _ _).trans (filter_subset _ _)
      have hY'V : Y'_i ⊆ V := hY'subL.trans (hC.sub i hi1 (by omega))
      have hY'cl : ∀ u ∈ Y'_i, outN D V u ⊆ outN D Y'_i u ∪ ((L i \ Y_i) ∪ Y_next) := by
        intro u hu x hx
        obtain ⟨huY, huNotY⟩ := mem_filter.mp hu
        obtain ⟨huL, huDisjB⟩ := mem_filter.mp huY
        obtain ⟨hnoBack, hnoY⟩ := hT0_clean u huL huNotY
        have hst := hC.stepL i hi1 hib u huL hx
        obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hst
        obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
        by_cases hjb : j ≤ i - 1
        · exact (disjoint_left.mp hnoBack hx
            (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, hxj⟩)).elim
        · by_cases hjeq : j = i
          · have hxL : x ∈ L i := hjeq ▸ hxj
            by_cases hxY : x ∈ Y_i
            · refine mem_union_left _ (mem_outN.mpr ⟨mem_filter.mpr ⟨hxY, fun y hy => ?_⟩, (mem_outN.mp hx).2⟩)
              intro hxy; rw [hxy] at hx; exact hnoY y hy (mem_outN.mp hx).2
            · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hxL, hxY⟩))
          · have hji1 : j = i + 1 := by omega
            have hxNotB : x ∉ B_next := fun hm => disjoint_left.mp huDisjB hx hm
            exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hji1 ▸ hxj, hxNotB⟩))
      have hY'_le_q : Y'_i.card ≤ q := by
        by_contra hgt
        have hdeg2 : ∀ u ∈ Y'_i, 2 ≤ (outN D Y'_i u).card := by
          intro u hu
          have hc1 := (reg u (hY'V hu)).ge.trans ((card_le_card (hY'cl u hu)).trans (card_union_le _ _))
          have hc2 := card_union_le (L i \ Y_i) Y_next
          have hsdiff : (L i \ Y_i).card + Y_i.card = (L i).card :=
            card_sdiff_add_card_eq_card (filter_subset _ (L i))
          have hY'leY : Y'_i.card ≤ Y_i.card := card_le_card (filter_subset _ _)
          have hLle := (clean_card_bounds hC hi1 (by omega)).1
          omega
        have hbig := above_diagonal_all (q := q) (r := 2) hq2 D Y'_i hY'ne hdeg2 (free.mono_set hY'V)
        have hLle := (clean_card_bounds hC hi1 (by omega)).1
        have hY'leL : Y'_i.card ≤ (L i).card := card_le_card hY'subL
        omega
      obtain ⟨xStar, hxStarY', hxStarSink⟩ := exists_sink (free.mono_set hY'V) hY'ne hY'_le_q
      have hxStar0 : (outN D Y'_i xStar).card = 0 := by
        by_contra hpos0
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (outN D Y'_i xStar).card)
        exact hxStarSink w (mem_outN.mp hw).1 (mem_outN.mp hw).2
      have hc1 := (reg xStar (hY'V hxStarY')).ge.trans ((card_le_card (hY'cl xStar hxStarY')).trans (card_union_le _ _))
      have hc2 := card_union_le (L i \ Y_i) Y_next
      have hsdiff : (L i \ Y_i).card + Y_i.card = (L i).card :=
        card_sdiff_add_card_eq_card (filter_subset _ (L i))
      have hLle := (clean_card_bounds hC hi1 (by omega)).1
      omega

/-- **Exact `c`-Independent Type-2 Triangular Cap (`2 * ∑ min (Δ - 1) (2 Δ - 1 - d) ≤ 3 * Δ * (Δ - 1)`):** -/
theorem type2_unjump_sum_le {Δ c : ℕ} {f : ℕ → ℕ} (hΔ1 : 1 ≤ Δ)
    (hf : ∀ t < c, f t ≤ min (Δ - 1) (2 * Δ - 1 - (c - 1 - t))) :
    2 * (∑ t ∈ range c, f t) ≤ 3 * Δ * (Δ - 1) := by
  have hre : ∑ t ∈ range c, f t ≤ ∑ d ∈ range c, min (Δ - 1) (2 * Δ - 1 - d) := by
    have h1 : ∑ t ∈ range c, f t ≤ ∑ t ∈ range c, min (Δ - 1) (2 * Δ - 1 - (c - 1 - t)) :=
      sum_le_sum fun t ht => hf t (mem_range.mp ht)
    have hbij : ∑ t ∈ range c, min (Δ - 1) (2 * Δ - 1 - (c - 1 - t)) =
        ∑ d ∈ range c, min (Δ - 1) (2 * Δ - 1 - d) :=
      sum_bij (fun t _ => c - 1 - t) (fun t ht => mem_range.mpr (by have := mem_range.mp ht; omega))
        (fun t1 ht1 t2 ht2 h => by have := mem_range.mp ht1; have := mem_range.mp ht2; omega)
        (fun d hd => ⟨c - 1 - d, mem_range.mpr (by have := mem_range.mp hd; omega),
          by have := mem_range.mp hd; omega⟩)
        (fun _ _ => rfl)
    omega
  have htrunc : ∑ d ∈ range c, min (Δ - 1) (2 * Δ - 1 - d) ≤
      ∑ d ∈ range (2 * Δ - 1), min (Δ - 1) (2 * Δ - 1 - d) := by
    by_cases hc : c ≤ 2 * Δ - 1
    · exact sum_le_sum_of_subset (range_mono hc)
    · have hun : range c = range (2 * Δ - 1) ∪ Ico (2 * Δ - 1) c := by
        ext d; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdj : Disjoint (range (2 * Δ - 1)) (Ico (2 * Δ - 1) c) :=
        disjoint_left.mpr fun d h1 h2 => by have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
      rw [hun, sum_union hdj]
      have hz : ∑ d ∈ Ico (2 * Δ - 1) c, min (Δ - 1) (2 * Δ - 1 - d) = 0 :=
        sum_eq_zero fun d hd => by have := (mem_Ico.mp hd).1; omega
      rw [hz, add_zero]
  by_cases hΔ1eq : Δ = 1
  · subst hΔ1eq
    have hz : ∑ t ∈ range c, f t = 0 :=
      sum_eq_zero fun t ht => by have := hf t (mem_range.mp ht); omega
    rw [hz]
  have hΔ2 : 2 ≤ Δ := by omega
  have hsplit : range (2 * Δ - 1) = range (Δ + 1) ∪ Ico (Δ + 1) (2 * Δ - 1) := by
    ext d; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdj2 : Disjoint (range (Δ + 1)) (Ico (Δ + 1) (2 * Δ - 1)) :=
    disjoint_left.mpr fun d h1 h2 => by have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
  have hpart1 : ∑ d ∈ range (Δ + 1), min (Δ - 1) (2 * Δ - 1 - d) = (Δ + 1) * (Δ - 1) := by
    have hpt : ∀ d ∈ range (Δ + 1), min (Δ - 1) (2 * Δ - 1 - d) = Δ - 1 := fun d hd => by
      have := mem_range.mp hd; omega
    rw [sum_congr rfl hpt, sum_const, card_range, smul_eq_mul]
  have hpart2 : 2 * (∑ d ∈ Ico (Δ + 1) (2 * Δ - 1), min (Δ - 1) (2 * Δ - 1 - d)) =
      (Δ - 2) * (Δ - 1) := by
    have hbij3 : ∑ d ∈ Ico (Δ + 1) (2 * Δ - 1), min (Δ - 1) (2 * Δ - 1 - d) =
        ∑ k ∈ Icc 1 (Δ - 2), k :=
      sum_bij (fun d _ => 2 * Δ - 1 - d)
        (fun d hd => mem_Icc.mpr (by have := mem_Ico.mp hd; omega))
        (fun d1 hd1 d2 hd2 h => by have := mem_Ico.mp hd1; have := mem_Ico.mp hd2; omega)
        (fun k hk => ⟨2 * Δ - 1 - k, mem_Ico.mpr (by have := mem_Icc.mp hk; omega),
          by have := mem_Icc.mp hk; omega⟩)
        (fun d hd => by have := mem_Ico.mp hd; omega)
    have hsum_k : 2 * (∑ k ∈ Icc 1 (Δ - 2), k) = (Δ - 2) * (Δ - 1) := by
      have h1 : ∑ k ∈ Icc 1 (Δ - 2), k = ∑ k ∈ range (Δ - 1), k := by
        have hun : range (Δ - 1) = insert 0 (Icc 1 (Δ - 2)) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hun, sum_insert (by simp), zero_add]
      rw [h1, Nat.mul_comm, Finset.sum_range_id_mul_two (Δ - 1)]
      have : Δ - 1 - 1 = Δ - 2 := by omega
      rw [this, Nat.mul_comm]
    rw [hbij3, hsum_k]
  have htot : 2 * (∑ d ∈ range (2 * Δ - 1), min (Δ - 1) (2 * Δ - 1 - d)) = 3 * Δ * (Δ - 1) := by
    rw [hsplit, sum_union hdj2, Nat.mul_add, hpart1, hpart2]
    zify [show 1 ≤ Δ by omega, hΔ2]; ring
  omega

/-- **Exact `a`-Tradeoff Early + Late `R`-Vertex Cap (`2 * (late + early) ≤ (3 * Δ - 4) * (Δ - 1)`):** -/
theorem early_late_R_sum_le {Δ : ℕ} (hΔ3 : 3 ≤ Δ) :
    let s_late := (Δ + 1) / 2
    2 * (s_late * (Δ - 1) + ∑ jt ∈ Icc 1 (2 * Δ), (Δ - 1 - (s_late + jt + 1 - Δ))) ≤
      (3 * Δ - 4) * (Δ - 1) := by
  intro s_late
  set k0 := Δ - 1 - s_late
  have hk0_eq : s_late + k0 = Δ - 1 := by dsimp only [s_late, k0]; omega
  have hsplit : Icc 1 (2 * Δ) = Icc 1 k0 ∪ (Icc (k0 + 1) (k0 + Δ - 2) ∪ Icc (k0 + Δ - 1) (2 * Δ)) := by
    ext jt; simp only [mem_union, mem_Icc]; dsimp only [s_late, k0]; omega
  have hdj1 : Disjoint (Icc 1 k0) (Icc (k0 + 1) (k0 + Δ - 2) ∪ Icc (k0 + Δ - 1) (2 * Δ)) :=
    disjoint_left.mpr fun jt h1 h2 => by
      have := (mem_Icc.mp h1).2
      rcases mem_union.mp h2 with ha | hb <;> [have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1] <;> omega
  have hdj2 : Disjoint (Icc (k0 + 1) (k0 + Δ - 2)) (Icc (k0 + Δ - 1) (2 * Δ)) :=
    disjoint_left.mpr fun jt h1 h2 => by
      have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  have hp1 : ∑ jt ∈ Icc 1 k0, (Δ - 1 - (s_late + jt + 1 - Δ)) = k0 * (Δ - 1) := by
    have hpt : ∀ jt ∈ Icc 1 k0, Δ - 1 - (s_late + jt + 1 - Δ) = Δ - 1 := fun jt hj => by
      have := mem_Icc.mp hj; dsimp only [s_late, k0] at *; omega
    rw [sum_congr rfl hpt, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hp2 : 2 * (∑ jt ∈ Icc (k0 + 1) (k0 + Δ - 2), (Δ - 1 - (s_late + jt + 1 - Δ))) =
      (Δ - 2) * (Δ - 1) := by
    have hbij : ∑ jt ∈ Icc (k0 + 1) (k0 + Δ - 2), (Δ - 1 - (s_late + jt + 1 - Δ)) =
        ∑ k ∈ Icc 1 (Δ - 2), k :=
      sum_bij (fun jt _ => Δ - 1 - (s_late + jt + 1 - Δ))
        (fun jt hj => mem_Icc.mpr (by have := mem_Icc.mp hj; dsimp only [s_late, k0] at *; omega))
        (fun j1 h1 j2 h2 h => by have := mem_Icc.mp h1; have := mem_Icc.mp h2; dsimp only [s_late, k0] at *; omega)
        (fun k hk => ⟨k0 + (Δ - 1 - k),
          mem_Icc.mpr (by have := mem_Icc.mp hk; dsimp only [s_late, k0] at *; omega),
          by have := mem_Icc.mp hk; dsimp only [s_late, k0] at *; omega⟩)
        (fun _ _ => rfl)
    have hsum_k : 2 * (∑ k ∈ Icc 1 (Δ - 2), k) = (Δ - 2) * (Δ - 1) := by
      have h1 : ∑ k ∈ Icc 1 (Δ - 2), k = ∑ k ∈ range (Δ - 1), k := by
        have hun : range (Δ - 1) = insert 0 (Icc 1 (Δ - 2)) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hun, sum_insert (by simp), zero_add]
      rw [h1, Nat.mul_comm, Finset.sum_range_id_mul_two (Δ - 1)]
      have : Δ - 1 - 1 = Δ - 2 := by omega
      rw [this, Nat.mul_comm]
    rw [hbij, hsum_k]
  have hp3 : ∑ jt ∈ Icc (k0 + Δ - 1) (2 * Δ), (Δ - 1 - (s_late + jt + 1 - Δ)) = 0 :=
    sum_eq_zero fun jt hj => by have := (mem_Icc.mp hj).1; dsimp only [s_late, k0] at *; omega
  rw [hsplit, sum_union hdj1, sum_union hdj2, hp1, hp3, add_zero, Nat.mul_add, Nat.mul_add, hp2]
  have hadd : 2 * (s_late * (Δ - 1)) + 2 * (k0 * (Δ - 1)) = 2 * ((Δ - 1) * (Δ - 1)) := by
    have : s_late * (Δ - 1) + k0 * (Δ - 1) = (s_late + k0) * (Δ - 1) := (Nat.add_mul _ _ _).symm
    rw [← Nat.mul_add, this, hk0_eq]
  rw [← Nat.add_assoc, hadd]
  exact le_of_eq (by zify [show 1 ≤ Δ by omega, show 2 ≤ Δ by omega, show 4 ≤ 3 * Δ by omega]; ring)

/-- **Acyclic Exit-Distance Sum Bound (`2 * ∑_{z ∈ R₀} d₀(z) ≤ m * (m + 1)`):**
If every `z ∈ R₀` (`Disjoint R₀ M`) reaches `M` inside `R₀ ∪ M` via minimum distance `d₀ z ≥ 1`,
then `2 * ∑ z ∈ R₀, d₀ z ≤ R₀.card * (R₀.card + 1)` and `∀ z ∈ R₀, d₀ z ≤ R₀.card`! -/
theorem acyclic_reach_dist_sum_le {D : CH.Digraph} {M : Finset ℕ} :
    ∀ m (R₀ : Finset ℕ), R₀.card = m → Disjoint R₀ M →
      (∀ z ∈ R₀, ∃ l, 1 ≤ l ∧ ∃ w ∈ M, Walk D (R₀ ∪ M) z w l) →
      ∀ (d₀ : ℕ → ℕ),
        (∀ z ∈ R₀, 1 ≤ d₀ z ∧
          (∃ w ∈ M, Walk D (R₀ ∪ M) z w (d₀ z)) ∧
          (∀ l, 1 ≤ l → l < d₀ z → ∀ w ∈ M, ¬ Walk D (R₀ ∪ M) z w l)) →
        (∀ z ∈ R₀, d₀ z ≤ m) ∧ 2 * (∑ z ∈ R₀, d₀ z) ≤ m * (m + 1) := by
  classical
  intro m
  induction m with
  | zero =>
    intro R₀ hcard _ _ d₀ _
    have h0 : R₀ = ∅ := card_eq_zero.mp hcard
    subst h0; simp
  | succ m ih =>
    intro R₀ hcard hdj hreach d₀ hd0
    have hne : R₀.Nonempty := card_pos.mp (by omega)
    obtain ⟨zmax, hzmaxR, hzmax_ge⟩ := exists_max_image R₀ d₀ hne
    -- Every `z ∈ R₀` has `d₀ z ≤ m + 1` (if `d₀ zmax > m + 1`, shortest walk from `zmax` hits `m + 2` distinct vertices of `R₀`!):
    have hmax_le : d₀ zmax ≤ m + 1 := by
      obtain ⟨hd1, ⟨w, hwM, wk⟩, _⟩ := hd0 zmax hzmaxR
      obtain ⟨f, hf0, hfw, hfstep⟩ := wk.toFun
      have hf_in_R : ∀ t < d₀ zmax, f t ∈ R₀ := by
        intro t ht
        have hfmem : f t ∈ R₀ ∪ M := by
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · rw [hf0]; exact mem_union_left _ hzmaxR
          · have := (hfstep (t - 1) (by omega)).1; rwa [show t - 1 + 1 = t by omega] at this
        rcases mem_union.mp hfmem with hr | hm
        · exact hr
        · exfalso
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · rw [hf0] at hm; exact disjoint_left.mp hdj hzmaxR hm
          · have wpref : Walk D (R₀ ∪ M) zmax (f t) t := by
              rw [← hf0]
              simpa using walk_of_path_fun (fun j _ hj => by
                have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                (fun j hj => (hfstep j (by omega)).2) 0 t (Nat.zero_le t) le_rfl
            exact (hd0 zmax hzmaxR).2.2 t htpos ht (f t) hm wpref
      have hfinj : Set.InjOn f (range (d₀ zmax) : Set ℕ) := by
        have hlt_contra : ∀ t1 < d₀ zmax, ∀ t2 < d₀ zmax, t1 < t2 → f t1 = f t2 → False := by
          intro t1 ht1' t2 ht2' hlt heq
          have w1 : Walk D (R₀ ∪ M) zmax (f t1) t1 := by
            rw [← hf0]
            simpa using walk_of_path_fun (fun j _ hj => by
              have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
              (fun j hj => (hfstep j (by omega)).2) 0 t1 (Nat.zero_le t1) le_rfl
          have w2 : Walk D (R₀ ∪ M) (f t2) w (d₀ zmax - t2) := by
            rw [← hfw]
            exact walk_of_path_fun (fun j _ hj => by
              have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
              (fun j hj => (hfstep j (by omega)).2) t2 (d₀ zmax) (by omega) le_rfl
          rw [← heq] at w2
          exact (hd0 zmax hzmaxR).2.2 (t1 + (d₀ zmax - t2)) (by omega)
            (by omega) w hwM (w1.append w2)
        intro t1 ht1 t2 ht2 heq
        by_contra hne2
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · exact hlt_contra t1 (mem_range.mp ht1) t2 (mem_range.mp ht2) hlt heq
        · exact hlt_contra t2 (mem_range.mp ht2) t1 (mem_range.mp ht1) hgt heq.symm
      have hsub : (range (d₀ zmax)).image f ⊆ R₀ := fun z hz => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz; exact hf_in_R t (mem_range.mp ht)
      have hc := card_le_card hsub
      rw [card_image_of_injOn hfinj, card_range, hcard] at hc
      exact hc
    -- For every `z ∈ R₀.erase zmax`, its shortest walk to `M` never visits `zmax` (otherwise `d₀ zmax < d₀ z`!):
    set R' := R₀.erase zmax
    have hR'card : R'.card = m := by rw [card_erase_of_mem hzmaxR, hcard]; omega
    have hR'dj : Disjoint R' M := hdj.mono_left (erase_subset _ _)
    have hwk_R' : ∀ z ∈ R', ∃ w ∈ M, Walk D (R' ∪ M) z w (d₀ z) := by
      intro z hzR'
      have hzR : z ∈ R₀ := mem_of_mem_erase hzR'
      obtain ⟨hd1, ⟨w, hwM, wk⟩, _⟩ := hd0 z hzR
      obtain ⟨f, hf0, hfw, hfstep⟩ := wk.toFun
      have hno_zmax : ∀ j, 1 ≤ j → j ≤ d₀ z → f j ∈ R' ∪ M := by
        intro j hj1 hjle
        have hfj : f j ∈ R₀ ∪ M := by
          have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this
        rcases mem_union.mp hfj with hr | hm
        · refine mem_union_left _ (mem_erase.mpr ⟨?_, hr⟩)
          intro heq
          have w2 : Walk D (R₀ ∪ M) zmax w (d₀ z - j) := by
            rw [← heq, ← hfw]
            exact walk_of_path_fun (fun t _ ht => by
              have := (hfstep (t - 1) (by omega)).1; rwa [show t - 1 + 1 = t by omega] at this)
              (fun t ht => (hfstep t (by omega)).2) j (d₀ z) hjle le_rfl
          have hlt_zmax : d₀ z - j < d₀ zmax := by have := hzmax_ge z hzR; omega
          have hpos2 : 1 ≤ d₀ z - j := by
            by_contra h0
            have hjeq : j = d₀ z := by omega
            subst hjeq; rw [hfw] at heq; exact disjoint_left.mp hdj (heq ▸ hzmaxR) hwM
          exact (hd0 zmax hzmaxR).2.2 (d₀ z - j) hpos2 hlt_zmax w hwM w2
        · exact mem_union_right _ hm
      have hwk := walk_of_path_fun hno_zmax (fun j hj => (hfstep j hj).2) 0 (d₀ z) (Nat.zero_le _) le_rfl
      rw [hf0, hfw, Nat.sub_zero] at hwk
      exact ⟨w, hwM, hwk⟩
    have hsub_RM : R' ∪ M ⊆ R₀ ∪ M := union_subset_union_left (erase_subset _ _)
    have hih := ih R' hR'card hR'dj
      (fun z hz => by obtain ⟨w, hwM, wk⟩ := hwk_R' z hz; exact ⟨d₀ z, (hd0 z (mem_of_mem_erase hz)).1, w, hwM, wk⟩)
      d₀
      (fun z hz => ⟨(hd0 z (mem_of_mem_erase hz)).1, hwk_R' z hz,
        fun l hl1 hlt w hwM wk => (hd0 z (mem_of_mem_erase hz)).2.2 l hl1 hlt w hwM (wk.mono hsub_RM)⟩)
    refine ⟨fun z hz => (hzmax_ge z hz).trans hmax_le, ?_⟩
    rw [← add_sum_erase _ _ hzmaxR]
    have hih2 := hih.2
    dsimp only [R'] at hih2
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

/-- **Exact Type-1 Per-Vertex Pullback Gap Bound (`2 / (r - 1) - max 0 (L - 2) / Z(v)`):**
For `Z(v) ≤ b * (r + 5)` (`1 ≤ b`, `2 * b < r`, `0 ≤ gapN`) and `2 * b - gapN ≤ Lval - 2`:
  `2 / (r - 1) - max 0 (Lval - 2) / Z(v) ≤ (gapN + 6) / (b * (r - 1))`. -/
theorem type1_pullback_gap_le {bR rR Zv Lval gapN : ℝ}
    (hb : 1 ≤ bR) (hr : 2 * bR < rR) (hZpos : 0 < Zv) (hZhi : Zv ≤ bR * (rR + 5))
    (hgap0 : 0 ≤ gapN) (hL : 2 * bR - gapN ≤ Lval) :
    2 / (rR - 1) - max 0 Lval / Zv ≤ (gapN + 6) / (bR * (rR - 1)) := by
  have hr1_pos : 0 < rR - 1 := by linarith
  have hb_ne : bR ≠ 0 := by linarith
  have h1 : 2 * bR - gapN ≤ max 0 Lval := hL.trans (le_max_right 0 Lval)
  have h2 : (2 * bR - gapN) / (bR * (rR + 5)) ≤ max 0 Lval / Zv := by
    by_cases hnn : 0 ≤ 2 * bR - gapN
    · exact (div_le_div_of_nonneg_left hnn hZpos hZhi).trans
        (div_le_div_of_nonneg_right h1 hZpos.le)
    · have hneg : (2 * bR - gapN) / (bR * (rR + 5)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) (mul_nonneg (by linarith) (by linarith))
      exact hneg.trans (div_nonneg (le_max_left 0 Lval) hZpos.le)
  have h3 : 2 / (rR - 1) - (2 * bR - gapN) / (bR * (rR + 5)) ≤ (gapN + 6) / (bR * (rR - 1)) := by
    have hr5_pos : 0 < rR + 5 := by linarith
    have hdiff : (gapN + 6) / (bR * (rR - 1)) - (2 / (rR - 1) - (2 * bR - gapN) / (bR * (rR + 5))) =
        (6 * (rR - 2 * bR) + 6 * gapN + 30) / (bR * (rR - 1) * (rR + 5)) := by
      field_simp [hb_ne, hr1_pos.ne', hr5_pos.ne']; ring
    have hden : 0 < bR * (rR - 1) * (rR + 5) := by positivity
    have hnum : 0 ≤ 6 * (rR - 2 * bR) + 6 * gapN + 30 := by linarith
    have hpos := div_nonneg hnum hden.le
    linarith only [hdiff, hpos]
  linarith only [h2, h3]

/-! ### 4b. Exact `ε = 2 / (r - 1)` Tilt Primitives, Baselines, & Geometric Type-1 Bounds -/

private theorem pbj_coneTiltWeight_ge_one {r : ℕ} {F_full : Finset ℕ} (w : ℕ) :
    1 ≤ coneTiltWeight r F_full w := by
  dsimp only [coneTiltWeight]
  split_ifs
  · have h0 : (0 : ℝ) ≤ 2 / (r : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg r)
    linarith
  · exact le_rfl

private theorem pbj_coneTiltWeight_pos {r : ℕ} {F_full : Finset ℕ} (w : ℕ) :
    0 < coneTiltWeight r F_full w := by
  have := pbj_coneTiltWeight_ge_one (r := r) (F_full := F_full) w
  linarith

private theorem pbj_coneTilt_Z_eq {D : CH.Digraph} {V F_full : Finset ℕ} {r b₁ v : ℕ} :
    ∑ u ∈ puncture D V v b₁, coneTiltWeight r F_full u =
      ((puncture D V v b₁).card : ℝ) +
        (2 / (r : ℝ)) * ((puncture D V v b₁ ∩ F_full).card : ℝ) := by
  classical
  dsimp only [coneTiltWeight]
  have hsplit : ∀ u ∈ puncture D V v b₁,
      (if u ∈ F_full then (1 : ℝ) + 2 / (r : ℝ) else 1) =
        (1 : ℝ) + (if u ∈ F_full then 2 / (r : ℝ) else 0) := fun _ _ => by
    split_ifs <;> ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
      ← sum_filter, sum_const, nsmul_eq_mul]
  have hflt : (puncture D V v b₁).filter (fun u => u ∈ F_full) = puncture D V v b₁ ∩ F_full := by
    ext u; simp [mem_filter, mem_inter]
  rw [hflt]; ring

private theorem pbj_sum_mul_ite_mem {V S : Finset ℕ} {μ : ℕ → ℝ} {c : ℝ} (hSV : S ⊆ V) :
    ∑ v ∈ V, μ v * (if v ∈ S then c else 0) = c * ∑ w ∈ S, μ w := by
  classical
  have h1 : ∀ v ∈ V, μ v * (if v ∈ S then c else 0) = if v ∈ S then c * μ v else 0 :=
    fun _ _ => by split_ifs <;> ring
  have hflt : V.filter (fun v => v ∈ S) = S := by
    ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hSV hv
  rw [sum_congr rfl h1, ← sum_filter, hflt, ← mul_sum]

private theorem pbj_exists_tilted_stationary {D : CH.Digraph} {V : Finset ℕ} {b₁ : ℕ} {ψ : ℕ → ℝ}
    (ne : V.Nonempty)
    (hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card)
    (hψpos : ∀ w ∈ V, 0 < ψ w) :
    ∃ μ : ℕ → ℝ, IsTiltedStationary D V b₁ ψ μ := by
  classical
  let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
  have hZpos : ∀ v ∈ V, 0 < Z v := fun v hv => by
    obtain ⟨u0, hu0⟩ := card_pos.mp (hppos v hv)
    exact sum_pos' (fun u hu => (hψpos u (puncture_sub hv hu)).le)
      ⟨u0, hu0, hψpos u0 (puncture_sub hv hu0)⟩
  let K : ℕ → ℕ → ℝ := fun v w => if w ∈ puncture D V v b₁ then ψ w / Z v else 0
  have hKnn : ∀ v ∈ V, ∀ w ∈ V, 0 ≤ K v w := fun v hv w hw => by
    dsimp only [K]; split_ifs
    · exact div_nonneg (hψpos w hw).le (hZpos v hv).le
    · exact le_rfl
  have hKsum : ∀ v ∈ V, ∑ w ∈ V, K v w = 1 := by
    intro v hv
    dsimp only [K]; rw [← sum_filter]
    have hflt : V.filter (fun w => w ∈ puncture D V v b₁) = puncture D V v b₁ := by
      ext w; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
    rw [hflt, ← sum_div]; exact div_self (hZpos v hv).ne'
  obtain ⟨μ, hnn, hsum, hstat⟩ := exists_markov_stationary ne hKnn hKsum
  exact ⟨μ, hnn, hsum, hstat⟩

private theorem pbj_low_pLinC_70 {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ}
    (hΔ2 : 2 ≤ Δ) (hΔq : Δ ≤ q) (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ) :
    ∀ v ∈ V, ∀ s, s ≤ q / 2 → pLinC (q + Δ) 1 s ≤ (puncture D V v s).card := by
  have hraw := subdiag_pLin_collar_floor_70 (by omega) (by omega) hwedge free reg
  intro v hv s hs
  cases s with
  | zero => simp [pLinC_zero]
  | succ s' =>
    have h := hraw (s' + 1) (by omega) (by omega) v hv
    unfold pLinC; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact h

/-- **Odd-`q` Non-Fan Baseline with `d₁` Credit (`-1 / 4 + d₁ < L₀(v)`, `ε = 2 / (r - 1)`):**
Holds uniformly across ALL `7 ≤ bR`, `2 * bR + 4 ≤ rR`, `0 ≤ c1R ≤ bR - 1`, `0 ≤ d1R ≤ 1`,
including `b - 1` consecutive drop-bases of size `r - 1`! -/
theorem odd_nonfan_base_r1_gt {bR rR c1R d1R : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 4 ≤ rR)
    (hc1_0 : 0 ≤ c1R) (hc1_le : c1R ≤ bR - 1) (hd1_0 : 0 ≤ d1R) (hd1_1 : d1R ≤ 1) :
    (-1 : ℝ) / 4 + d1R < -(c1R + d1R) +
      (bR * rR) * Real.log ((bR * rR + c1R + 2 * d1R) / (bR * rR)) := by
  set M₁R := bR * rR
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
  set X : ℝ := c1R + 2 * d1R
  have hX0 : 0 ≤ X := by dsimp only [X]; linarith
  have hX_le : X ≤ bR + 1 := by dsimp only [X]; linarith
  set y : ℝ := X / M₁R
  have hy0 : 0 ≤ y := div_nonneg hX0 hM1_pos.le
  have hpade := log_one_add_ge_pade_delta hy0
  have h1y : 1 + y = (M₁R + X) / M₁R := by dsimp only [y]; field_simp [hM1_pos.ne']
  rw [h1y] at hpade
  have hden_pos : 0 < 2 * M₁R + X := by linarith
  have hpade_eq : M₁R * (2 * y / (2 + y)) = 2 * M₁R * X / (2 * M₁R + X) := by
    dsimp only [y]; field_simp [hM1_pos.ne', hden_pos.ne']
  have hnum_pos : 0 < 2 * M₁R - 4 * X ^ 2 + X := by
    have hM1_lo : 2 * bR ^ 2 + 4 * bR ≤ M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
    by_cases hXb : X ≤ bR
    · have hXsq : X ^ 2 ≤ bR ^ 2 := by nlinarith only [hX0, hXb]
      nlinarith only [hb, hX0, hXsq, hM1_lo]
    · have hXsq : X ^ 2 ≤ (bR + 1) ^ 2 := by nlinarith only [hX0, hX_le]
      nlinarith only [hb, hXb, hXsq, hM1_lo]
  have hstrict : (-1 : ℝ) / 4 + d1R < -(c1R + d1R) + 2 * M₁R * X / (2 * M₁R + X) := by
    have hdiff : -(c1R + d1R) + 2 * M₁R * X / (2 * M₁R + X) - (-1 / 4 + d1R) =
        (2 * M₁R - 4 * X ^ 2 + X) / (4 * (2 * M₁R + X)) := by
      dsimp only [X]; field_simp [hden_pos.ne']; ring
    have hpos : 0 < (2 * M₁R - 4 * X ^ 2 + X) / (4 * (2 * M₁R + X)) := div_pos hnum_pos (by linarith)
    linarith only [hdiff, hpos]
  have hmul := mul_le_mul_of_nonneg_left hpade hM1_pos.le
  dsimp only [X] at hmul hpade_eq hstrict
  have harg : M₁R + (c1R + 2 * d1R) = M₁R + c1R + 2 * d1R := by ring
  rw [harg] at hmul
  linarith only [hmul, hpade_eq, hstrict]

/-- **Unified `F_full` Baseline (`ε = 2 / (r - 1)`, Consecutive Drops `|L_j| = r - 1`):**
Single 10-line `log_ge_half_sub_inv` proof covering BOTH odd `q` (`-1 + d₁ ≤ L₀(w)`) and even `q`
(`-2 + 2 * δ_b ≤ L₀(w)`) with ZERO upper constraint on `r / b`! -/
theorem fan_base_r1_ge {bR rR cR dR : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 3 ≤ rR)
    (hc0 : 0 ≤ cR) (hc_le : cR ≤ bR - 1) (hd0 : 0 ≤ dR) (hd1 : dR ≤ 1) :
    let M₁R : ℝ := bR * rR
    let eps : ℝ := 2 / (rR - 1)
    let Zw : ℝ := M₁R + (bR - 1 - cR) + eps * (bR + (rR - 1) * (cR + dR))
    0 ≤ (bR + 1 - cR - 2 * dR) + M₁R * (Real.log (Zw / M₁R) - Real.log (1 + eps)) := by
  intro M₁R eps Zw
  have hr_pos : 0 < rR := by linarith
  have hr1_pos : 0 < rR - 1 := by linarith
  have hM1_pos : 0 < M₁R := by dsimp only [M₁R]; positivity
  have heps_pos : 0 < eps := div_pos (by norm_num) hr1_pos
  have h1eps_pos : 0 < 1 + eps := by linarith
  set P : ℝ := M₁R * (1 + eps)
  set u : ℝ := bR + 1 - cR - 2 * dR
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu_le : u ≤ bR + 1 := by dsimp only [u]; linarith
  have hP_pos : 0 < P := mul_pos hM1_pos h1eps_pos
  have hZw_eq : Zw = P - u := by
    dsimp only [Zw, P, M₁R, eps, u]; field_simp [hr1_pos.ne']; ring
  have hZw_pos : 0 < Zw := by
    rw [hZw_eq]
    have hM1_lo : 2 * bR ^ 2 + 3 * bR ≤ M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
    have hM1_le_P : M₁R ≤ P := by dsimp only [P]; nlinarith only [hM1_pos, heps_pos]
    nlinarith only [hb, hu_le, hM1_lo, hM1_le_P]
  have hx0 : 0 < Zw / P := div_pos hZw_pos hP_pos
  have hx1 : Zw / P ≤ 1 := (div_le_one hP_pos).mpr (by rw [hZw_eq]; linarith)
  have hlog_eq : Real.log (Zw / M₁R) - Real.log (1 + eps) = Real.log (Zw / P) := by
    rw [← Real.log_div (div_pos hZw_pos hM1_pos).ne' h1eps_pos.ne']
    congr 1; dsimp only [P]; field_simp [hM1_pos.ne', h1eps_pos.ne']
  have hhalf := log_ge_half_sub_inv hx0 hx1
  have hhalf_eq : ((Zw / P) ^ 2 - 1) / (2 * (Zw / P)) = (Zw ^ 2 - P ^ 2) / (2 * Zw * P) := by
    field_simp [hZw_pos.ne', hP_pos.ne']
  rw [hhalf_eq] at hhalf
  have hfac : 2 * Zw * P - M₁R * (2 * P - u) = (M₁R / (rR - 1)) * (4 * P - u * (rR + 3)) := by
    rw [hZw_eq]; dsimp only [P, eps]; field_simp [hr1_pos.ne']; ring
  have hfac_nn : 0 ≤ 2 * Zw * P - M₁R * (2 * P - u) := by
    rw [hfac]
    have hM1_le_P : M₁R ≤ P := by dsimp only [P]; nlinarith only [hM1_pos, heps_pos]
    have h4P_ge : u * (rR + 3) ≤ 4 * P := by
      have h1 : u * (rR + 3) ≤ (bR + 1) * (rR + 3) := mul_le_mul_of_nonneg_right hu_le (by linarith)
      have h2 : (bR + 1) * (rR + 3) ≤ 4 * M₁R := by dsimp only [M₁R]; nlinarith only [hb, hr_lo]
      linarith only [h1, h2, hM1_le_P]
    exact mul_nonneg (div_nonneg hM1_pos.le hr1_pos.le) (by linarith)
  have hcore : 0 ≤ u + M₁R * ((Zw ^ 2 - P ^ 2) / (2 * Zw * P)) := by
    have hdiff : u + M₁R * ((Zw ^ 2 - P ^ 2) / (2 * Zw * P)) =
        u * (2 * Zw * P - M₁R * (2 * P - u)) / (2 * Zw * P) := by
      field_simp [hZw_pos.ne', hP_pos.ne']; rw [hZw_eq]; ring
    rw [hdiff]
    exact div_nonneg (mul_nonneg hu0 hfac_nn) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hhalf hM1_pos.le
  rw [hlog_eq]
  linarith only [hmul, hcore]

theorem odd_fan_base_r1_ge {bR rR c1R d1R : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 3 ≤ rR)
    (hc1_0 : 0 ≤ c1R) (hc1_le : c1R ≤ bR - 1) (hd1_0 : 0 ≤ d1R) (hd1_1 : d1R ≤ 1) :
    let M₁R : ℝ := bR * rR
    let eps : ℝ := 2 / (rR - 1)
    let Zw : ℝ := M₁R + (bR - 1 - c1R) + eps * (bR + (rR - 1) * (c1R + d1R))
    (-1 : ℝ) + d1R ≤ (bR - (c1R + d1R)) + M₁R * (Real.log (Zw / M₁R) - Real.log (1 + eps)) := by
  have h := fan_base_r1_ge hb hr_lo hc1_0 hc1_le hd1_0 hd1_1
  dsimp only at h ⊢; linarith only [h]

theorem even_fan_base_r1_ge {bR rR cR dbR : ℝ}
    (hb : 7 ≤ bR) (hr_lo : 2 * bR + 3 ≤ rR)
    (hc0 : 0 ≤ cR) (hc_le : cR ≤ bR - 1) (hdb0 : 0 ≤ dbR) (hdb1 : dbR ≤ 1) :
    let M₁R : ℝ := bR * rR
    let eps : ℝ := 2 / (rR - 1)
    let Zw : ℝ := M₁R + (bR - 1 - cR) + eps * (bR + (rR - 1) * (cR + dbR))
    (-2 : ℝ) + 2 * dbR ≤ (bR - 1 - cR) + M₁R * (Real.log (Zw / M₁R) - Real.log (1 + eps)) := by
  have h := fan_base_r1_ge hb hr_lo hc0 hc_le hdb0 hdb1
  dsimp only at h ⊢; linarith only [h]

/-- Canonical `ε = 2 / (r - 1)` tilted discrepancy functional `L_ψ(v)` for general `(b₁, b₂)`. -/
noncomputable def pbjLpsi (D : CH.Digraph) (V : Finset ℕ) (q Δ b₁ b₂ : ℕ) (v : ℕ) : ℝ :=
  let r := q + Δ
  let ψ := coneTiltWeight (r - 1) (parabolicFanN D V q Δ)
  let Z := ∑ u ∈ puncture D V v b₁, ψ u
  let M₁R : ℝ := ((r * b₁ : ℕ) : ℝ)
  let M₂R : ℝ := ((r * b₂ : ℕ) : ℝ)
  (((puncture D V v b₂).card : ℝ) - M₂R) + M₁R * (Real.log (Z / M₁R) - Real.log (ψ v))

/-- Continuous non-negative redistribution function `g(z) := (L_ψ(z) - 2)_+ · 1_{V \ F_full}(z)`.
Leaving a buffer of `+2` guarantees `L_ψ(z) - g(z) ≥ 2` whenever `g(z) > 0`, preserving full
`d₁ / 2 * δ_b` credits on clean non-fan vertices! -/
noncomputable def pbjRedistG (D : CH.Digraph) (V : Finset ℕ) (q Δ b₁ b₂ : ℕ) (z : ℕ) : ℝ := by
  classical exact if z ∈ parabolicFanN D V q Δ then 0 else max 0 (pbjLpsi D V q Δ b₁ b₂ z - 2)

private theorem pbjRedistG_nonneg (D : CH.Digraph) (V : Finset ℕ) (q Δ b₁ b₂ z : ℕ) :
    0 ≤ pbjRedistG D V q Δ b₁ b₂ z := by
  classical dsimp only [pbjRedistG]; split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

open Classical in
private theorem layer_Icc_card_eq_sub_drops {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift a b : ℕ}
    {L : ℕ → Finset ℕ}
    (hr1 : 1 ≤ q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hbb : b ≤ b₁ + 1) :
    let c_drop := ((Icc (a - 1) (b - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card
    ((Icc a b).biUnion L).card = (b - a + 1) * (q + Δ) - c_drop ∧ c_drop ≤ b - a + 1 := by
  classical
  intro c_drop
  have hdj : Set.PairwiseDisjoint (Icc a b : Set ℕ) L := fun i hi j hj hne =>
    hC.disj i j (by have := (mem_Icc.mp hi).1; omega) (by have := (mem_Icc.mp hi).2; omega)
      (by have := (mem_Icc.mp hj).1; omega) (by have := (mem_Icc.mp hj).2; omega) hne
  rw [card_biUnion hdj]
  have hpt : ∀ i ∈ Icc a b, (L i).card +
      (if HasMinFanDelta D V q Δ (L (i - 1)) (L i) then 1 else 0) = q + Δ := by
    intro i hi
    obtain ⟨hia, hib⟩ := mem_Icc.mp hi
    have hd := hC.hDrop (i - 1) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at hd
    by_cases hf : HasMinFanDelta D V q Δ (L (i - 1)) (L i)
    · rw [ite_eq_left hf, hd.1 hf]; omega
    · rw [ite_eq_right hf, hd.2 hf]; omega
  have hsum := sum_congr rfl hpt
  rw [sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul] at hsum
  have hbij : ∑ i ∈ Icc a b, (if HasMinFanDelta D V q Δ (L (i - 1)) (L i) then 1 else 0) = c_drop := by
    have h1 : ∑ i ∈ Icc a b, (if HasMinFanDelta D V q Δ (L (i - 1)) (L i) then 1 else 0) =
        ∑ j ∈ Icc (a - 1) (b - 1), (if HasMinFanDelta D V q Δ (L j) (L (j + 1)) then 1 else 0) :=
      sum_bij (fun i _ => i - 1)
        (fun i hi => mem_Icc.mpr (by have := mem_Icc.mp hi; omega))
        (fun i1 h1 i2 h2 h => by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega)
        (fun j hj => ⟨j + 1, mem_Icc.mpr (by have := mem_Icc.mp hj; omega), by omega⟩)
        (fun i hi => by have := (mem_Icc.mp hi).1; rw [show i - 1 + 1 = i by omega])
    rw [h1, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hc_le : c_drop ≤ b - a + 1 := by
    dsimp only [c_drop]
    calc _ ≤ (Icc (a - 1) (b - 1)).card := card_le_card (filter_subset _ _)
      _ = b - a + 1 := by rw [Nat.card_Icc]; omega
  rw [hbij] at hsum
  have hIcc_eq : b + 1 - a = b - a + 1 := by omega
  rw [hIcc_eq] at hsum
  exact ⟨by omega, hc_le⟩

open Classical in
private theorem layer_biUnion_fan_card_ge {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ}
    {L : ℕ → Finset ℕ} {s : ℕ}
    (hdisj : ∀ i j, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ s → i ≠ j → Disjoint (L i) (L j))
    (a b : ℕ) (ha1 : 1 ≤ a) (hba : b ≤ s) :
    let F := (Icc a b).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))
    (q + 1) * F.card ≤ ((Icc a b).biUnion L ∩ parabolicFanN D V q Δ).card := by
  classical
  intro F
  have hsub : F.biUnion (fun i => L i ∩ parabolicFanN D V q Δ) ⊆
      (Icc a b).biUnion L ∩ parabolicFanN D V q Δ := by
    intro x hx
    obtain ⟨i, hiF, hxi⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, (mem_filter.mp hiF).1, (mem_inter.mp hxi).1⟩,
      (mem_inter.mp hxi).2⟩
  have hdj : Set.PairwiseDisjoint (F : Set ℕ) (fun i => L i ∩ parabolicFanN D V q Δ) :=
    fun i hi j hj hne =>
      (hdisj i j (by have := (mem_Icc.mp (mem_filter.mp hi).1).1; omega)
        (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
        (by have := (mem_Icc.mp (mem_filter.mp hj).1).1; omega)
        (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
        inter_subset_left inter_subset_left
  calc (q + 1) * F.card
      = ∑ _i ∈ F, (q + 1) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ i ∈ F, (L i ∩ parabolicFanN D V q Δ).card := sum_le_sum fun i hi => by
        obtain ⟨N', hN'L, hN'fan⟩ := (mem_filter.mp hi).2
        have hN'sub : N' ⊆ L i ∩ parabolicFanN D V q Δ := fun w hw =>
          mem_inter.mpr ⟨hN'L hw, mem_parabolicFanN hN'fan hw⟩
        exact hN'fan.2.2.2.1.trans (card_le_card hN'sub)
    _ = (F.biUnion (fun i => L i ∩ parabolicFanN D V q Δ)).card := (card_biUnion hdj).symm
    _ ≤ ((Icc a b).biUnion L ∩ parabolicFanN D V q Δ).card := card_le_card hsub

set_option maxHeartbeats 1200000 in
/-- **Theorem 3.2'(2a) — Geometric 3-Piece Disjoint Ball + Padé Bound for Type-1 Non-`y*` Vertices:**
For EVERY `z* ∈ (R_{j_t} ∩ B_{j_t}) \ F_full` (`z* ≠ y_{j_t}*`) reaching `m₀ ∈ M_t` in `k` steps
with `k + (2 * (M_t.card - (q + 1)) + 1) + (j_c - j_t) ≤ b₁`, proves
  `2 * (b₁ : ℝ) - 2 * (k : ℝ) - (Δ : ℝ) - 2 ≤ pbjLpsi D V q Δ b₁ b₂ z*`
uniformly for BOTH odd `q` (`b₂ = b₁ + 1`) AND even `q` (`b₂ = b₁`)! -/
theorem pbj_type1_z_Lpsi_ge {D : CH.Digraph} {V M_t M_c : Finset ℕ}
    {q Δ b₁ b₂ shift j_t j_c zStar m₀ k : ℕ}
    {L B : ℕ → Finset ℕ}
    (hq65 : 65 ≤ q) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q) (h6Δ : 6 * Δ ≤ q)
    (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (hb1 : b₁ = q / 2) (hb2 : b₂ = q - b₁)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (hjt1 : 1 ≤ j_t) (hjt_lt : j_t < j_c) (hjc_le : j_c ≤ b₁ - (Δ + 1) / 2)
    (hInvs : ∀ i, 1 ≤ i → i ≤ j_c → LayerBackInv D V q Δ L i)
    (hMt_sub : M_t ⊆ L j_t) (hMt_fan : IsMinFanDelta D V q Δ M_t (L (j_t + 1)))
    (hMc_sub : M_c ⊆ L j_c) (hMc_fan : IsMinFanDelta D V q Δ M_c (L (j_c + 1)))
    (hB_sub : ∀ i, j_t ≤ i → i ≤ j_c → B i ⊆ L i)
    (hB_jc : B j_c = M_c.filter (fun w => (outN D M_c w).card = 1))
    (hY_le : ∀ i, j_t ≤ i → i ≤ j_c → (L i \ B i).card ≤ 2 * Δ - 1)
    (hB_step : ∀ i, j_t ≤ i → i < j_c → ∀ u ∈ B i, (outN D V u ∩ B (i + 1)).Nonempty)
    (hzL : zStar ∈ L j_t) (hzNotM : zStar ∉ M_t) (hzB : zStar ∈ B j_t)
    (hzNotF : zStar ∉ parabolicFanN D V q Δ)
    (hm0 : m₀ ∈ M_t) (hk1 : 1 ≤ k) (hkΔ : k ≤ Δ - 1)
    (hwk_zm : Walk D V zStar m₀ k)
    (hreach_b1 : k + (2 * (M_t.card - (q + 1)) + 1) + (j_c - j_t) ≤ b₁) :
    2 * (b₁ : ℝ) - 2 * (k : ℝ) - (Δ : ℝ) - 2 ≤ pbjLpsi D V q Δ b₁ b₂ zStar := by
  classical
  set r := q + Δ
  set F_full := parabolicFanN D V q Δ
  have hlow := pbj_low_pLinC_70 (by omega) (by omega) hwedge free reg
  have hb1_32 : 32 ≤ b₁ := by omega
  have hb12 : b₁ ≤ b₂ ∧ b₂ ≤ b₁ + 1 := by omega
  have hzV : zStar ∈ V := hC.sub j_t hjt1 (by omega) hzL
  -- Helper: any `u ∈ B i` (`j_t ≤ i ≤ j_c`) reaches `B j_c = V₁(M_c)` in `j_c - i` steps!
  have hB_to_jc : ∀ d i, j_t ≤ i → i + d = j_c → ∀ u ∈ B i,
      ∃ x ∈ B j_c, Walk D V u x d := by
    intro d
    induction d with
    | zero =>
      intro i _ hEq u hu
      have hi : i = j_c := by omega
      subst hi; exact ⟨u, hu, .refl u⟩
    | succ d ih =>
      intro i hi hEq u hu
      obtain ⟨w, hw⟩ := hB_step i hi (by omega) u hu
      obtain ⟨hwout, hwB⟩ := mem_inter.mp hw
      obtain ⟨x, hx, wk⟩ := ih (i + 1) (by omega) (by omega) w hwB
      exact ⟨x, hx, .step (mem_outN.mp hwout).1 (mem_outN.mp hwout).2 wk⟩
  -- Helper: every `x ∈ B j_c = V₁(M_c)` is complete to `L (j_c + 1)`!
  have hBjc_comp : ∀ x ∈ B j_c, L (j_c + 1) ⊆ outN D V x := fun x hx => by
    rw [hB_jc] at hx
    exact minFanDelta_V1_complete_T hMc_fan reg (mem_filter.mp hx).1 (mem_filter.mp hx).2
  -- Helper: `B (j_t + 1)` is nonempty (since `|L (j_t + 1)| = r - 1 > 2 * Δ - 1 ≥ |Y (j_t + 1)|`)!
  have hBjt1_ne : (B (j_t + 1)).Nonempty := by
    apply card_pos.mp
    have hL1 : (L (j_t + 1)).card = r - 1 := hMt_fan.2.2.2.2.2.1
    have hsdiff := card_sdiff_add_card_eq_card (hB_sub (j_t + 1) (by omega) (by omega))
    have hY := hY_le (j_t + 1) (by omega) (by omega)
    omega
  -- Helper: every `w ∈ M_t` reaches `B j_c` in `≤ (2 * Δ - 1) + (j_c - j_t)` steps!
  have hMt_to_Bjc : ∀ w ∈ M_t, ∃ x ∈ B j_c, ∃ m ≤ 2 * Δ - 1 + (j_c - j_t), Walk D V w x m := by
    intro w hw
    obtain ⟨v₁, hv₁M, hd1, d₁, hd₁_le, wk1⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMt_fan hw
    obtain ⟨b1v, hb1v⟩ := hBjt1_ne
    have hb1vL : b1v ∈ L (j_t + 1) := hB_sub (j_t + 1) (by omega) (by omega) hb1v
    have hv₁b : D v₁ b1v = true := (mem_outN.mp (minFanDelta_V1_complete_T hMt_fan reg hv₁M hd1 hb1vL)).2
    obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - (j_t + 1)) (j_t + 1) (by omega) (by omega) b1v hb1v
    have hMle := hMt_fan.2.2.2.2.1
    exact ⟨x, hx, d₁ + 1 + (j_c - (j_t + 1)), by omega,
      ((wk1.mono hMt_fan.1).snoc (hC.sub (j_t + 1) (by omega) (by omega) hb1vL) hv₁b).append wk2⟩
  -- Helper: every `y ∈ L i` (`j_t + 1 ≤ i < j_c`) reaches `B j_c` in `≤ (2 * Δ + 2) + (j_c - i)` steps!
  have hLi_to_Bjc : ∀ i, j_t + 1 ≤ i → i < j_c → ∀ y ∈ L i,
      ∃ x ∈ B j_c, ∃ m ≤ 2 * Δ + 2 + (j_c - i), Walk D V y x m := by
    intro i hi1 hijc y hyL
    by_cases hyB : y ∈ B i
    · obtain ⟨x, hx, wk⟩ := hB_to_jc (j_c - i) i (by omega) (by omega) y hyB
      exact ⟨x, hx, j_c - i, by omega, wk⟩
    · obtain ⟨yOpt, hySpec, hT0_clean, hT0_ystar⟩ := hInvs i (by omega) (by omega)
      by_cases hyIs : yOpt = some y
      · obtain ⟨_, _, _, hbi⟩ := hT0_ystar y hyIs
        -- Since `|L i \ {y}| = r - 1 > 2 * Δ - 1 ≥ |L i \ B i|`, `B i \ {y}` is nonempty!
        have hBne : ((B i).erase y).Nonempty := by
          apply card_pos.mp
          have hsdiff := card_sdiff_add_card_eq_card (hB_sub i (by omega) (by omega))
          have hY := hY_le i (by omega) (by omega)
          have hLi := (hySpec y hyIs).2
          have her : (B i).card - 1 ≤ ((B i).erase y).card := pred_card_le_card_erase
          omega
        obtain ⟨b', hb'⟩ := hBne
        obtain ⟨m1, hm1_le, wk1⟩ := layerBackInv_ystar_reaches_T0 (by omega) hbi
          (hB_sub i (by omega) (by omega) (mem_of_mem_erase hb')) (mem_erase.mp hb').1
        have hsubV : L (i - 1) ∪ L i ⊆ V :=
          union_subset (hC.sub (i - 1) (by omega) (by omega)) (hC.sub i (by omega) (by omega))
        obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - i) i (by omega) (by omega) b' (mem_of_mem_erase hb')
        exact ⟨x, hx, m1 + (j_c - i), by omega, (wk1.mono hsubV).append wk2⟩
      · -- `y ∈ (L i \ B i) ∩ T₀(i)` sends `0` arcs to `U_i`, so `outN D V y ⊆ B i ∪ Y i ∪ Y (i + 1)`!
        have hnotY : ∀ y', yOpt = some y' → y ≠ y' := fun y' hy' heq => hyIs (by rw [hy', heq])
        obtain ⟨hnoBack, _⟩ := hT0_clean y hyL hnotY
        have hex_b : (outN D V y ∩ (B i ∪ B (i + 1))).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : outN D V y ⊆ (L i \ B i) ∪ (L (i + 1) \ B (i + 1)) := by
            intro w hw
            have hst := hC.stepL i (by omega) (by omega) y hyL hw
            obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hst
            obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
            by_cases hjb : j ≤ i - 1
            · exact (disjoint_left.mp hnoBack hw
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, hwj⟩)).elim
            · by_cases hjeq : j = i
              · have hwNotB : w ∉ B i := fun hm => by
                  have : w ∈ outN D V y ∩ (B i ∪ B (i + 1)) := mem_inter.mpr ⟨hw, mem_union_left _ hm⟩
                  rw [hemp] at this; exact notMem_empty w this
                exact mem_union_left _ (mem_sdiff.mpr ⟨hjeq ▸ hwj, hwNotB⟩)
              · have hji1 : j = i + 1 := by omega
                have hwNotB : w ∉ B (i + 1) := fun hm => by
                  have : w ∈ outN D V y ∩ (B i ∪ B (i + 1)) := mem_inter.mpr ⟨hw, mem_union_right _ hm⟩
                  rw [hemp] at this; exact notMem_empty w this
                exact mem_union_right _ (mem_sdiff.mpr ⟨hji1 ▸ hwj, hwNotB⟩)
          have hc := (reg y (hC.sub i (by omega) (by omega) hyL)).ge.trans
            ((card_le_card hsub).trans (card_union_le _ _))
          have hY1 := hY_le i (by omega) (by omega)
          have hY2 := hY_le (i + 1) (by omega) (by omega)
          omega
        obtain ⟨b', hb'⟩ := hex_b
        obtain ⟨hb'out, hb'B⟩ := mem_inter.mp hb'
        rcases mem_union.mp hb'B with hb'i | hb'i1
        · obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - i) i (by omega) (by omega) b' hb'i
          exact ⟨x, hx, 1 + (j_c - i), by omega, by
            have := Walk.step (mem_outN.mp hb'out).1 (mem_outN.mp hb'out).2 wk2
            rwa [Nat.add_comm] at this⟩
        · obtain ⟨x, hx, wk2⟩ := hB_to_jc (j_c - (i + 1)) (i + 1) (by omega) (by omega) b' hb'i1
          exact ⟨x, hx, 1 + (j_c - (i + 1)), by omega, by
            have := Walk.step (mem_outN.mp hb'out).1 (mem_outN.mp hb'out).2 wk2
            rwa [Nat.add_comm] at this⟩
  -- Helper: every `y ∈ L j_c` reaches `B j_c = V₁(M_c)` in `≤ 3 * Δ` steps!
  have hLjc_to_Bjc : ∀ y ∈ L j_c, ∃ x ∈ B j_c, ∃ m ≤ 3 * Δ, Walk D V y x m := by
    intro y hyL
    by_cases hyM : y ∈ M_c
    · obtain ⟨v₁, hv₁M, hd1, d₁, hd₁_le, wk1⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMc_fan hyM
      have hMle := hMc_fan.2.2.2.2.1
      exact ⟨v₁, by rw [hB_jc]; exact mem_filter.mpr ⟨hv₁M, hd1⟩, d₁, by omega, wk1.mono hMc_fan.1⟩
    · obtain ⟨yOpt, _, hT0_clean, hT0_ystar⟩ := hInvs j_c (by omega) le_rfl
      by_cases hyIs : yOpt = some y
      · obtain ⟨_, _, _, hbi⟩ := hT0_ystar y hyIs
        -- `y` has back-arc to `L (j_c - 1)`, so `y ∉ M_c`, hence `B j_c = V₁(M_c) ⊆ (L j_c).erase y`!
        obtain ⟨hV1ge, _, _⟩ := minFanDelta_V1_card_ge (by omega) free hMc_fan
        have hMle := hMc_fan.2.2.2.2.1
        obtain ⟨v₁, hv₁⟩ := card_pos.mp (by rw [hB_jc]; omega : 0 < (B j_c).card)
        have hv₁M : v₁ ∈ M_c := (mem_filter.mp (hB_jc ▸ hv₁)).1
        have hv₁ne : v₁ ≠ y := fun h => hyM (h ▸ hv₁M)
        obtain ⟨m1, hm1_le, wk1⟩ := layerBackInv_ystar_reaches_T0 (by omega) hbi (hMc_sub hv₁M) hv₁ne
        have hsubV : L (j_c - 1) ∪ L j_c ⊆ V :=
          union_subset (hC.sub (j_c - 1) (by omega) (by omega)) (hC.sub j_c (by omega) (by omega))
        exact ⟨v₁, hv₁, m1, by omega, wk1.mono hsubV⟩
      · -- `y ∈ R₀ := (L j_c \ M_c).filter (≠ yOpt)`: acyclic of size `≤ Δ - 1`, reaches `M_c` in `≤ Δ - 1` steps!
        set R₀ := (L j_c \ M_c).filter (fun w => ∀ y', yOpt = some y' → w ≠ y')
        have hR0_le : R₀.card ≤ Δ - 1 := by
          have h1 : R₀.card ≤ (L j_c \ M_c).card := card_le_card (filter_subset _ _)
          have h2 := card_sdiff_add_card_eq_card hMc_sub
          have h3 := (clean_card_bounds hC (i := j_c) (by omega) (by omega)).1
          have h4 := hMc_fan.2.2.2.1
          omega
        have hR0_step : ∀ w ∈ R₀, (outN D (R₀ ∪ M_c) w).Nonempty := by
          intro w hw
          obtain ⟨hwSD, hwNotY⟩ := mem_filter.mp hw
          have hwL : w ∈ L j_c := (mem_sdiff.mp hwSD).1
          obtain ⟨hnoBack, hnoY⟩ := hT0_clean w hwL hwNotY
          have hsplit : outN D V w ⊆ outN D (R₀ ∪ M_c) w ∪ L (j_c + 1) := by
            intro u hu
            have hst := hC.stepL j_c (by omega) (by omega) w hwL hu
            obtain ⟨j, hj, huj⟩ := mem_biUnion.mp hst
            obtain ⟨hj1, hjj⟩ := mem_Icc.mp hj
            by_cases hjb : j ≤ j_c - 1
            · exact (disjoint_left.mp hnoBack hu
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, huj⟩)).elim
            · by_cases hjeq : j = j_c
              · have huL : u ∈ L j_c := hjeq ▸ huj
                by_cases huM : u ∈ M_c
                · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ huM, (mem_outN.mp hu).2⟩)
                · refine mem_union_left _ (mem_outN.mpr ⟨mem_union_left _
                    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huL, huM⟩, fun y' hy' => ?_⟩), (mem_outN.mp hu).2⟩)
                  intro huy'; rw [huy'] at hu; exact hnoY y' hy' (mem_outN.mp hu).2
              · have hj1eq : j = j_c + 1 := by omega
                exact mem_union_right _ (hj1eq ▸ huj)
          have hc := (reg w (hC.sub j_c (by omega) (by omega) hwL)).ge.trans
            ((card_le_card hsplit).trans (card_union_le _ _))
          have hTcard := hMc_fan.2.2.2.2.2.1
          exact card_pos.mp (by omega)
        -- Every `w ∈ R₀` reaches `M_c` inside `R₀ ∪ M_c` in `≤ Δ - 1` steps:
        have hR0_reach : ∀ w ∈ R₀, ∃ m ∈ M_c, ∃ l ≤ Δ - 1, Walk D (R₀ ∪ M_c) w m l := by
          have hbad_emp : R₀.filter (fun w => ¬ ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) w m l) = ∅ := by
            by_contra hne
            set Bad := R₀.filter (fun w => ¬ ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) w m l)
            have hBadV : Bad ⊆ V := ((filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)).trans
              (hC.sub j_c (by omega) (by omega))
            obtain ⟨s0, hs0B, hs0sink⟩ := exists_sink (free.mono_set hBadV)
              (nonempty_iff_ne_empty.mpr hne) (by have : Bad.card ≤ R₀.card := card_le_card (filter_subset _ R₀); omega)
            obtain ⟨hs0R0, hs0No⟩ := mem_filter.mp hs0B
            obtain ⟨u, hu⟩ := hR0_step s0 hs0R0
            obtain ⟨huRM, hs0u⟩ := mem_outN.mp hu
            rcases mem_union.mp huRM with huR0 | huM
            · by_cases huB : u ∈ Bad
              · exact hs0sink u huB hs0u
              · have huYes : ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) u m l := by
                  by_contra hno; exact huB (mem_filter.mpr ⟨huR0, hno⟩)
                obtain ⟨m, hmM, l, wk⟩ := huYes
                exact hs0No ⟨m, hmM, l + 1, .step (mem_union_left _ huR0) hs0u wk⟩
            · exact hs0No ⟨u, huM, 1, .step (mem_union_right _ huM) hs0u (.refl u)⟩
          intro w hw
          have hex : ∃ l, ∃ m ∈ M_c, Walk D (R₀ ∪ M_c) w m l := by
            by_contra hno
            have : w ∈ R₀.filter (fun u => ¬ ∃ m ∈ M_c, ∃ l, Walk D (R₀ ∪ M_c) u m l) :=
              mem_filter.mpr ⟨hw, fun ⟨m, hm, l, wk⟩ => hno ⟨l, m, hm, wk⟩⟩
            rw [hbad_emp] at this; exact notMem_empty w this
          let l0 := Nat.find hex
          obtain ⟨m, hmM, wk0⟩ := Nat.find_spec hex
          have hl0_le : l0 ≤ R₀.card := by
            obtain ⟨f, hf0, hfm, hfstep⟩ := wk0.toFun
            have hfR : ∀ t < l0, f t ∈ R₀ := by
              intro t ht
              have hfRM : f t ∈ R₀ ∪ M_c := by
                rcases Nat.eq_zero_or_pos t with rfl | htpos
                · rw [hf0]; exact mem_union_left _ hw
                · have := (hfstep (t - 1) (by omega)).1; rwa [show t - 1 + 1 = t by omega] at this
              rcases mem_union.mp hfRM with hr | hm
              · exact hr
              · exfalso
                rcases Nat.eq_zero_or_pos t with rfl | htpos
                · rw [hf0] at hm; exact (mem_sdiff.mp (mem_filter.mp hw).1).2 hm
                · have wpref : Walk D (R₀ ∪ M_c) w (f t) t := by
                    rw [← hf0]
                    simpa using walk_of_path_fun (fun j _ hj => by
                      have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                      (fun j hj => (hfstep j (by omega)).2) 0 t (Nat.zero_le t) le_rfl
                  exact Nat.find_min hex ht ⟨f t, hm, wpref⟩
            have hfinj : Set.InjOn f (range l0 : Set ℕ) := by
              have hlt_contra : ∀ t1 < l0, ∀ t2 < l0, t1 < t2 → f t1 = f t2 → False := by
                intro t1 ht1' t2 ht2' hlt heq
                have w1 : Walk D (R₀ ∪ M_c) w (f t1) t1 := by
                  rw [← hf0]
                  simpa using walk_of_path_fun (fun j _ hj => by
                    have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                    (fun j hj => (hfstep j (by omega)).2) 0 t1 (Nat.zero_le t1) le_rfl
                have w2 : Walk D (R₀ ∪ M_c) (f t2) m (l0 - t2) := by
                  rw [← hfm]
                  exact walk_of_path_fun (fun j _ hj => by
                    have := (hfstep (j - 1) (by omega)).1; rwa [show j - 1 + 1 = j by omega] at this)
                    (fun j hj => (hfstep j (by omega)).2) t2 l0 (by omega) le_rfl
                rw [← heq] at w2
                exact Nat.find_min hex (by omega : t1 + (l0 - t2) < l0)
                  ⟨m, hmM, w1.append w2⟩
              intro t1 ht1 t2 ht2 heq
              by_contra hne2
              rcases lt_or_gt_of_ne hne2 with hlt | hgt
              · exact hlt_contra t1 (mem_range.mp ht1) t2 (mem_range.mp ht2) hlt heq
              · exact hlt_contra t2 (mem_range.mp ht2) t1 (mem_range.mp ht1) hgt heq.symm
            have hsub : (range l0).image f ⊆ R₀ := fun z hz => by
              obtain ⟨t, ht, rfl⟩ := mem_image.mp hz; exact hfR t (mem_range.mp ht)
            have hc := card_le_card hsub
            rw [card_image_of_injOn hfinj, card_range] at hc; exact hc
          exact ⟨m, hmM, l0, hl0_le.trans hR0_le, wk0⟩
        have hyR0 : y ∈ R₀ := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyL, hyM⟩, fun y' hy' heq => hyIs (by rw [hy', heq])⟩
        obtain ⟨m, hmM, l1, hl1_le, wk1⟩ := hR0_reach y hyR0
        obtain ⟨v₁, hv₁M, hd1, d₁, hd₁_le, wk2⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMc_fan hmM
        have hMle := hMc_fan.2.2.2.2.1
        have hRMV : R₀ ∪ M_c ⊆ V := union_subset
          (((filter_subset _ _).trans sdiff_subset).trans (hC.sub j_c (by omega) (by omega))) hMc_fan.1
        exact ⟨v₁, by rw [hB_jc]; exact mem_filter.mpr ⟨hv₁M, hd1⟩, l1 + d₁, by omega,
          (wk1.mono hRMV).append (wk2.mono hMc_fan.1)⟩
  -- Build the 3 pairwise-disjoint pieces for any `s ∈ {b₁, b₂}`!
  set T_c := L (j_c + 1)
  have hTcV : T_c ⊆ V := hC.sub (j_c + 1) (by omega) (by omega)
  have hTc_card : T_c.card = r - 1 := hMc_fan.2.2.2.2.2.1
  set L_tail := setLayer2 D V T_c
  have htail_hL12 := setLayer2_hL12 (q := q) (Δ := Δ) (shift := 1) (by omega) (by omega) (by omega)
    (by omega) free reg hTcV hTc_card
  have htail_floor := rootStratDelta_floor (D := D) (V := V) (L := L_tail) (q := q) (Δ := Δ) (shift := 1)
    (by omega) hq65 hlin free reg (by omega) hlow
    (fun i hi1 _ => by
      have h1 : L_tail i ⊆ (Icc 1 i).biUnion L_tail := subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi1, le_rfl⟩)
      rw [biUnion_setLayer2 D V T_c i hi1] at h1
      exact h1.trans (setBall2_sub hTcV (i - 1)))
    (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T_c i j hi1 hj1 hne)
    (fun i hi1 _ => setLayer2_step D V T_c i hi1)
    (by dsimp only [L_tail, setLayer2]; omega) htail_hL12
  -- Obtain `v₁_t ∈ V₁(M_t)` reachable from `m₀` in `d₁ ≤ 2 * (M_t.card - (q + 1)) + 1` steps:
  obtain ⟨v₁t, hv₁tM, hd1t, d₁t, hd1t_le, wk_mv1⟩ := minFanDelta_dist_V1_le (by omega) (by omega) free hMt_fan hm0
  -- Obtain `x_c ∈ B j_c` reachable from `z* ∈ B j_t` in `j_c - j_t` steps:
  obtain ⟨xc, hxcB, wk_zxc⟩ := hB_to_jc (j_c - j_t) j_t le_rfl (by omega) zStar hzB
  -- Define Pieces for `s` (`b₁ ≤ s ≤ b₂`):
  let P1 : ℕ → Finset ℕ := fun s => insert m₀ (puncture D M_t m₀ (s - k))
  let P2 : Finset ℕ := (Icc (j_t + 1) j_c).biUnion L
  let P3 : ℕ → Finset ℕ := fun s => setBall2 D V T_c (s - (j_c - j_t) - 1)
  have h3pieces : ∀ s, b₁ ≤ s → s ≤ b₂ →
      P1 s ⊆ puncture D V zStar s ∧ P2 ⊆ puncture D V zStar s ∧ P3 s ⊆ puncture D V zStar s ∧
      Disjoint (P1 s) P2 ∧ Disjoint (P1 s) (P3 s) ∧ Disjoint P2 (P3 s) := by
    intro s hs1 hs2
    have hP1_sub_Mt : P1 s ⊆ M_t := insert_subset hm0 (fun _ hx => puncture_sub hm0 hx)
    have hP1_punc : P1 s ⊆ puncture D V zStar s := by
      intro x hx
      have hxM : x ∈ M_t := hP1_sub_Mt hx
      have hxne : x ≠ zStar := fun h => hzNotM (h ▸ hxM)
      have hxB : x ∈ ball D V zStar s := by
        rcases mem_insert.mp hx with rfl | hxp
        · exact mem_ball.mpr ⟨hMt_fan.1 hm0, k, by omega, hwk_zm⟩
        · have hxBM : x ∈ ball D M_t m₀ (s - k) := by
            rw [ball_eq_insert_puncture hm0 (s - k)]; exact mem_insert_of_mem hxp
          obtain ⟨_, l, hl, wkl⟩ := mem_ball.mp hxBM
          exact mem_ball.mpr ⟨hMt_fan.1 hxM, k + l, by omega, hwk_zm.append (wkl.mono hMt_fan.1)⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hxB
      exact hxB.resolve_left hxne
    have hP2_punc : P2 ⊆ puncture D V zStar s := by
      intro x hx
      obtain ⟨i, hiI, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hi1, hijc⟩ := mem_Icc.mp hiI
      have hxne : x ≠ zStar := fun h => disjoint_left.mp
        (hC.disj i j_t (by omega) (by omega) hjt1 (by omega) (by omega)) hxi (h ▸ hzL)
      obtain ⟨u, huL, wk_ux⟩ := clean_parent_walk hC (m := j_t + 1) (by omega) hi1 (by omega) hxi
      have hv₁tu : D v₁t u = true := (mem_outN.mp (minFanDelta_V1_complete_T hMt_fan reg hv₁tM hd1t huL)).2
      have hUsubV : (Icc (j_t + 1) i).biUnion L ⊆ V :=
        biUnion_subset.mpr fun a ha => hC.sub a (by have := (mem_Icc.mp ha).1; omega)
          (by have := (mem_Icc.mp ha).2; omega)
      have wtot : Walk D V zStar x (k + d₁t + 1 + (i - (j_t + 1))) :=
        ((hwk_zm.append (wk_mv1.mono hMt_fan.1)).snoc (hC.sub (j_t + 1) (by omega) (by omega) huL) hv₁tu).append
          (wk_ux.mono hUsubV)
      have hxB : x ∈ ball D V zStar s :=
        mem_ball.mpr ⟨hC.sub i (by omega) (by omega) hxi, k + d₁t + 1 + (i - (j_t + 1)), by omega, wtot⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hxB
      exact hxB.resolve_left hxne
    have hP3_punc : P3 s ⊆ puncture D V zStar s := by
      intro x hx
      obtain ⟨u, huT, l, hl, wk_ux⟩ := setBall2_walk hTcV (s - (j_c - j_t) - 1) x hx
      have hxcu : D xc u = true := (mem_outN.mp (hBjc_comp xc hxcB huT)).2
      have wtot : Walk D V zStar x ((j_c - j_t) + 1 + l) :=
        (wk_zxc.snoc (hTcV huT) hxcu).append wk_ux
      have hxne : x ≠ zStar := by
        intro hxz; rw [hxz] at wtot
        exact free zStar ((j_c - j_t) + 1 + l) (by omega) (by omega) wtot
      have hxB : x ∈ ball D V zStar s :=
        mem_ball.mpr ⟨setBall2_sub hTcV _ hx, (j_c - j_t) + 1 + l, by omega, wtot⟩
      rw [ball_eq_insert_puncture hzV s, mem_insert] at hxB
      exact hxB.resolve_left hxne
    have hdj12 : Disjoint (P1 s) P2 := disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨i, hiI, hxi⟩ := mem_biUnion.mp hx2
      exact disjoint_left.mp (hC.disj j_t i hjt1 (by omega) (by have := (mem_Icc.mp hiI).1; omega)
        (by have := (mem_Icc.mp hiI).2; omega) (by have := (mem_Icc.mp hiI).1; omega))
        (hMt_sub (hP1_sub_Mt hx1)) hxi
    have hdj13 : Disjoint (P1 s) (P3 s) := disjoint_left.mpr fun x hx1 hx3 => by
      obtain ⟨u, huT, l, hl, wk_ux⟩ := setBall2_walk hTcV (s - (j_c - j_t) - 1) x hx3
      obtain ⟨x', hx'B, m, hm_le, wk_xx'⟩ := hMt_to_Bjc x (hP1_sub_Mt hx1)
      have hx'u : D x' u = true := (mem_outN.mp (hBjc_comp x' hx'B huT)).2
      exact free x (m + 1 + l) (by omega) (by omega) ((wk_xx'.snoc (hTcV huT) hx'u).append wk_ux)
    have hdj23 : Disjoint P2 (P3 s) := disjoint_left.mpr fun x hx2 hx3 => by
      obtain ⟨i, hiI, hxi⟩ := mem_biUnion.mp hx2
      obtain ⟨hi1, hijc⟩ := mem_Icc.mp hiI
      obtain ⟨u, huT, l, hl, wk_ux⟩ := setBall2_walk hTcV (s - (j_c - j_t) - 1) x hx3
      by_cases hilt : i < j_c
      · obtain ⟨x', hx'B, m, hm_le, wk_xx'⟩ := hLi_to_Bjc i hi1 hilt x hxi
        have hx'u : D x' u = true := (mem_outN.mp (hBjc_comp x' hx'B huT)).2
        exact free x (m + 1 + l) (by omega) (by omega) ((wk_xx'.snoc (hTcV huT) hx'u).append wk_ux)
      · have hieq : i = j_c := by omega
        subst hieq
        obtain ⟨x', hx'B, m, hm_le, wk_xx'⟩ := hLjc_to_Bjc x hxi
        have hx'u : D x' u = true := (mem_outN.mp (hBjc_comp x' hx'B huT)).2
        exact free x (m + 1 + l) (by omega) (by omega) ((wk_xx'.snoc (hTcV huT) hx'u).append wk_ux)
    exact ⟨hP1_punc, hP2_punc, hP3_punc, hdj12, hdj13, hdj23⟩
  -- Compute exact cardinality bounds for `s = b₁`, `s = b₂`, and `F_full` at `s = b₁`!
  obtain ⟨hP2_card, hcmid_le⟩ := layer_Icc_card_eq_sub_drops (by omega) hC (a := j_t + 1) (b := j_c)
    (by omega) (by omega) (by omega)
  set c_mid := ((Icc j_t (j_c - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card
  have hcmid_eq : ((Icc (j_t + 1 - 1) (j_c - 1)).filter
      (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card = c_mid := rfl
  have hcmid_le' : c_mid ≤ j_c - j_t := by
    dsimp only [c_mid]
    calc _ ≤ (Icc j_t (j_c - 1)).card := card_le_card (filter_subset _ _)
      _ = j_c - j_t := by rw [Nat.card_Icc]; omega
  have hcmid_ge1 : 1 ≤ c_mid := card_pos.mpr ⟨j_t, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩,
    M_t, hMt_sub, hMt_fan⟩⟩
  have hP2_card' : P2.card = (j_c - j_t) * r - c_mid := by
    have h1 : j_c - (j_t + 1) + 1 = j_c - j_t := by omega
    dsimp only [P2, r] at hP2_card ⊢
    rw [h1, hcmid_eq] at hP2_card
    exact hP2_card
  have hr_ge : 65 ≤ r := by dsimp only [r]; omega
  set t₁ := b₁ - (j_c - j_t)
  set t₂ := b₂ - (j_c - j_t)
  set c_tail1 := layerFanDeltaCount D V q Δ L_tail t₁
  set c_tail1p := layerFanDeltaCount D V q Δ L_tail (t₁ + 1)
  set c_tail2 := layerFanDeltaCount D V q Δ L_tail t₂
  have ht1_pos : 1 ≤ t₁ := by dsimp only [t₁]; omega
  have ht2_pos : 1 ≤ t₂ := by dsimp only [t₂]; omega
  have hP1_card : ∀ s, b₁ ≤ s → s ≤ b₂ → s - k + 1 ≤ (P1 s).card := by
    intro s hs1 hs2
    have hint := minFanDelta_internal_puncture_ge (by omega) free hMt_fan hm0 (s - k) (by omega)
      (by have := minFanDelta_outdeg_le (by omega) free hMt_fan hm0; omega)
    have hdeg1 := minFanDelta_sinkFree (by omega) hMt_fan m₀ hm0
    dsimp only [P1]; rw [card_insert_of_notMem root_not_mem_puncture]; omega
  have hP3_card : ∀ s, b₁ ≤ s → s ≤ b₂ →
      r * (s - (j_c - j_t)) - 1 - layerFanDeltaCount D V q Δ L_tail (s - (j_c - j_t)) ≤ (P3 s).card := by
    intro s hs1 hs2
    have hfl := htail_floor (s - (j_c - j_t)) (by omega) (by omega)
    rw [biUnion_setLayer2 D V T_c (s - (j_c - j_t)) (by omega)] at hfl
    exact hfl
  have hcard_union3 : ∀ s, b₁ ≤ s → s ≤ b₂ →
      (P1 s).card + P2.card + (P3 s).card ≤ (puncture D V zStar s).card := by
    intro s hs1 hs2
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h3pieces s hs1 hs2
    have hsub : (P1 s ∪ P2) ∪ P3 s ⊆ puncture D V zStar s := union_subset (union_subset h1 h2) h3
    have hc := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), card_union_of_disjoint h12] at hc
    exact hc
  set c₁ := c_mid + 1 + c_tail1
  set d₁ := c_tail1p - c_tail1
  have hd1_cases : d₁ = 0 ∨ d₁ = 1 := by
    have h1 := layerFanDeltaCount_mono D V q Δ L_tail (show t₁ ≤ t₁ + 1 by omega)
    have h2 := layerFanDeltaCount_succ_le D V q Δ L_tail t₁
    dsimp only [d₁, c_tail1, c_tail1p]; omega
  have hc1_lo : 2 ≤ c₁ := by dsimp only [c₁]; omega
  have hc1_hi : c₁ ≤ b₁ := by
    have h1 := layerFanDeltaCount_le_pred D V q Δ L_tail t₁
    dsimp only [c₁, c_tail1, t₁] at h1 ⊢; omega
  have hctail2_le : c_tail2 ≤ c_tail1 + (b₂ - b₁) := by
    by_cases hbe : b₂ = b₁
    · dsimp only [c_tail2, c_tail1, t₂, t₁]; rw [hbe]; omega
    · have hb2_eq : b₂ = b₁ + 1 := by omega
      have ht2_eq : t₂ = t₁ + 1 := by dsimp only [t₂, t₁]; omega
      have h2 := layerFanDeltaCount_succ_le D V q Δ L_tail t₁
      dsimp only [c_tail2, c_tail1]; rw [ht2_eq]; omega
  have hP1_tot : b₁ * r + (b₁ - k + 1) - c₁ ≤ (puncture D V zStar b₁).card := by
    have hu := hcard_union3 b₁ le_rfl hb12.1
    have h1 := hP1_card b₁ le_rfl hb12.1
    have h3 := hP3_card b₁ le_rfl hb12.1
    have hmul : (j_c - j_t) * r + r * t₁ = b₁ * r := by
      rw [Nat.mul_comm r t₁, ← Nat.add_mul, show j_c - j_t + t₁ = b₁ by dsimp only [t₁]; omega]
    have hct_le : c_tail1 ≤ t₁ := by have := layerFanDeltaCount_le_pred D V q Δ L_tail t₁; omega
    have hsub1 : c_mid ≤ (j_c - j_t) * r := by nlinarith only [hcmid_le', hr_ge]
    have hsub2 : 1 + c_tail1 ≤ r * t₁ := by nlinarith only [ht1_pos, hct_le, hr_ge]
    dsimp only [c₁, c_tail1, t₁] at h3 hmul hsub2 ⊢; omega
  have hP2_tot : b₂ * r + (b₁ + 1 - k) - c₁ ≤ (puncture D V zStar b₂).card := by
    have hu := hcard_union3 b₂ hb12.1 le_rfl
    have h1 := hP1_card b₂ hb12.1 le_rfl
    have h3 := hP3_card b₂ hb12.1 le_rfl
    have hmul : (j_c - j_t) * r + r * t₂ = b₂ * r := by
      rw [Nat.mul_comm r t₂, ← Nat.add_mul, show j_c - j_t + t₂ = b₂ by dsimp only [t₂]; omega]
    have hct_le : c_tail2 ≤ t₂ := by have := layerFanDeltaCount_le_pred D V q Δ L_tail t₂; omega
    have hsub1 : c_mid ≤ (j_c - j_t) * r := by nlinarith only [hcmid_le', hr_ge]
    have hsub2 : 1 + c_tail2 ≤ r * t₂ := by nlinarith only [ht2_pos, hct_le, hr_ge]
    dsimp only [c₁, c_tail2, t₂] at h3 hmul hsub2 hctail2_le ⊢; omega
  -- Count `F_full` inside `P1 b₁ ⊔ P2 ⊔ P3 b₁`:
  have hF_tot : (b₁ - k + 1) + (q + 1) * (c_mid + c_tail1p) ≤ (puncture D V zStar b₁ ∩ F_full).card := by
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h3pieces b₁ le_rfl hb12.1
    have hF1_sub : P1 b₁ ⊆ puncture D V zStar b₁ ∩ F_full := fun x hx =>
      mem_inter.mpr ⟨h1 hx, mem_parabolicFanN hMt_fan (insert_subset hm0 (fun _ h => puncture_sub hm0 h) hx)⟩
    have hF2_sub : P2 ∩ F_full ⊆ puncture D V zStar b₁ ∩ F_full := inter_subset_inter h2 Subset.rfl
    have hF3_sub : P3 b₁ ∩ F_full ⊆ puncture D V zStar b₁ ∩ F_full := inter_subset_inter h3 Subset.rfl
    have hsub : (P1 b₁ ∪ (P2 ∩ F_full)) ∪ (P3 b₁ ∩ F_full) ⊆ puncture D V zStar b₁ ∩ F_full :=
      union_subset (union_subset hF1_sub hF2_sub) hF3_sub
    have hc := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13.mono_right inter_subset_left,
          h23.mono inter_subset_left inter_subset_left⟩),
        card_union_of_disjoint (h12.mono_right inter_subset_left)] at hc
    -- `P2 ∩ F_full` has `≥ (q + 1) * c_mid` vertices (reindexing `Icc (j_t + 1) j_c` vs `Icc j_t (j_c - 1)`!):
    have hF2_ge : (q + 1) * c_mid ≤ (P2 ∩ F_full).card := by
      have hjc_b1 : j_c ≤ b₁ + 1 := hjc_le.trans ((Nat.sub_le _ _).trans (Nat.le_succ _))
      have hge := layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := L) (s := j_c)
        (fun i j hi1 hij hj1 hjj hne => hC.disj i j hi1 (hij.trans hjc_b1) hj1 (hjj.trans hjc_b1) hne)
        (j_t + 1) j_c (Nat.succ_le_succ (Nat.zero_le j_t)) le_rfl
      set S_fan := (Icc (j_t + 1) j_c).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))
      set S_drp := (Icc j_t (j_c - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))
      have hS_eq : S_fan.card = S_drp.card := by
        have hj_in_drp : j_t ∈ S_drp := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, M_t, hMt_sub, hMt_fan⟩
        have hjc_in_fan : j_c ∈ S_fan := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, M_c, hMc_sub, hMc_fan⟩
        have hmid_eq : S_fan.erase j_c = S_drp.erase j_t := by
          ext i; simp only [S_fan, S_drp, mem_erase, mem_filter, mem_Icc]
          constructor
          · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨by omega, ⟨by omega, by omega⟩, h4⟩
          · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨by omega, ⟨by omega, by omega⟩, h4⟩
        have h1 := card_erase_add_one hjc_in_fan
        have h2 := card_erase_add_one hj_in_drp
        rw [hmid_eq] at h1; omega
      have hge_eq : ((Icc (j_t + 1) j_c).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card =
          c_mid := by
        change S_fan.card = S_drp.card; exact hS_eq
      dsimp only [P2, F_full] at hge ⊢
      rw [hge_eq] at hge; exact hge
    -- `P3 b₁ ∩ F_full` has `≥ (q + 1) * c_tail1p` vertices:
    have hF3_ge : (q + 1) * c_tail1p ≤ (P3 b₁ ∩ F_full).card := by
      have hge := layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := L_tail) (s := t₁)
        (fun i j hi1 _ hj1 _ hne => setLayer2_disj D V T_c i j hi1 hj1 hne) 1 t₁ le_rfl le_rfl
      have hP3_eq : (Icc 1 t₁).biUnion L_tail = P3 b₁ := biUnion_setLayer2 D V T_c t₁ ht1_pos
      have hfc_eq : ((Icc 1 t₁).filter (fun i => HasMinFanDelta D V q Δ (L_tail i) (L_tail (i + 1)))).card =
          c_tail1p := by
        dsimp only [c_tail1p]; unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
      dsimp only at hge
      rw [hP3_eq, hfc_eq] at hge; exact hge
    have h1c := hP1_card b₁ le_rfl hb12.1
    calc (b₁ - k + 1) + (q + 1) * (c_mid + c_tail1p)
        = (b₁ - k + 1) + (q + 1) * c_mid + (q + 1) * c_tail1p := by ring
      _ ≤ (P1 b₁).card + (P2 ∩ F_full).card + (P3 b₁ ∩ F_full).card :=
          Nat.add_le_add (Nat.add_le_add h1c hF2_ge) hF3_ge
      _ ≤ (puncture D V zStar b₁ ∩ F_full).card := hc
  -- Apply `pade_Lpsi_type1_non_ystar`!
  set bR : ℝ := (b₁ : ℝ)
  set rR : ℝ := (r : ℝ)
  set DR : ℝ := (Δ : ℝ)
  set kR : ℝ := (k : ℝ)
  set c1R : ℝ := (c₁ : ℝ)
  set d1R : ℝ := (d₁ : ℝ)
  have hP1R : bR * rR + (bR - kR + 1) - c1R ≤ ((puncture D V zStar b₁).card : ℝ) := by
    have h1R : ((b₁ * r + (b₁ - k + 1) - c₁ : ℕ) : ℝ) ≤ ((puncture D V zStar b₁).card : ℝ) := by
      exact_mod_cast hP1_tot
    have hge1 : c₁ ≤ b₁ * r + (b₁ - k + 1) := by nlinarith only [hc1_hi, hb1_32, hr_ge]
    rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : k ≤ b₁)] at h1R
    dsimp only [bR, rR, kR, c1R]; push_cast at h1R ⊢; linarith
  have hP2mR : (bR + 1 - kR) - c1R ≤ ((puncture D V zStar b₂).card : ℝ) - ((r * b₂ : ℕ) : ℝ) := by
    have h2R : ((b₂ * r + (b₁ + 1 - k) - c₁ : ℕ) : ℝ) ≤ ((puncture D V zStar b₂).card : ℝ) := by
      exact_mod_cast hP2_tot
    have hge2 : c₁ ≤ b₂ * r + (b₁ + 1 - k) := by nlinarith only [hc1_hi, hb12.1, hb1_32, hr_ge]
    rw [Nat.cast_sub hge2, Nat.cast_add, Nat.cast_sub (by omega : k ≤ b₁ + 1)] at h2R
    dsimp only [bR, kR, c1R]; push_cast at h2R ⊢; linarith
  have hF1R : (bR - kR + 1) + (rR - (DR - 1)) * (c1R + d1R - 1) ≤
      ((puncture D V zStar b₁ ∩ F_full).card : ℝ) := by
    have hFR : (((b₁ - k + 1) + (q + 1) * (c_mid + c_tail1p) : ℕ) : ℝ) ≤
        ((puncture D V zStar b₁ ∩ F_full).card : ℝ) := by exact_mod_cast hF_tot
    have hcm_eq : c_mid + c_tail1p = c₁ + d₁ - 1 := by
      have h1 := layerFanDeltaCount_mono D V q Δ L_tail (show t₁ ≤ t₁ + 1 by omega)
      dsimp only [c₁, d₁, c_tail1, c_tail1p]; omega
    rw [hcm_eq] at hFR
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ b₁),
        Nat.cast_sub (by omega : 1 ≤ c₁ + d₁)] at hFR
    dsimp only [bR, rR, DR, kR, c1R, d1R, r]; push_cast at hFR ⊢; linarith
  have hd1R : d1R = 0 ∨ d1R = 1 := by
    rcases hd1_cases with h | h
    · left; dsimp only [d1R]; exact_mod_cast h
    · right; dsimp only [d1R]; exact_mod_cast h
  have hpade := pade_Lpsi_type1_non_ystar (bR := bR) (rR := rR) (DR := DR) (kR := kR)
    (c1R := c1R) (d1R := d1R)
    (P1R := ((puncture D V zStar b₁).card : ℝ))
    (P2mR := ((puncture D V zStar b₂).card : ℝ) - ((r * b₂ : ℕ) : ℝ))
    (F1R := ((puncture D V zStar b₁ ∩ F_full).card : ℝ))
    (by dsimp only [bR]; exact_mod_cast hb1_32)
    (by dsimp only [DR]; exact_mod_cast hΔ3)
    (by dsimp only [DR, bR]; exact_mod_cast (show 2 * Δ ≤ b₁ by omega))
    (by dsimp only [bR, DR, rR, r]; exact_mod_cast (show 2 * b₁ + Δ ≤ q + Δ by omega))
    (by dsimp only [kR]; exact_mod_cast hk1)
    (by have : (k : ℝ) ≤ ((Δ - 1 : ℕ) : ℝ) := by exact_mod_cast hkΔ
        rw [Nat.cast_sub (by omega : 1 ≤ Δ)] at this; dsimp only [kR, DR]; push_cast at this ⊢; linarith)
    (by dsimp only [c1R]; exact_mod_cast hc1_lo)
    (by dsimp only [c1R, bR]; exact_mod_cast hc1_hi)
    hd1R hP1R hP2mR hF1R
  have hψ1 : coneTiltWeight (r - 1) F_full zStar = 1 := by
    dsimp only [coneTiltWeight]; rw [ite_eq_right hzNotF]
  have hZ_eq := pbj_coneTilt_Z_eq (D := D) (V := V) (F_full := F_full) (r := r - 1) (b₁ := b₁) (v := zStar)
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = rR - 1 := by
    rw [Nat.cast_sub (by dsimp only [r]; omega)]; dsimp only [rR]; push_cast; ring
  have hM1_eq : ((r * b₁ : ℕ) : ℝ) = bR * rR := by dsimp only [bR, rR]; push_cast; ring
  have hL_unfold : pbjLpsi D V q Δ b₁ b₂ zStar =
      (((puncture D V zStar b₂).card : ℝ) - ((r * b₂ : ℕ) : ℝ)) +
        ((r * b₁ : ℕ) : ℝ) * (Real.log ((∑ u ∈ puncture D V zStar b₁, coneTiltWeight (r - 1) F_full u) /
          ((r * b₁ : ℕ) : ℝ)) - Real.log (coneTiltWeight (r - 1) F_full zStar)) := rfl
  rw [hL_unfold, hψ1, Real.log_one, sub_zero, hZ_eq, hr1_cast, hM1_eq]
  exact hpade

set_option maxHeartbeats 1000000 in
/-- **Theorem 3.2'(2b) — Geometric 3-Piece Disjoint Ball + Padé Bound for Type-1 `y*` Vertex:**
For `y* = y_{j_t}* ∈ L j_t \ F_full` (`2 ≤ j_t ≤ b₁`, `M_t ⊆ L j_t` minimal `Δ`-fan facing
`L (j_t + 1)`), proves `2 * (b₁ : ℝ) - 3 * (Δ : ℝ) + 2 ≤ pbjLpsi D V q Δ b₁ b₂ y*`
uniformly for BOTH odd `q` (`b₂ = b₁ + 1`) AND even `q` (`b₂ = b₁`)! -/
theorem pbj_type1_ystar_Lpsi_ge {D : CH.Digraph} {V M_t : Finset ℕ}
    {q Δ b₁ b₂ shift j_t yStar : ℕ} {L : ℕ → Finset ℕ}
    (hq65 : 65 ≤ q) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q)
    (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (hb1 : b₁ = q / 2) (hb2 : b₂ = q - b₁)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (hjt2 : 2 ≤ j_t) (hjt_le : j_t ≤ b₁)
    (hMt_sub : M_t ⊆ L j_t) (hMt_fan : IsMinFanDelta D V q Δ M_t (L (j_t + 1)))
    (hyL : yStar ∈ L j_t) (hyNotF : yStar ∉ parabolicFanN D V q Δ)
    (hy_fwd : (outN D V yStar ∩ L (j_t + 1)).Nonempty)
    (hbi : ∃ (len : ℕ) (p : ℕ → ℕ) (dirty : Finset ℕ),
      q ≤ len ∧ len ≤ q + Δ ∧ p len = yStar ∧
      (∀ a < len, p a ∈ L (j_t - 1)) ∧
      (∀ a b, a ≤ len → b ≤ len → p a = p b → a = b) ∧
      (∀ a < len, D (p a) (p (a + 1)) = true) ∧
      D yStar (p 0) = true ∧
      dirty.card ≤ 2 * Δ ∧
      (∀ a < len - 1, a ∉ dirty → ∀ x ∈ L j_t, x ≠ yStar → D (p a) x = true)) :
    2 * (b₁ : ℝ) - 3 * (Δ : ℝ) + 2 ≤ pbjLpsi D V q Δ b₁ b₂ yStar := by
  classical
  set r := q + Δ
  set F_full := parabolicFanN D V q Δ
  have hlow := pbj_low_pLinC_70 (by omega) (by omega) hwedge free reg
  have hb1_32 : 32 ≤ b₁ := by omega
  have hb12 : b₁ ≤ b₂ ∧ b₂ ≤ b₁ + 1 := by omega
  have hyV : yStar ∈ V := hC.sub j_t (by omega) (by omega) hyL
  obtain ⟨len, p, dirty, hqlen, _, _, hpL, hinj_p, hparc, hyp0, hdcard, hclean⟩ := hbi
  obtain ⟨u₁, hu₁⟩ := hy_fwd
  obtain ⟨hu₁out, hu₁L⟩ := mem_inter.mp hu₁
  have hu₁V : u₁ ∈ V := hC.sub (j_t + 1) (by omega) (by omega) hu₁L
  have hyNotM : yStar ∉ M_t := fun hm => hyNotF (mem_parabolicFanN hMt_fan hm)
  -- Pick a clean index `d0 ≤ 2 * Δ` reaching `M_t`:
  obtain ⟨d0, _, hd0_le, hd0_not⟩ := exists_clean_within (L := len) (a := 0) (K := 2 * Δ)
    hdcard (by omega)
  -- Pick a `V₁(M_t)` vertex complete to `L (j_t + 1)` (hence `D v₁t u₁ = true`)!
  obtain ⟨hV1ge, _, _⟩ := minFanDelta_V1_card_ge (by omega) free hMt_fan
  have hMtle := hMt_fan.2.2.2.2.1
  obtain ⟨v₁t, hv₁t⟩ := card_pos.mp (by omega : 0 < (M_t.filter (fun w => (outN D M_t w).card = 1)).card)
  have hv₁tM : v₁t ∈ M_t := (mem_filter.mp hv₁t).1
  have hv₁t_ne : v₁t ≠ yStar := fun h => hyNotM (h ▸ hv₁tM)
  have hv₁t_u1 : D v₁t u₁ = true :=
    (mem_outN.mp (minFanDelta_V1_complete_T hMt_fan reg hv₁tM (mem_filter.mp hv₁t).2 hu₁L)).2
  -- Define the 3 pieces for `s ∈ {b₁, b₂}`:
  let P1 : ℕ → Finset ℕ := fun s => (range s).image p
  let P2 : Finset ℕ := M_t
  let P3 : ℕ → Finset ℕ := fun s => ball D V u₁ (s - 1)
  have hpV : ∀ a < len, p a ∈ V := fun a ha => hC.sub (j_t - 1) (by omega) (by omega) (hpL a ha)
  have h3pieces : ∀ s, b₁ ≤ s → s ≤ b₂ →
      P1 s ⊆ puncture D V yStar s ∧ P2 ⊆ puncture D V yStar s ∧ P3 s ⊆ puncture D V yStar s ∧
      Disjoint (P1 s) P2 ∧ Disjoint (P1 s) (P3 s) ∧ Disjoint P2 (P3 s) := by
    intro s hs1 hs2
    have hP1_punc : P1 s ⊆ puncture D V yStar s := by
      intro x hx
      obtain ⟨a, haR, rfl⟩ := mem_image.mp hx
      have has : a < s := mem_range.mp haR
      have hne : p a ≠ yStar := fun h => disjoint_left.mp
        (hC.disj (j_t - 1) j_t (by omega) (by omega) (by omega) (by omega) (by omega))
        (hpL a (by omega)) (h ▸ hyL)
      have w0a : Walk D V (p 0) (p a) a := by
        simpa using walk_of_path_fun (L := s) (fun j _ hj => hpV j (by omega))
          (fun j hj => hparc j (by omega)) 0 a (Nat.zero_le a) (by omega)
      have hxB : p a ∈ ball D V yStar s :=
        mem_ball.mpr ⟨hpV a (by omega), a + 1, by omega, .step (hpV 0 (by omega)) hyp0 w0a⟩
      rw [ball_eq_insert_puncture hyV s, mem_insert] at hxB
      exact hxB.resolve_left hne
    have hP2_punc : P2 ⊆ puncture D V yStar s := by
      intro m hm
      have hne : m ≠ yStar := fun h => hyNotM (h ▸ hm)
      have w0d : Walk D V (p 0) (p d0) d0 := by
        simpa using walk_of_path_fun (L := d0) (fun j _ hj => hpV j (by omega))
          (fun j hj => hparc j (by omega)) 0 d0 (Nat.zero_le d0) le_rfl
      have hpdm : D (p d0) m = true := hclean d0 (by omega) hd0_not m (hMt_sub hm) hne
      have hxB : m ∈ ball D V yStar s :=
        mem_ball.mpr ⟨hMt_fan.1 hm, d0 + 2, by omega,
          (Walk.step (hpV 0 (by omega)) hyp0 w0d).snoc (hMt_fan.1 hm) hpdm⟩
      rw [ball_eq_insert_puncture hyV s, mem_insert] at hxB
      exact hxB.resolve_left hne
    have hP3_punc : P3 s ⊆ puncture D V yStar s := by
      intro x hx
      obtain ⟨hxV, l, hl, wk⟩ := mem_ball.mp hx
      have wtot : Walk D V yStar x (l + 1) := .step hu₁V (mem_outN.mp hu₁out).2 wk
      have hne : x ≠ yStar := by
        intro hxy; rw [hxy] at wtot; exact free yStar (l + 1) (by omega) (by omega) wtot
      have hxB : x ∈ ball D V yStar s := mem_ball.mpr ⟨hxV, l + 1, by omega, wtot⟩
      rw [ball_eq_insert_puncture hyV s, mem_insert] at hxB
      exact hxB.resolve_left hne
    have hdj12 : Disjoint (P1 s) P2 := disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨a, haR, rfl⟩ := mem_image.mp hx1
      exact disjoint_left.mp (hC.disj (j_t - 1) j_t (by omega) (by omega) (by omega) (by omega) (by omega))
        (hpL a (by have := mem_range.mp haR; omega)) (hMt_sub hx2)
    have hdj13 : Disjoint (P1 s) (P3 s) := disjoint_left.mpr fun x hx1 hx3 => by
      obtain ⟨a, haR, rfl⟩ := mem_image.mp hx1
      have has : a < s := mem_range.mp haR
      obtain ⟨_, l, hl, wk_u1a⟩ := mem_ball.mp hx3
      obtain ⟨d, had, hd_le, hd_not⟩ := exists_clean_within (L := len) (a := a) (K := 2 * Δ)
        hdcard (by omega)
      have wad := walk_of_path_fun (L := d) (fun j _ hj => hpV j (by omega))
        (fun j hj => hparc j (by omega)) a d had le_rfl
      have hpdv1 : D (p d) v₁t = true := hclean d (by omega) hd_not v₁t (hMt_sub hv₁tM) hv₁t_ne
      have wcyc : Walk D V u₁ u₁ (l + (d - a) + 1 + 1) :=
        ((wk_u1a.append wad).snoc (hMt_fan.1 hv₁tM) hpdv1).snoc hu₁V hv₁t_u1
      exact free u₁ (l + (d - a) + 1 + 1) (by omega) (by omega) wcyc
    have hdj23 : Disjoint P2 (P3 s) := disjoint_left.mpr fun x hx2 hx3 => by
      obtain ⟨_, l, hl, wk⟩ := mem_ball.mp hx3
      exact minFanDelta_no_short_walk_T_to_N' (by omega) (by omega) free reg hMt_fan hu₁L hx2 (by omega) wk
    exact ⟨hP1_punc, hP2_punc, hP3_punc, hdj12, hdj13, hdj23⟩
  -- Apply `rootStratDelta_floor` to `L_u := bfs D V u₁` (`shift = 0`)!
  set L_u := bfs D V u₁
  have hLu_hL12 := bfs_hL12 (D := D) (V := V) (q := q) (Δ := Δ) (v := u₁) (by omega) (by omega) (by omega)
    free reg hu₁V
  have hLu_floor := rootStratDelta_floor (D := D) (V := V) (L := L_u) (q := q) (Δ := Δ) (shift := 0)
    (by omega) hq65 hlin free reg (Nat.zero_le Δ) hlow
    (fun i _ _ => bfs_sub hu₁V i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 _ x hx y hy => puncture_step (k := i) free hu₁V (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hx⟩) hy)
    (by dsimp only [L_u]; rw [bfs_one_eq_outN free (by omega) hu₁V, reg u₁ hu₁V]; omega) hLu_hL12
  set c₁ := layerFanDeltaCount D V q Δ L_u (b₁ - 1)
  set c₂ := layerFanDeltaCount D V q Δ L_u b₁
  set d₁ := c₂ - c₁
  have hd1_cases : d₁ = 0 ∨ d₁ = 1 := by
    have h1 := layerFanDeltaCount_mono D V q Δ L_u (show b₁ - 1 ≤ b₁ by omega)
    have h2 := layerFanDeltaCount_succ_le D V q Δ L_u (b₁ - 1)
    rw [show b₁ - 1 + 1 = b₁ by omega] at h2
    dsimp only [d₁, c₁, c₂]; omega
  have hc1_hi : c₁ ≤ b₁ - 1 := by have := layerFanDeltaCount_le_pred D V q Δ L_u (b₁ - 1); omega
  have hP1_card : ∀ s, b₁ ≤ s → s ≤ b₂ → (P1 s).card = s := fun s _ hs2 => by
    dsimp only [P1]
    rw [card_image_of_injOn (fun a ha b hb h => hinj_p a b (by have := mem_range.mp ha; omega)
      (by have := mem_range.mp hb; omega) h), card_range]
  have hr_ge : 65 ≤ r := by dsimp only [r]; omega
  have hP3_card : ∀ s, b₁ ≤ s → s ≤ b₂ →
      r * (s - 1) + 1 - layerFanDeltaCount D V q Δ L_u (s - 1) ≤ (P3 s).card := by
    intro s hs1 hs2
    have hfl := hLu_floor (s - 1) (by omega) (by omega)
    rw [Nat.sub_zero] at hfl
    have hball_eq : (P3 s).card = (puncture D V u₁ (s - 1)).card + 1 := ball_card_puncture hu₁V (s - 1)
    have hfc_le : layerFanDeltaCount D V q Δ L_u (s - 1) ≤ s - 1 := by
      have := layerFanDeltaCount_le_pred D V q Δ L_u (s - 1); omega
    have hsub : layerFanDeltaCount D V q Δ L_u (s - 1) ≤ r * (s - 1) := by
      nlinarith only [hfc_le, hr_ge]
    have hfl' : r * (s - 1) - layerFanDeltaCount D V q Δ L_u (s - 1) ≤ (puncture D V u₁ (s - 1)).card := hfl
    rw [hball_eq]; omega
  have hcard_union3 : ∀ s, b₁ ≤ s → s ≤ b₂ →
      (P1 s).card + P2.card + (P3 s).card ≤ (puncture D V yStar s).card := by
    intro s hs1 hs2
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h3pieces s hs1 hs2
    have hc := card_le_card (union_subset (union_subset h1 h2) h3)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), card_union_of_disjoint h12] at hc
    exact hc
  have hc1_b1 : c₁ ≤ b₁ := by omega
  have hP1_tot : b₁ * r + (b₁ + 1 - Δ) - c₁ ≤ (puncture D V yStar b₁).card := by
    have hu := hcard_union3 b₁ le_rfl hb12.1
    have h1 := hP1_card b₁ le_rfl hb12.1
    have h3 := hP3_card b₁ le_rfl hb12.1
    have h2 : q + 1 ≤ P2.card := hMt_fan.2.2.2.1
    have hmul : r * (b₁ - 1) + r = b₁ * r := by
      rw [Nat.mul_comm r (b₁ - 1), ← Nat.succ_mul, Nat.succ_eq_add_one, show b₁ - 1 + 1 = b₁ by omega]
    have hsub : c₁ ≤ r * (b₁ - 1) := by nlinarith only [hc1_hi, hr_ge]
    dsimp only [c₁, r] at h3 hmul hsub ⊢; omega
  have hP2_tot : b₂ * r + (b₁ + 2 - Δ) - (c₁ + d₁) ≤ (puncture D V yStar b₂).card := by
    have hu := hcard_union3 b₂ hb12.1 le_rfl
    have h1 := hP1_card b₂ hb12.1 le_rfl
    have h3 := hP3_card b₂ hb12.1 le_rfl
    have h2 : q + 1 ≤ P2.card := hMt_fan.2.2.2.1
    have hmul : r * (b₂ - 1) + r = b₂ * r := by
      rw [Nat.mul_comm r (b₂ - 1), ← Nat.succ_mul, Nat.succ_eq_add_one, show b₂ - 1 + 1 = b₂ by omega]
    have hfc_le : layerFanDeltaCount D V q Δ L_u (b₂ - 1) ≤ c₁ + d₁ := by
      have h1' := layerFanDeltaCount_mono D V q Δ L_u (show b₂ - 1 ≤ b₁ by omega)
      have h2' := layerFanDeltaCount_mono D V q Δ L_u (show b₁ - 1 ≤ b₁ by omega)
      dsimp only [c₁, c₂, d₁]; omega
    have hsub : layerFanDeltaCount D V q Δ L_u (b₂ - 1) ≤ r * (b₂ - 1) := by
      have hle : layerFanDeltaCount D V q Δ L_u (b₂ - 1) ≤ b₂ - 1 := by
        have := layerFanDeltaCount_le_pred D V q Δ L_u (b₂ - 1); omega
      nlinarith only [hle, hr_ge]
    dsimp only [r] at h3 hmul hsub ⊢; omega
  have hF_tot : (q + 1) + (q + 1) * (c₁ + d₁) ≤ (puncture D V yStar b₁ ∩ F_full).card := by
    obtain ⟨_, h2, h3, _, _, h23⟩ := h3pieces b₁ le_rfl hb12.1
    have hF2_sub : P2 ⊆ puncture D V yStar b₁ ∩ F_full := fun x hx =>
      mem_inter.mpr ⟨h2 hx, mem_parabolicFanN hMt_fan hx⟩
    have hF3_sub : puncture D V u₁ (b₁ - 1) ∩ F_full ⊆ puncture D V yStar b₁ ∩ F_full := fun x hx => by
      have hxB : x ∈ P3 b₁ := by
        dsimp only [P3]; rw [ball_eq_insert_puncture hu₁V (b₁ - 1)]
        exact mem_insert_of_mem (mem_inter.mp hx).1
      exact mem_inter.mpr ⟨h3 hxB, (mem_inter.mp hx).2⟩
    have hdj : Disjoint P2 (puncture D V u₁ (b₁ - 1) ∩ F_full) :=
      h23.mono_right fun x hx => by
        dsimp only [P3]; rw [ball_eq_insert_puncture hu₁V (b₁ - 1)]
        exact mem_insert_of_mem (mem_inter.mp hx).1
    have hc := card_le_card (union_subset hF2_sub hF3_sub)
    rw [card_union_of_disjoint hdj] at hc
    have hF3_ge := layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := L_u) (s := b₁ - 1)
      (fun i j _ _ _ _ hne => bfs_disj i j hne) 1 (b₁ - 1) le_rfl le_rfl
    have hfc_eq : ((Icc 1 (b₁ - 1)).filter (fun i => HasMinFanDelta D V q Δ (L_u i) (L_u (i + 1)))).card =
        c₁ + d₁ := by
      have h1' := layerFanDeltaCount_mono D V q Δ L_u (show b₁ - 1 ≤ b₁ by omega)
      have hc2_eq : c₂ = c₁ + d₁ := by dsimp only [d₁]; omega
      rw [← hc2_eq]; dsimp only [c₂]; unfold layerFanDeltaCount; rfl
    dsimp only at hF3_ge
    rw [hfc_eq] at hF3_ge
    have h2ge : q + 1 ≤ P2.card := hMt_fan.2.2.2.1
    have hF3_ge' : (q + 1) * (c₁ + d₁) ≤ (puncture D V u₁ (b₁ - 1) ∩ F_full).card := hF3_ge
    omega
  -- Apply `pade_Lpsi_type1_ystar`!
  set bR : ℝ := (b₁ : ℝ)
  set rR : ℝ := (r : ℝ)
  set DR : ℝ := (Δ : ℝ)
  set c1R : ℝ := (c₁ : ℝ)
  set d1R : ℝ := (d₁ : ℝ)
  have hP1R : bR * rR + (bR + 1 - DR) - c1R ≤ ((puncture D V yStar b₁).card : ℝ) := by
    have h1R : ((b₁ * r + (b₁ + 1 - Δ) - c₁ : ℕ) : ℝ) ≤ ((puncture D V yStar b₁).card : ℝ) := by
      exact_mod_cast hP1_tot
    have hge1 : c₁ ≤ b₁ * r + (b₁ + 1 - Δ) := by nlinarith only [hc1_b1, hb1_32, hr_ge]
    rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ b₁ + 1)] at h1R
    dsimp only [bR, rR, DR, c1R]; push_cast at h1R ⊢; linarith
  have hP2mR : (bR + 2 - DR) - (c1R + d1R) ≤ ((puncture D V yStar b₂).card : ℝ) - ((r * b₂ : ℕ) : ℝ) := by
    have h2R : ((b₂ * r + (b₁ + 2 - Δ) - (c₁ + d₁) : ℕ) : ℝ) ≤ ((puncture D V yStar b₂).card : ℝ) := by
      exact_mod_cast hP2_tot
    have hge2 : c₁ + d₁ ≤ b₂ * r + (b₁ + 2 - Δ) := by
      have : d₁ ≤ 1 := by rcases hd1_cases with h | h <;> omega
      nlinarith only [hc1_b1, hb12.1, hb1_32, hr_ge, this]
    rw [Nat.cast_sub hge2, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ b₁ + 2)] at h2R
    dsimp only [bR, DR, c1R, d1R]; push_cast at h2R ⊢; linarith
  have hF1R : (rR - (DR - 1)) + (rR - (DR - 1)) * (c1R + d1R) ≤
      ((puncture D V yStar b₁ ∩ F_full).card : ℝ) := by
    have hFR : (((q + 1) + (q + 1) * (c₁ + d₁) : ℕ) : ℝ) ≤
        ((puncture D V yStar b₁ ∩ F_full).card : ℝ) := by exact_mod_cast hF_tot
    dsimp only [rR, DR, c1R, d1R, r]; push_cast at hFR ⊢; linarith
  have hd1R : d1R = 0 ∨ d1R = 1 := by
    rcases hd1_cases with h | h
    · left; dsimp only [d1R]; exact_mod_cast h
    · right; dsimp only [d1R]; exact_mod_cast h
  have hpade := pade_Lpsi_type1_ystar (bR := bR) (rR := rR) (DR := DR) (c1R := c1R) (d1R := d1R)
    (P1R := ((puncture D V yStar b₁).card : ℝ))
    (P2mR := ((puncture D V yStar b₂).card : ℝ) - ((r * b₂ : ℕ) : ℝ))
    (F1R := ((puncture D V yStar b₁ ∩ F_full).card : ℝ))
    (by dsimp only [bR]; exact_mod_cast hb1_32)
    (by dsimp only [DR]; exact_mod_cast hΔ3)
    (by dsimp only [DR, bR]; exact_mod_cast (show 2 * Δ ≤ b₁ by omega))
    (by dsimp only [bR, DR, rR, r]; exact_mod_cast (show 2 * b₁ + Δ ≤ q + Δ by omega))
    (Nat.cast_nonneg c₁)
    (by have : (c₁ : ℝ) ≤ ((b₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_hi
        rw [Nat.cast_sub (by omega : 1 ≤ b₁)] at this; dsimp only [c1R, bR]; push_cast at this ⊢; linarith)
    hd1R hP1R hP2mR hF1R
  have hψ1 : coneTiltWeight (r - 1) F_full yStar = 1 := by
    dsimp only [coneTiltWeight]; rw [ite_eq_right hyNotF]
  have hZ_eq := pbj_coneTilt_Z_eq (D := D) (V := V) (F_full := F_full) (r := r - 1) (b₁ := b₁) (v := yStar)
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = rR - 1 := by
    rw [Nat.cast_sub (by dsimp only [r]; omega)]; dsimp only [rR]; push_cast; ring
  have hM1_eq : ((r * b₁ : ℕ) : ℝ) = bR * rR := by dsimp only [bR, rR]; push_cast; ring
  have hL_unfold : pbjLpsi D V q Δ b₁ b₂ yStar =
      (((puncture D V yStar b₂).card : ℝ) - ((r * b₂ : ℕ) : ℝ)) +
        ((r * b₁ : ℕ) : ℝ) * (Real.log ((∑ u ∈ puncture D V yStar b₁, coneTiltWeight (r - 1) F_full u) /
          ((r * b₁ : ℕ) : ℝ)) - Real.log (coneTiltWeight (r - 1) F_full yStar)) := rfl
  rw [hL_unfold, hψ1, Real.log_one, sub_zero, hZ_eq, hr1_cast, hM1_eq]
  exact hpade

open Classical in
/-- Recursive backward `B_i` chain starting from `B_top = V₁(M_c)` at `j_c`. -/
private noncomputable def pbjBackBRec (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ)
    (B_top : Finset ℕ) (j_c : ℕ) : ℕ → Finset ℕ
  | 0 => B_top
  | k + 1 => (L (j_c - (k + 1))).filter
      (fun u => (outN D V u ∩ pbjBackBRec D V L B_top j_c k).Nonempty)

open Classical in
private theorem pbjBackBRec_succ (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ)
    (B_top : Finset ℕ) (j_c k : ℕ) :
    pbjBackBRec D V L B_top j_c (k + 1) =
      (L (j_c - (k + 1))).filter
        (fun u => (outN D V u ∩ pbjBackBRec D V L B_top j_c k).Nonempty) := rfl

open Classical in
set_option maxHeartbeats 1400000 in
/-- **Theorem 3.2' Master Workhorse — Uniform Unpaid Missing-Tilt Bound on ANY Clean Layer System:**
For ANY `v ∈ V` and ANY clean layer system `hC : IsCleanLayerSystem D V q Δ b₁ shift L` embedded
into `puncture D V v b₁` with `Z(v) ≤ b₁ * (r + 5)`, proves uniformly for BOTH odd and even `q`
and BOTH `v ∉ F_full` and `v ∈ F_full`:
  `(2 / (r - 1)) * |missSet| - (K_ψ g)(v) ≤ (8 * Δ + 6) * (Δ - 1) / (r - 1)`! -/
theorem parabolic_clean_unpaid_miss_le {D : CH.Digraph} {V : Finset ℕ}
    {q Δ b₁ b₂ shift v : ℕ} {L : ℕ → Finset ℕ}
    (hq65 : 65 ≤ q) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q) (h6Δ : 6 * Δ ≤ q)
    (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (hb1 : b₁ = q / 2) (hb2 : b₂ = q - b₁)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (hL_punc : ∀ i, 1 ≤ i → i ≤ b₁ → L i ⊆ puncture D V v b₁)
    (hZ_pos : 0 < ∑ u ∈ puncture D V v b₁, coneTiltWeight (q + Δ - 1) (parabolicFanN D V q Δ) u)
    (hZ_hi : ∑ u ∈ puncture D V v b₁, coneTiltWeight (q + Δ - 1) (parabolicFanN D V q Δ) u ≤
      (b₁ : ℝ) * (((q + Δ : ℕ) : ℝ) + 5)) :
    let F_full := parabolicFanN D V q Δ
    let r := q + Δ
    let ψ := coneTiltWeight (r - 1) F_full
    let Zv := ∑ u ∈ puncture D V v b₁, ψ u
    let g := pbjRedistG D V q Δ b₁ b₂
    let Kg := ∑ u ∈ puncture D V v b₁, (ψ u / Zv) * g u
    let missSet := ((Icc 1 b₁).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))).biUnion
      (fun j => L j \ F_full)
    (2 / ((r - 1 : ℕ) : ℝ)) * (missSet.card : ℝ) - Kg ≤
      (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) := by
  classical
  intro F_full r ψ Zv g Kg missSet
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by dsimp only [r]; omega)
  have hr1_eq : ((r - 1 : ℕ) : ℝ) = ((r : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by dsimp only [r]; omega)]; push_cast; ring
  have hb1_pos : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKg_nn : 0 ≤ Kg := sum_nonneg fun u _ =>
    mul_nonneg (div_nonneg (pbj_coneTiltWeight_pos u).le hZ_pos.le) (pbjRedistG_nonneg D V q Δ b₁ b₂ u)
  set s_late := (Δ + 1) / 2
  set b'₁ := b₁ - s_late
  set D_all := (Icc 1 b₁).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
  set D_main := D_all.filter (fun j => j ≤ b'₁)
  set D_late := D_all.filter (fun j => b'₁ < j)
  -- Helper: every drop-base `j ∈ D_all` satisfies `(L j \ F_full).card ≤ Δ - 1`:
  have hdrop_R_le : ∀ j ∈ D_all, (L j \ F_full).card ≤ Δ - 1 := by
    intro j hj
    obtain ⟨hjI, N', hN'L, hN'fan⟩ := mem_filter.mp hj
    have hN'sub : N' ⊆ L j ∩ F_full := fun w hw => mem_inter.mpr ⟨hN'L hw, mem_parabolicFanN hN'fan hw⟩
    have h1 : (L j \ F_full).card + (L j ∩ F_full).card = (L j).card := by
      have hdj : Disjoint (L j \ F_full) (L j ∩ F_full) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
      have hun : (L j \ F_full) ∪ (L j ∩ F_full) = L j := by
        ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      rw [← card_union_of_disjoint hdj, hun]
    have h2 := hN'fan.2.2.2.1.trans (card_le_card hN'sub)
    have h3 := (clean_card_bounds hC (mem_Icc.mp hjI).1 (by have := (mem_Icc.mp hjI).2; omega)).1
    omega
  -- Late cardinality bound: `(D_late.biUnion (fun j => L j \ F_full)).card ≤ s_late * (Δ - 1)`:
  have hlate_card : (D_late.biUnion (fun j => L j \ F_full)).card ≤ s_late * (Δ - 1) := by
    have hDl_le : D_late.card ≤ s_late := by
      have hsub : D_late ⊆ Icc (b'₁ + 1) b₁ := fun j hj => by
        obtain ⟨hjA, hgt⟩ := mem_filter.mp hj
        exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp (mem_filter.mp hjA).1).2⟩
      have hc := card_le_card hsub
      rw [Nat.card_Icc] at hc; dsimp only [b'₁, s_late] at hc ⊢; omega
    calc (D_late.biUnion (fun j => L j \ F_full)).card
        ≤ ∑ j ∈ D_late, (L j \ F_full).card := card_biUnion_le
      _ ≤ ∑ _j ∈ D_late, (Δ - 1) := sum_le_sum fun j hj => hdrop_R_le j (mem_filter.mp hj).1
      _ = D_late.card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ s_late * (Δ - 1) := Nat.mul_le_mul_right _ hDl_le
  -- Case 1: `D_main = ∅` (only late drops exist!):
  by_cases hDmain_emp : D_main = ∅
  · have hmiss_eq : missSet = D_late.biUnion (fun j => L j \ F_full) := by
      have hDeq : D_all = D_late := by
        ext j; simp only [D_late, mem_filter, iff_self_and]
        intro hjA; by_contra hle
        have : j ∈ D_main := mem_filter.mpr ⟨hjA, by omega⟩
        rw [hDmain_emp] at this; exact notMem_empty j this
      dsimp only [missSet]; rw [← hDeq]
    rw [hmiss_eq]
    have hnum_nat : 2 * (D_late.biUnion (fun j => L j \ F_full)).card ≤ (8 * Δ + 6) * (Δ - 1) := by
      have h2s : 2 * s_late ≤ 8 * Δ + 6 := by dsimp only [s_late]; omega
      calc 2 * (D_late.biUnion (fun j => L j \ F_full)).card
          ≤ 2 * (s_late * (Δ - 1)) := Nat.mul_le_mul_left 2 hlate_card
        _ = (2 * s_late) * (Δ - 1) := by ring
        _ ≤ (8 * Δ + 6) * (Δ - 1) := Nat.mul_le_mul_right _ h2s
    have hnum_R : (2 : ℝ) * ((D_late.biUnion (fun j => L j \ F_full)).card : ℝ) ≤
        (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hnum_nat
    have hdiv := div_le_div_of_nonneg_right hnum_R hr1_pos.le
    have hlhs : (2 / ((r - 1 : ℕ) : ℝ)) * ((D_late.biUnion (fun j => L j \ F_full)).card : ℝ) =
        2 * ((D_late.biUnion (fun j => L j \ F_full)).card : ℝ) / ((r - 1 : ℕ) : ℝ) := by ring
    linarith only [hdiv, hlhs, hKg_nn]
  · -- Case 2: `D_main.Nonempty` — run backward `B_i, Y_i` chain from `j_c := D_main.max'`!
    have hDmain_ne : D_main.Nonempty := nonempty_iff_ne_empty.mpr hDmain_emp
    set j_c := D_main.max' hDmain_ne
    have hjc_mem : j_c ∈ D_main := max'_mem D_main hDmain_ne
    have hjc_le_max : ∀ j ∈ D_main, j ≤ j_c := fun j hj => le_max' D_main j hj
    have hjc1 : 1 ≤ j_c := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjc_mem).1).1).1
    have hjc_b' : j_c ≤ b'₁ := (mem_filter.mp hjc_mem).2
    -- Apply Theorem 3.1' (`strong_at_most_one_back_arc`) on `1..b'₁`:
    have hInvs := strong_at_most_one_back_arc (by omega) (by omega) (by omega) free reg hC
    -- Canonical minimal fan `M_of j` for each `j ∈ D_main`:
    let M_of : ℕ → Finset ℕ := fun j =>
      if h : j ∈ D_main then Classical.choose (mem_filter.mp (mem_filter.mp h).1).2 else ∅
    have hM_spec : ∀ j ∈ D_main, M_of j ⊆ L j ∧ IsMinFanDelta D V q Δ (M_of j) (L (j + 1)) := by
      intro j hj
      dsimp only [M_of]; rw [dite_eq_left hj]
      exact Classical.choose_spec (mem_filter.mp (mem_filter.mp hj).1).2
    let a_of : ℕ → ℕ := fun j => (M_of j).card - (q + 1)
    set M_c := M_of j_c
    have hMc_sub : M_c ⊆ L j_c := (hM_spec j_c hjc_mem).1
    have hMc_fan : IsMinFanDelta D V q Δ M_c (L (j_c + 1)) := (hM_spec j_c hjc_mem).2
    set B_top := M_c.filter (fun w => (outN D M_c w).card = 1)
    let B : ℕ → Finset ℕ := fun i => pbjBackBRec D V L B_top j_c (j_c - i)
    -- Basic properties of `B i` (`1 ≤ i ≤ j_c`):
    have hB_jc : B j_c = B_top := by dsimp only [B]; rw [Nat.sub_self]; rfl
    have hB_step_eq : ∀ i, i < j_c → B i = (L i).filter (fun u => (outN D V u ∩ B (i + 1)).Nonempty) := by
      intro i hi
      dsimp only [B]
      have heq : j_c - i = (j_c - (i + 1)) + 1 := by omega
      rw [heq, pbjBackBRec_succ, show j_c - (j_c - (i + 1) + 1) = i by omega]
    have hB_sub : ∀ i, 1 ≤ i → i ≤ j_c → B i ⊆ L i := by
      intro i hi1 hij
      by_cases heq : i = j_c
      · subst heq; rw [hB_jc]; exact (filter_subset _ M_c).trans hMc_sub
      · rw [hB_step_eq i (by omega)]; exact filter_subset _ _
    have hB_step : ∀ i, 1 ≤ i → i < j_c → ∀ u ∈ B i, (outN D V u ∩ B (i + 1)).Nonempty := by
      intro i _ hij u hu; rw [hB_step_eq i hij] at hu; exact (mem_filter.mp hu).2
    -- Exact backward contraction bound on `(L i \ B i).card`:
    have hY_contract : ∀ d, d < j_c →
        let i := j_c - d
        (L i \ B i).card ≤ 2 * Δ - 1 - ((Icc i j_c).filter (fun k => (L k).card = r - 1)).card := by
      intro d
      induction d with
      | zero =>
        intro _
        dsimp only
        rw [Nat.sub_zero, hB_jc]
        obtain ⟨hV1ge, _, _⟩ := minFanDelta_V1_card_ge (by omega) free hMc_fan
        have hMcle := hMc_fan.2.2.2.2.1
        have hV1sub : B_top ⊆ L j_c := (filter_subset _ M_c).trans hMc_sub
        have hsdiff := card_sdiff_add_card_eq_card hV1sub
        have hLle := (clean_card_bounds hC hjc1 (by omega)).1
        rw [Icc_self]
        by_cases hdrop : (L j_c).card = r - 1
        · rw [filter_singleton, ite_eq_left hdrop, card_singleton]; dsimp only [B_top, r] at *; omega
        · rw [filter_singleton, ite_eq_right hdrop, card_empty]; dsimp only [B_top, r] at *; omega
      | succ d ih =>
        intro hd
        dsimp only
        set i := j_c - (d + 1)
        have hi1 : 1 ≤ i := by dsimp only [i]; omega
        have hi_lt : i < j_c := by dsimp only [i]; omega
        have hi1_eq : i + 1 = j_c - d := by dsimp only [i]; omega
        have hprev := ih (by omega)
        dsimp only at hprev
        rw [← hi1_eq] at hprev
        have hY_eq : L i \ B i = (L i).filter (fun u => Disjoint (outN D V u) (B (i + 1))) := by
          rw [hB_step_eq i hi_lt]
          ext u; simp only [mem_sdiff, mem_filter, not_and, Finset.disjoint_iff_inter_eq_empty,
            Finset.not_nonempty_iff_eq_empty]
          tauto
        have hstep := layer_contraction_clean (B_next := B (i + 1)) (by omega) (by omega) (by omega)
          free reg hC hi1 (by omega) (hInvs i hi1 (by omega))
          (by omega : (L (i + 1) \ B (i + 1)).card ≤ 2 * Δ - 1)
        rw [← hY_eq] at hstep
        have hIcc_ins : Icc i j_c = insert i (Icc (i + 1) j_c) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hi_not : i ∉ Icc (i + 1) j_c := fun h => by have := (mem_Icc.mp h).1; omega
        rw [hIcc_ins, filter_insert]
        by_cases hdrop : (L i).card = r - 1
        · rw [ite_eq_left hdrop, card_insert_of_notMem (fun h => hi_not (mem_filter.mp h).1)]
          dsimp only [r] at hdrop hprev ⊢; omega
        · rw [ite_eq_right hdrop]
          dsimp only [r] at hprev ⊢; omega
    have hY_le_all : ∀ i, 1 ≤ i → i ≤ j_c → (L i \ B i).card ≤ 2 * Δ - 1 := by
      intro i hi1 hij
      have h := hY_contract (j_c - i) (by omega)
      dsimp only at h; rw [show j_c - (j_c - i) = i by omega] at h; omega
    -- Partition `D_main = D_early ⊔ D_act`:
    set D_early := D_main.filter (fun j => s_late + j < Δ + a_of j)
    set D_act := D_main.filter (fun j => Δ + a_of j ≤ s_late + j)
    -- 1. Early cardinality bound:
    have hearly_card : (D_early.biUnion (fun j => L j \ F_full)).card ≤
        ∑ jt ∈ Icc 1 (2 * Δ), (Δ - 1 - (s_late + jt + 1 - Δ)) := by
      have hDe_sub : D_early ⊆ Icc 1 (2 * Δ) := fun j hj => by
        obtain ⟨hjM, hlt⟩ := mem_filter.mp hj
        have h1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).1
        have h2 := (hM_spec j hjM).2.2.2.2.2.1
        have h3 := (hM_spec j hjM).2.2.2.2.1
        dsimp only [a_of, s_late] at hlt
        exact mem_Icc.mpr ⟨h1, by omega⟩
      calc (D_early.biUnion (fun j => L j \ F_full)).card
          ≤ ∑ j ∈ D_early, (L j \ F_full).card := card_biUnion_le
        _ ≤ ∑ j ∈ D_early, (Δ - 1 - (s_late + j + 1 - Δ)) := sum_le_sum fun j hj => by
            obtain ⟨hjM, hlt⟩ := mem_filter.mp hj
            have hsubM : M_of j ⊆ L j ∩ F_full := fun w hw =>
              mem_inter.mpr ⟨(hM_spec j hjM).1 hw, mem_parabolicFanN (hM_spec j hjM).2 hw⟩
            have h1 : (L j \ F_full).card + (L j ∩ F_full).card = (L j).card := by
              have hdj : Disjoint (L j \ F_full) (L j ∩ F_full) :=
                disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
              have hun : (L j \ F_full) ∪ (L j ∩ F_full) = L j := by
                ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
              rw [← card_union_of_disjoint hdj, hun]
            have h2 := card_le_card hsubM
            have h3 := (clean_card_bounds hC (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).1
              (by have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).2; omega)).1
            have h4 := (hM_spec j hjM).2.2.2.2.1
            dsimp only [a_of] at hlt; omega
        _ ≤ ∑ jt ∈ Icc 1 (2 * Δ), (Δ - 1 - (s_late + jt + 1 - Δ)) :=
            sum_le_sum_of_subset hDe_sub
    have hlate_early_2 : 2 * ((D_late.biUnion (fun j => L j \ F_full)).card +
        (D_early.biUnion (fun j => L j \ F_full)).card) ≤ (3 * Δ - 4) * (Δ - 1) := by
      have hel := early_late_R_sum_le hΔ3
      dsimp only at hel; dsimp only [s_late] at hlate_card hearly_card ⊢; omega
    -- 2. Type-2 cardinality bound via `orderEmbOfFin` on `D_main` + `type2_unjump_sum_le`:
    set S_T2 := D_act.biUnion (fun j => (L j \ F_full) ∩ (L j \ B j))
    have hT2_2 : 2 * S_T2.card ≤ 3 * Δ * (Δ - 1) := by
      set m := D_main.card
      let e : Fin m ↪o ℕ := D_main.orderEmbOfFin rfl
      have he_mem : ∀ t : Fin m, e t ∈ D_main := fun t => orderEmbOfFin_mem D_main rfl t
      have hm_pos : 0 < m := card_pos.mpr hDmain_ne
      have he_top : e ⟨m - 1, by omega⟩ = j_c := by
        apply le_antisymm (hjc_le_max _ (he_mem _))
        have hjc_ran : j_c ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hjc_mem
        obtain ⟨t0, ht0⟩ := hjc_ran
        rw [← ht0]
        exact e.monotone (Fin.mk_le_mk.mpr (by omega))
      let f : ℕ → ℕ := fun t =>
        if h : t < m then ((L (e ⟨t, h⟩) \ F_full) ∩ (L (e ⟨t, h⟩) \ B (e ⟨t, h⟩))).card else 0
      have hf_bound : ∀ t < m, f t ≤ min (Δ - 1) (2 * Δ - 1 - (m - 1 - t)) := by
        intro t ht
        dsimp only [f]; rw [dite_eq_left ht]
        set jt := e ⟨t, ht⟩
        have hjtM : jt ∈ D_main := he_mem ⟨t, ht⟩
        have hjt1 : 1 ≤ jt := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjtM).1).1).1
        have hjt_jc : jt ≤ j_c := hjc_le_max jt hjtM
        have h1 : ((L jt \ F_full) ∩ (L jt \ B jt)).card ≤ Δ - 1 :=
          (card_le_card inter_subset_left).trans (hdrop_R_le jt (mem_filter.mp hjtM).1)
        have h2 : ((L jt \ F_full) ∩ (L jt \ B jt)).card ≤ (L jt \ B jt).card :=
          card_le_card inter_subset_right
        have hcon := hY_contract (j_c - jt) (by omega)
        dsimp only at hcon; rw [show j_c - (j_c - jt) = jt by omega] at hcon
        -- Show `m - 1 - t ≤ ((Icc jt j_c).filter (fun k => (L k).card = r - 1)).card`:
        have hcnt_ge : m - 1 - t ≤ ((Icc jt j_c).filter (fun k => (L k).card = r - 1)).card := by
          let gMap : ℕ → ℕ := fun u => if hu : u < m then e ⟨u, hu⟩ + 1 else 0
          have hsub_img : (Ico t (m - 1)).image gMap ⊆
              (Icc jt j_c).filter (fun k => (L k).card = r - 1) := by
            intro k hk
            obtain ⟨u, huI, rfl⟩ := mem_image.mp hk
            obtain ⟨htu, hum⟩ := mem_Ico.mp huI
            have hum' : u < m := by omega
            dsimp only [gMap]; rw [dite_eq_left hum']
            have heuM : e ⟨u, hum'⟩ ∈ D_main := he_mem ⟨u, hum'⟩
            have hle_jt : jt ≤ e ⟨u, hum'⟩ := e.monotone (Fin.mk_le_mk.mpr htu)
            have hlt_jc : e ⟨u, hum'⟩ < j_c := by
              rw [← he_top]; exact e.strictMono (Fin.mk_lt_mk.mpr hum)
            have hmf : HasMinFanDelta D V q Δ (L (e ⟨u, hum'⟩)) (L (e ⟨u, hum'⟩ + 1)) :=
              (mem_filter.mp (mem_filter.mp heuM).1).2
            obtain ⟨_, _, hfan⟩ := hmf
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hfan.2.2.2.2.2.1⟩
          have hinj_g : Set.InjOn gMap (Ico t (m - 1) : Set ℕ) := by
            intro u1 hu1 u2 hu2 heq
            have h1' : u1 < m := by have := (mem_Ico.mp hu1).2; omega
            have h2' : u2 < m := by have := (mem_Ico.mp hu2).2; omega
            dsimp only [gMap] at heq; rw [dite_eq_left h1', dite_eq_left h2'] at heq
            have heq' : e ⟨u1, h1'⟩ = e ⟨u2, h2'⟩ := by omega
            exact congrArg Fin.val (e.injective heq')
          have hc := card_le_card hsub_img
          rw [card_image_of_injOn hinj_g, Nat.card_Ico] at hc; exact hc
        omega
      have hT2_le_sum : S_T2.card ≤ ∑ t ∈ range m, f t := by
        have hsub_sum : ∑ j ∈ D_act, ((L j \ F_full) ∩ (L j \ B j)).card ≤
            ∑ j ∈ D_main, ((L j \ F_full) ∩ (L j \ B j)).card :=
          sum_le_sum_of_subset (filter_subset _ D_main)
        have hbij_D : ∑ j ∈ D_main, ((L j \ F_full) ∩ (L j \ B j)).card = ∑ t ∈ range m, f t := by
          have hex_e : ∀ j ∈ D_main, ∃ t : Fin m, e t = j := fun j hj => by
            have : j ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hj
            exact this
          refine sum_bij (fun j hj => (Classical.choose (hex_e j hj)).1) ?_ ?_ ?_ ?_
          · intro j hj; exact mem_range.mpr (Classical.choose (hex_e j hj)).2
          · intro j1 h1 j2 h2 heq
            have hs1 := Classical.choose_spec (hex_e j1 h1)
            have hs2 := Classical.choose_spec (hex_e j2 h2)
            rw [← hs1, ← hs2]; congr 1; exact Fin.ext heq
          · intro t ht
            have htm : t < m := mem_range.mp ht
            refine ⟨e ⟨t, htm⟩, he_mem ⟨t, htm⟩, ?_⟩
            have hs := Classical.choose_spec (hex_e (e ⟨t, htm⟩) (he_mem ⟨t, htm⟩))
            exact congrArg Fin.val (e.injective hs)
          · intro j hj
            set t' := Classical.choose (hex_e j hj)
            have hs : e t' = j := Classical.choose_spec (hex_e j hj)
            dsimp only [f]; rw [dite_eq_left t'.2]
            have hfin : (⟨t'.1, t'.2⟩ : Fin m) = t' := rfl
            rw [hfin, hs]
        calc S_T2.card ≤ ∑ j ∈ D_act, ((L j \ F_full) ∩ (L j \ B j)).card := card_biUnion_le
          _ ≤ ∑ j ∈ D_main, ((L j \ F_full) ∩ (L j \ B j)).card := hsub_sum
          _ = ∑ t ∈ range m, f t := hbij_D
      have htri := type2_unjump_sum_le (Δ := Δ) (c := m) (f := f) (by omega) hf_bound
      omega
    -- 3. Type-1 pullback gap bound (`T1 j := (L j \ F_full) ∩ B j` for `j ∈ D_act`):
    let T1 : ℕ → Finset ℕ := fun j => (L j \ F_full) ∩ B j
    have hT1_jc_emp : T1 j_c = ∅ := by
      ext z; simp only [T1, mem_inter, mem_sdiff, notMem_empty, iff_false, not_and]
      intro hz hzB
      rw [hB_jc] at hzB
      exact hz.2 (mem_parabolicFanN hMc_fan (mem_filter.mp hzB).1)
    have hT1_per_layer : ∀ j ∈ D_act.erase j_c,
        ∑ z ∈ T1 j, (2 / ((r - 1 : ℕ) : ℝ) - g z / Zv) ≤
          (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
      intro j hjE
      have hj_ne_jc : j ≠ j_c := (mem_erase.mp hjE).1
      have hjAct : j ∈ D_act := mem_of_mem_erase hjE
      obtain ⟨hjM, hact⟩ := mem_filter.mp hjAct
      have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hjM).1).1).1
      have hj_lt_jc : j < j_c := lt_of_le_of_ne (hjc_le_max j hjM) hj_ne_jc
      obtain ⟨hMj_sub, hMj_fan⟩ := hM_spec j hjM
      obtain ⟨yOpt, hySpec, hT0_clean, hT0_ystar⟩ := hInvs j hj1 (by omega)
      -- Acyclic `R₀ := (L j \ M_of j).filter (≠ yOpt)`: every `z ∈ R₀` reaches `M_of j` inside `R₀ ∪ M_of j`!
      set R₀ := (L j \ M_of j).filter (fun z => ∀ y, yOpt = some y → z ≠ y)
      have hR0_dj : Disjoint R₀ (M_of j) :=
        disjoint_sdiff_self_left.mono_left (filter_subset _ _)
      have hR0_step : ∀ w ∈ R₀, (outN D (R₀ ∪ M_of j) w).Nonempty := by
        intro w hw
        obtain ⟨hwSD, hwNotY⟩ := mem_filter.mp hw
        have hwL : w ∈ L j := (mem_sdiff.mp hwSD).1
        obtain ⟨hnoBack, hnoY⟩ := hT0_clean w hwL hwNotY
        have hsplit : outN D V w ⊆ outN D (R₀ ∪ M_of j) w ∪ L (j + 1) := by
          intro u hu
          have hst := hC.stepL j hj1 (by omega) w hwL hu
          obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hst
          obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
          by_cases hib : i ≤ j - 1
          · exact (disjoint_left.mp hnoBack hu
              (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hib⟩, hui⟩)).elim
          · by_cases hieq : i = j
            · have huL : u ∈ L j := hieq ▸ hui
              by_cases huM : u ∈ M_of j
              · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ huM, (mem_outN.mp hu).2⟩)
              · refine mem_union_left _ (mem_outN.mpr ⟨mem_union_left _
                  (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huL, huM⟩, fun y' hy' => ?_⟩), (mem_outN.mp hu).2⟩)
                intro huy'; rw [huy'] at hu; exact hnoY y' hy' (mem_outN.mp hu).2
            · have hi1eq : i = j + 1 := by omega
              exact mem_union_right _ (hi1eq ▸ hui)
        have hc := (reg w (hC.sub j hj1 (by omega) hwL)).ge.trans
          ((card_le_card hsplit).trans (card_union_le _ _))
        have hTcard := hMj_fan.2.2.2.2.2.1
        exact card_pos.mp (by omega)
      have hR0_le : R₀.card ≤ Δ - 1 - a_of j := by
        have h1 : R₀.card ≤ (L j \ M_of j).card := card_le_card (filter_subset _ _)
        have h2 := card_sdiff_add_card_eq_card hMj_sub
        have h3 := (clean_card_bounds hC hj1 (by omega)).1
        have h4 := hMj_fan.2.2.2.1
        dsimp only [a_of]; omega
      have hR0_reach : ∀ w ∈ R₀, ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) w m l := by
        have hbad_emp : R₀.filter (fun w => ¬ ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) w m l) = ∅ := by
          by_contra hne
          set Bad := R₀.filter (fun w => ¬ ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) w m l)
          have hBadV : Bad ⊆ V := ((filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset)).trans
            (hC.sub j hj1 (by omega))
          obtain ⟨s0, hs0B, hs0sink⟩ := exists_sink (free.mono_set hBadV)
            (nonempty_iff_ne_empty.mpr hne) (by have : Bad.card ≤ R₀.card := card_le_card (filter_subset _ R₀); omega)
          obtain ⟨hs0R0, hs0No⟩ := mem_filter.mp hs0B
          obtain ⟨u, hu⟩ := hR0_step s0 hs0R0
          obtain ⟨huRM, hs0u⟩ := mem_outN.mp hu
          rcases mem_union.mp huRM with huR0 | huM
          · by_cases huB : u ∈ Bad
            · exact hs0sink u huB hs0u
            · have huYes : ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) u m l := by
                by_contra hno; exact huB (mem_filter.mpr ⟨huR0, hno⟩)
              obtain ⟨l, hl1, m, hmM, wk⟩ := huYes
              exact hs0No ⟨l + 1, by omega, m, hmM, .step (mem_union_left _ huR0) hs0u wk⟩
          · exact hs0No ⟨1, le_rfl, u, huM, .step (mem_union_right _ huM) hs0u (.refl u)⟩
        intro w hw
        by_contra hno
        have : w ∈ R₀.filter (fun u => ¬ ∃ l, 1 ≤ l ∧ ∃ m ∈ M_of j, Walk D (R₀ ∪ M_of j) u m l) :=
          mem_filter.mpr ⟨hw, hno⟩
        rw [hbad_emp] at this; exact notMem_empty w this
      let d₀ : ℕ → ℕ := fun w => if hw : w ∈ R₀ then Nat.find (hR0_reach w hw) else 0
      obtain ⟨hd0_le, hd0_sum⟩ := acyclic_reach_dist_sum_le R₀.card R₀ rfl hR0_dj hR0_reach d₀
        (fun w hw => by
          have hsp := Nat.find_spec (hR0_reach w hw)
          refine ⟨by dsimp only [d₀]; rw [dite_eq_left hw]; exact hsp.1,
            by dsimp only [d₀]; rw [dite_eq_left hw]; exact hsp.2,
            fun l hl1 hlt m hmM wk => ?_⟩
          dsimp only [d₀] at hlt; rw [dite_eq_left hw] at hlt
          exact Nat.find_min (hR0_reach w hw) hlt ⟨hl1, m, hmM, wk⟩)
      -- Pointwise gap bound for every `z ∈ T1 j ∩ R₀` (`z ≠ y*`):
      have hgap_R0 : ∀ z ∈ T1 j ∩ R₀,
          2 / ((r - 1 : ℕ) : ℝ) - g z / Zv ≤
            ((2 * d₀ z + Δ + 10 : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
        intro z hz
        obtain ⟨hzT1, hzR0⟩ := mem_inter.mp hz
        obtain ⟨hzSD, hzB⟩ := mem_inter.mp hzT1
        obtain ⟨hzL, hzNotF⟩ := mem_sdiff.mp hzSD
        have hzNotM : z ∉ M_of j := (mem_sdiff.mp (mem_filter.mp hzR0).1).2
        have hsp := Nat.find_spec (hR0_reach z hzR0)
        have hd0_eq : d₀ z = Nat.find (hR0_reach z hzR0) := by dsimp only [d₀]; rw [dite_eq_left hzR0]
        obtain ⟨m₀, hm0M, wk0⟩ := hsp.2
        have hRMV : R₀ ∪ M_of j ⊆ V := union_subset
          (((filter_subset _ _).trans sdiff_subset).trans (hC.sub j hj1 (by omega))) hMj_fan.1
        have hkd_le : d₀ z ≤ Δ - 1 - a_of j := (hd0_le z hzR0).trans hR0_le
        have hd0_ge1 : 1 ≤ d₀ z := by rw [hd0_eq]; exact hsp.1
        have hLpsi_z := pbj_type1_z_Lpsi_ge (k := d₀ z) hq65 hΔ3 hlin h6Δ hwedge hb1 hb2 free reg hC hj1
          hj_lt_jc hjc_b' (fun i hi1 hij => hInvs i hi1 (by omega))
          hMj_sub hMj_fan hMc_sub hMc_fan
          (fun i hi1 hij => hB_sub i (by omega) hij) hB_jc
          (fun i hi1 hij => hY_le_all i (by omega) hij)
          (fun i hi1 hij => hB_step i (by omega) hij)
          hzL hzNotM hzB hzNotF hm0M hd0_ge1 (by omega)
          (by rw [hd0_eq]; exact wk0.mono hRMV)
          (by dsimp only [a_of, b'₁, s_late] at hact hkd_le hjc_b' ⊢; omega)
        have hg_eq : g z = max 0 (pbjLpsi D V q Δ b₁ b₂ z - 2) := by
          dsimp only [g, pbjRedistG]; rw [ite_eq_right hzNotF]
        rw [hg_eq, hr1_eq]
        have hgap := type1_pullback_gap_le (bR := (b₁ : ℝ)) (rR := ((r : ℕ) : ℝ)) (Zv := Zv)
          (Lval := pbjLpsi D V q Δ b₁ b₂ z - 2) (gapN := ((2 * d₀ z + Δ + 4 : ℕ) : ℝ))
          (by exact_mod_cast (show 1 ≤ b₁ by omega))
          (by exact_mod_cast (show 2 * b₁ < r by dsimp only [r]; omega))
          hZ_pos hZ_hi (Nat.cast_nonneg _) (by push_cast; linarith)
        have hnum_eq : ((2 * d₀ z + Δ + 4 : ℕ) : ℝ) + 6 = ((2 * d₀ z + Δ + 10 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hnum_eq] at hgap; exact hgap
      -- Split on whether `yOpt = some y*` with `y* ∈ T1 j`:
      by_cases hyIn : ∃ yStar, yOpt = some yStar ∧ yStar ∈ T1 j
      · obtain ⟨yStar, hyEq, hyT1⟩ := hyIn
        have hT1_eq : T1 j = insert yStar (T1 j ∩ R₀) := by
          ext z; simp only [mem_insert, mem_inter]
          constructor
          · intro hz
            by_cases hzy : z = yStar
            · exact Or.inl hzy
            · right; refine ⟨hz, mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,
                fun hm => (mem_sdiff.mp (mem_inter.mp hz).1).2 (mem_parabolicFanN hMj_fan hm)⟩,
                fun y' hy' => by rw [hyEq] at hy'; cases hy'; exact hzy⟩⟩
          · rintro (rfl | ⟨hz, _⟩) <;> assumption
        have hyNotR0 : yStar ∉ T1 j ∩ R₀ := fun h =>
          (mem_filter.mp (mem_inter.mp h).2).2 yStar hyEq rfl
        -- `y* ∈ L j \ M_of j`, so `R₀.card ≤ Δ - 2`!
        have hR0_le2 : R₀.card ≤ Δ - 2 := by
          have hySD : yStar ∈ L j \ M_of j := mem_sdiff.mpr
            ⟨(mem_sdiff.mp (mem_inter.mp hyT1).1).1,
              fun hm => (mem_sdiff.mp (mem_inter.mp hyT1).1).2 (mem_parabolicFanN hMj_fan hm)⟩
          have hsubE : R₀ ⊆ (L j \ M_of j).erase yStar := fun w hw =>
            mem_erase.mpr ⟨(mem_filter.mp hw).2 yStar hyEq, (mem_filter.mp hw).1⟩
          have hc1 := card_le_card hsubE
          rw [card_erase_of_mem hySD] at hc1
          have h2 := card_sdiff_add_card_eq_card hMj_sub
          have h3 := (clean_card_bounds hC hj1 (by omega)).1
          have h4 := hMj_fan.2.2.2.1
          omega
        -- Gap bound on `y*`:
        obtain ⟨hj2, _, hy_fwd, hbi⟩ := hT0_ystar yStar hyEq
        have hyL : yStar ∈ L j := (hySpec yStar hyEq).1
        have hyNotF : yStar ∉ F_full := (mem_sdiff.mp (mem_inter.mp hyT1).1).2
        have hLpsi_y := pbj_type1_ystar_Lpsi_ge hq65 hΔ3 hlin hwedge hb1 hb2 free reg hC hj2
          (by omega) hMj_sub hMj_fan hyL hyNotF hy_fwd hbi
        have hgy_eq : g yStar = max 0 (pbjLpsi D V q Δ b₁ b₂ yStar - 2) := by
          dsimp only [g, pbjRedistG]; rw [ite_eq_right hyNotF]
        have hgap_y : 2 / ((r - 1 : ℕ) : ℝ) - g yStar / Zv ≤
            ((3 * Δ + 6 : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
          rw [hgy_eq, hr1_eq]
          have hgap := type1_pullback_gap_le (bR := (b₁ : ℝ)) (rR := ((r : ℕ) : ℝ)) (Zv := Zv)
            (Lval := pbjLpsi D V q Δ b₁ b₂ yStar - 2) (gapN := ((3 * Δ : ℕ) : ℝ))
            (by exact_mod_cast (show 1 ≤ b₁ by omega))
            (by exact_mod_cast (show 2 * b₁ < r by dsimp only [r]; omega))
            hZ_pos hZ_hi (Nat.cast_nonneg _) (by push_cast; linarith)
          have hnum_eq : ((3 * Δ : ℕ) : ℝ) + 6 = ((3 * Δ + 6 : ℕ) : ℝ) := by push_cast; ring
          rw [hnum_eq] at hgap; exact hgap
        -- Sum over `insert y* (T1 j ∩ R₀)`:
        have hsum_nat : (3 * Δ + 6) + ∑ z ∈ R₀, (2 * d₀ z + Δ + 10) ≤ (2 * Δ + 10) * (Δ - 1) := by
          have h1 : ∑ z ∈ R₀, (2 * d₀ z + Δ + 10) =
              2 * (∑ z ∈ R₀, d₀ z) + R₀.card * (Δ + 10) := by
            have hpt : ∀ z ∈ R₀, 2 * d₀ z + Δ + 10 = 2 * d₀ z + (Δ + 10) := fun _ _ => by omega
            rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
          rw [h1]
          have h2 : R₀.card * (R₀.card + 1) ≤ (Δ - 2) * (Δ - 1) :=
            Nat.mul_le_mul hR0_le2 (by omega)
          have h3 : R₀.card * (Δ + 10) ≤ (Δ - 2) * (Δ + 10) :=
            Nat.mul_le_mul_right _ hR0_le2
          have h4 : (3 * Δ + 6) + (Δ - 2) * (Δ - 1) + (Δ - 2) * (Δ + 10) ≤ (2 * Δ + 10) * (Δ - 1) := by
            zify [show 1 ≤ Δ by omega, show 2 ≤ Δ by omega]; nlinarith
          omega
        rw [hT1_eq, sum_insert hyNotR0]
        have hsum_R0 : ∑ z ∈ T1 j ∩ R₀, (2 / ((r - 1 : ℕ) : ℝ) - g z / Zv) ≤
            ((∑ z ∈ R₀, (2 * d₀ z + Δ + 10) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
          calc ∑ z ∈ T1 j ∩ R₀, (2 / ((r - 1 : ℕ) : ℝ) - g z / Zv)
              ≤ ∑ z ∈ T1 j ∩ R₀, ((2 * d₀ z + Δ + 10 : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) :=
                sum_le_sum hgap_R0
            _ = (∑ z ∈ T1 j ∩ R₀, ((2 * d₀ z + Δ + 10 : ℕ) : ℝ)) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) :=
                (sum_div _ _ _).symm
            _ ≤ (∑ z ∈ R₀, ((2 * d₀ z + Δ + 10 : ℕ) : ℝ)) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right
                  (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => Nat.cast_nonneg _)
                  (by positivity)
            _ = ((∑ z ∈ R₀, (2 * d₀ z + Δ + 10) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
                rw [Nat.cast_sum]
        have htot_R : (((3 * Δ + 6) + ∑ z ∈ R₀, (2 * d₀ z + Δ + 10) : ℕ) : ℝ) ≤
            (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
        have hdiv := div_le_div_of_nonneg_right htot_R (by positivity : (0 : ℝ) ≤ (b₁ : ℝ) * ((r - 1 : ℕ) : ℝ))
        rw [Nat.cast_add, add_div] at hdiv
        linarith only [hgap_y, hsum_R0, hdiv]
      · -- No `y* ∈ T1 j`: `T1 j ⊆ R₀` (`R₀.card ≤ Δ - 1`)!
        have hT1_sub_R0 : T1 j ⊆ R₀ := fun z hz => by
          refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1,
            fun hm => (mem_sdiff.mp (mem_inter.mp hz).1).2 (mem_parabolicFanN hMj_fan hm)⟩,
            fun y' hy' heq => hyIn ⟨y', hy', heq ▸ hz⟩⟩
        have hT1_eq : T1 j ∩ R₀ = T1 j := inter_eq_left.mpr hT1_sub_R0
        have hsum_nat : ∑ z ∈ R₀, (2 * d₀ z + Δ + 10) ≤ (2 * Δ + 10) * (Δ - 1) := by
          have h1 : ∑ z ∈ R₀, (2 * d₀ z + Δ + 10) =
              2 * (∑ z ∈ R₀, d₀ z) + R₀.card * (Δ + 10) := by
            have hpt : ∀ z ∈ R₀, 2 * d₀ z + Δ + 10 = 2 * d₀ z + (Δ + 10) := fun _ _ => by omega
            rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
          rw [h1]
          have hR0_le1 : R₀.card ≤ Δ - 1 := by omega
          have h2 : R₀.card * (R₀.card + 1) ≤ (Δ - 1) * Δ := Nat.mul_le_mul hR0_le1 (by omega)
          have h3 : R₀.card * (Δ + 10) ≤ (Δ - 1) * (Δ + 10) := Nat.mul_le_mul_right _ hR0_le1
          have h4 : (Δ - 1) * Δ + (Δ - 1) * (Δ + 10) = (2 * Δ + 10) * (Δ - 1) := by
            zify [show 1 ≤ Δ by omega]; ring
          omega
        calc ∑ z ∈ T1 j, (2 / ((r - 1 : ℕ) : ℝ) - g z / Zv)
            ≤ ∑ z ∈ T1 j, ((2 * d₀ z + Δ + 10 : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) :=
              sum_le_sum fun z hz => hgap_R0 z (by rw [hT1_eq]; exact hz)
          _ = (∑ z ∈ T1 j, ((2 * d₀ z + Δ + 10 : ℕ) : ℝ)) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) :=
              (sum_div _ _ _).symm
          _ ≤ (∑ z ∈ R₀, ((2 * d₀ z + Δ + 10 : ℕ) : ℝ)) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right
                (sum_le_sum_of_subset_of_nonneg hT1_sub_R0 fun _ _ _ => Nat.cast_nonneg _)
                (by positivity)
          _ ≤ (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
              have hR : (∑ z ∈ R₀, ((2 * d₀ z + Δ + 10 : ℕ) : ℝ)) ≤
                  (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) := by
                have : ((∑ z ∈ R₀, (2 * d₀ z + Δ + 10) : ℕ) : ℝ) ≤
                    (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
                rw [Nat.cast_sum] at this; exact this
              exact div_le_div_of_nonneg_right hR (by positivity)
    -- Sum Type-1 gaps across `D_act.erase j_c` (size `≤ b₁`) and bound `∑ g z / Zv ≤ Kg`:
    set S_T1 := (D_act.erase j_c).biUnion T1
    have hT1_dj : Set.PairwiseDisjoint (D_act.erase j_c : Set ℕ) T1 := fun i hi j hj hne => by
      have hiI := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hi)).1).1).1
      have hjI := mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hj)).1).1).1
      exact (hC.disj i j hiI.1 (by omega) hjI.1 (by omega) hne).mono
        (inter_subset_left.trans sdiff_subset) (inter_subset_left.trans sdiff_subset)
    have hT1_sub_punc : S_T1 ⊆ puncture D V v b₁ :=
      biUnion_subset.mpr fun j hj =>
        (inter_subset_left.trans sdiff_subset).trans
          (hL_punc j (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hj)).1).1).1).1
            (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hj)).1).1).1).2)
    have hT1_Kg : ∑ z ∈ S_T1, g z / Zv ≤ Kg := by
      have hpt : ∀ z ∈ S_T1, g z / Zv = (ψ z / Zv) * g z := fun z hz => by
        obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hz
        have hzNotF : z ∉ F_full := (mem_sdiff.mp (mem_inter.mp hzj).1).2
        have hψ1 : ψ z = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hzNotF]
        rw [hψ1]; ring
      rw [sum_congr rfl hpt]
      exact sum_le_sum_of_subset_of_nonneg hT1_sub_punc fun u _ _ =>
        mul_nonneg (div_nonneg (pbj_coneTiltWeight_pos u).le hZ_pos.le) (pbjRedistG_nonneg D V q Δ b₁ b₂ u)
    have hDact_card : (D_act.erase j_c).card ≤ b₁ := by
      have hsub : D_act.erase j_c ⊆ Icc 1 b₁ := fun j hj =>
        (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hj)).1).1).1
      have hc := card_le_card hsub; rw [Nat.card_Icc] at hc; omega
    have hT1_gap : (2 / ((r - 1 : ℕ) : ℝ)) * (S_T1.card : ℝ) - Kg ≤
        (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) := by
      have hsum_T1 : (2 / ((r - 1 : ℕ) : ℝ)) * (S_T1.card : ℝ) - ∑ z ∈ S_T1, g z / Zv =
          ∑ j ∈ D_act.erase j_c, ∑ z ∈ T1 j, (2 / ((r - 1 : ℕ) : ℝ) - g z / Zv) := by
        rw [← sum_biUnion hT1_dj, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
      have hle1 : ∑ j ∈ D_act.erase j_c, ∑ z ∈ T1 j, (2 / ((r - 1 : ℕ) : ℝ) - g z / Zv) ≤
          ((D_act.erase j_c).card : ℝ) *
            ((((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ))) := by
        calc _ ≤ ∑ _j ∈ D_act.erase j_c,
                ((((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ))) :=
              sum_le_sum hT1_per_layer
          _ = _ := by rw [sum_const, nsmul_eq_mul]
      have hle2 : ((D_act.erase j_c).card : ℝ) *
            ((((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ))) ≤
          (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) := by
        have h1 : ((D_act.erase j_c).card : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hDact_card
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
          (0 : ℝ) ≤ (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ)))
        have h3 : (b₁ : ℝ) * ((((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((b₁ : ℝ) * ((r - 1 : ℕ) : ℝ))) =
            (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) := by
          field_simp [hb1_pos.ne', hr1_pos.ne']
        linarith only [h2, h3]
      linarith only [hsum_T1, hle1, hle2, hT1_Kg]
    -- 4. Cover `missSet` by `Late ∪ Early ∪ S_T2 ∪ S_T1` and combine all 3 bounds!
    have hmiss_cov : missSet ⊆ (D_late.biUnion (fun j => L j \ F_full) ∪
        D_early.biUnion (fun j => L j \ F_full)) ∪ (S_T2 ∪ S_T1) := by
      intro z hz
      obtain ⟨j, hjA, hzj⟩ := mem_biUnion.mp hz
      by_cases hjb : b'₁ < j
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hjA, hjb⟩, hzj⟩))
      · have hjM : j ∈ D_main := mem_filter.mpr ⟨hjA, by omega⟩
        by_cases hje : s_late + j < Δ + a_of j
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hjM, hje⟩, hzj⟩))
        · have hjAct : j ∈ D_act := mem_filter.mpr ⟨hjM, by omega⟩
          by_cases hzB : z ∈ B j
          · by_cases hj_eq : j = j_c
            · exfalso
              have : z ∈ T1 j_c := mem_inter.mpr ⟨hj_eq ▸ hzj, hj_eq ▸ hzB⟩
              rw [hT1_jc_emp] at this; exact notMem_empty z this
            · exact mem_union_right _ (mem_union_right _
                (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hj_eq, hjAct⟩, mem_inter.mpr ⟨hzj, hzB⟩⟩))
          · exact mem_union_right _ (mem_union_left _
              (mem_biUnion.mpr ⟨j, hjAct, mem_inter.mpr ⟨hzj, mem_sdiff.mpr ⟨(mem_sdiff.mp hzj).1, hzB⟩⟩⟩))
    have hmiss_card_le : missSet.card ≤
        ((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card) + S_T2.card + S_T1.card := by
      have h1 := (card_le_card hmiss_cov).trans (card_union_le _ _)
      have h2 := card_union_le (D_late.biUnion (fun j => L j \ F_full))
        (D_early.biUnion (fun j => L j \ F_full))
      have h3 := card_union_le S_T2 S_T1
      omega
    have hmiss_R : (missSet.card : ℝ) ≤
        (((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ) + (S_T1.card : ℝ) := by
      exact_mod_cast hmiss_card_le
    have hpart12_nat : 2 * (((D_late.biUnion (fun j => L j \ F_full)).card +
        (D_early.biUnion (fun j => L j \ F_full)).card) + S_T2.card) ≤ (6 * Δ - 4) * (Δ - 1) := by
      have hid : (3 * Δ - 4) * (Δ - 1) + 3 * Δ * (Δ - 1) = (6 * Δ - 4) * (Δ - 1) := by
        zify [show 1 ≤ Δ by omega, show 4 ≤ 3 * Δ by omega, show 4 ≤ 6 * Δ by omega]; ring
      omega
    have hpart12_R : (2 / ((r - 1 : ℕ) : ℝ)) *
        ((((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) ≤
        (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) := by
      have hnum : (2 : ℝ) * ((((D_late.biUnion (fun j => L j \ F_full)).card +
          (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) ≤
          (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) := by
        have hcast : ((2 * (((D_late.biUnion (fun j => L j \ F_full)).card +
            (D_early.biUnion (fun j => L j \ F_full)).card) + S_T2.card) : ℕ) : ℝ) ≤
            (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hpart12_nat
        push_cast at hcast ⊢; linarith
      have hdiv := div_le_div_of_nonneg_right hnum hr1_pos.le
      have hlhs : (2 / ((r - 1 : ℕ) : ℝ)) *
          ((((D_late.biUnion (fun j => L j \ F_full)).card +
            (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) =
          2 * ((((D_late.biUnion (fun j => L j \ F_full)).card +
            (D_early.biUnion (fun j => L j \ F_full)).card : ℕ) : ℝ) + (S_T2.card : ℝ)) /
            ((r - 1 : ℕ) : ℝ) := by ring
      linarith only [hdiv, hlhs]
    have hmul_miss := mul_le_mul_of_nonneg_left hmiss_R (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
    have hcomb_num : (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) + (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) =
        (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) := by
      have hnat : (6 * Δ - 4) * (Δ - 1) + (2 * Δ + 10) * (Δ - 1) = (8 * Δ + 6) * (Δ - 1) := by
        zify [show 1 ≤ Δ by omega, show 4 ≤ 6 * Δ by omega]; ring
      exact_mod_cast hnat
    have hadd_div : (((6 * Δ - 4) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) +
        (((2 * Δ + 10) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) =
        (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ) := by
      rw [← add_div, hcomb_num]
    linarith only [hmul_miss, hpart12_R, hT1_gap, hadd_div]

/-- Canonical minimal-fan witness `N₀` for `v ∈ parabolicFanN D V q Δ`. -/
noncomputable def pbjFanN (D : CH.Digraph) (V : Finset ℕ) (q Δ v : ℕ) : Finset ℕ := by
  classical
  exact if h : v ∈ parabolicFanN D V q Δ then Classical.choose (mem_filter.mp h).2 else ∅

/-- Canonical minimal-fan collar `T₀` for `v ∈ parabolicFanN D V q Δ`. -/
noncomputable def pbjFanT (D : CH.Digraph) (V : Finset ℕ) (q Δ v : ℕ) : Finset ℕ := by
  classical
  exact if h : v ∈ parabolicFanN D V q Δ then
    Classical.choose (Classical.choose_spec (mem_filter.mp h).2) else ∅

theorem pbjFan_spec {D : CH.Digraph} {V : Finset ℕ} {q Δ v : ℕ}
    (hv : v ∈ parabolicFanN D V q Δ) :
    IsMinFanDelta D V q Δ (pbjFanN D V q Δ v) (pbjFanT D V q Δ v) ∧ v ∈ pbjFanN D V q Δ v := by
  classical
  dsimp only [pbjFanN, pbjFanT]
  rw [dite_eq_left hv, dite_eq_left hv]
  exact Classical.choose_spec (Classical.choose_spec (mem_filter.mp hv).2)

/-- Canonical layer system `pbjLayer D V q Δ v`: `bfs D V v` on non-fans, `setLayer2 D V (outN D T₀ v)` on fans. -/
noncomputable def pbjLayer (D : CH.Digraph) (V : Finset ℕ) (q Δ v : ℕ) : ℕ → Finset ℕ := by
  classical
  exact if v ∈ parabolicFanN D V q Δ then
    setLayer2 D V (outN D (pbjFanT D V q Δ v) v)
  else bfs D V v

/-- **Clean Vertex Predicate (`IsCleanV0`):**
Uniformly covers BOTH clean non-fan vertices (`L = bfs D V v`, `shift = 0`) AND clean fan vertices
(`L = setLayer2 D V (outN D T₀ v)`, `shift = k_v ≤ Δ`, `|P(v, b₁)| ≤ (b₁ + 1) * r - 2`). -/
def IsCleanV0 (D : CH.Digraph) (V : Finset ℕ) (q Δ b₁ v : ℕ) : Prop :=
  (v ∉ parabolicFanN D V q Δ ∧ IsCleanLayerSystem D V q Δ b₁ 0 (bfs D V v)) ∨
  (v ∈ parabolicFanN D V q Δ ∧ (puncture D V v b₁).card ≤ (b₁ + 1) * (q + Δ) - 2 ∧
    IsCleanLayerSystem D V q Δ b₁ (outN D (pbjFanN D V q Δ v) v).card
      (setLayer2 D V (outN D (pbjFanT D V q Δ v) v)))

/-- Canonical `b₁`-layer drop-base indicator `d₁(v) ∈ {0, 1}` on `pbjLayer D V q Δ v`. -/
noncomputable def pbjDropB (D : CH.Digraph) (V : Finset ℕ) (q Δ b₁ v : ℕ) : ℝ := by
  classical
  exact if HasMinFanDelta D V q Δ (pbjLayer D V q Δ v b₁) (pbjLayer D V q Δ v (b₁ + 1)) then 1 else 0

private theorem clean_layer_total_card {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ}
    (hr1 : 1 ≤ q + Δ)
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (s : ℕ) (hs1 : 1 ≤ s) (hsb : s ≤ b₁ + 1) :
    ((Icc 1 s).biUnion L).card = (q + Δ) * s - shift - layerFanDeltaCount D V q Δ L s := by
  classical
  have hdj : Set.PairwiseDisjoint (Icc 1 s : Set ℕ) L := fun i hi j hj hne =>
    hC.disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  rw [card_biUnion hdj]
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    rw [Icc_self, sum_singleton, hC.hL1, layerFanDeltaCount_one, Nat.mul_one, Nat.sub_zero]
  · have hIcc : Icc 1 s = insert 1 (Icc 2 s) := by ext i; simp only [mem_Icc, mem_insert]; omega
    have h1not : 1 ∉ Icc 2 s := fun h => by have := (mem_Icc.mp h).1; omega
    rw [hIcc, sum_insert h1not, hC.hL1]
    obtain ⟨hrest, hcle⟩ := layer_Icc_card_eq_sub_drops hr1 hC (a := 2) (b := s) le_rfl (by omega) hsb
    have hdj2 : Set.PairwiseDisjoint (Icc 2 s : Set ℕ) L := fun i hi j hj hne =>
      hC.disj i j (by have := (mem_Icc.mp hi).1; omega) (by have := (mem_Icc.mp hi).2; omega)
        (by have := (mem_Icc.mp hj).1; omega) (by have := (mem_Icc.mp hj).2; omega) hne
    rw [card_biUnion hdj2] at hrest
    have hfc_eq : ((Icc (2 - 1) (s - 1)).filter (fun i => HasMinFanDelta D V q Δ (L i) (L (i + 1)))).card =
        layerFanDeltaCount D V q Δ L s := rfl
    rw [hfc_eq] at hrest hcle
    have hmul : (q + Δ) * s = (q + Δ) + (s - 2 + 1) * (q + Δ) := by
      have : s = 1 + (s - 2 + 1) := by omega
      conv_lhs => rw [this, Nat.mul_add, Nat.mul_one, Nat.mul_comm (q + Δ)]
    have hshift := hC.hshift
    have hsub : layerFanDeltaCount D V q Δ L s ≤ (s - 2 + 1) * (q + Δ) := by
      calc layerFanDeltaCount D V q Δ L s ≤ s - 2 + 1 := hcle
        _ = (s - 2 + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (s - 2 + 1) * (q + Δ) := Nat.mul_le_mul_left _ hr1
    rw [hrest, hmul]; omega

open Classical in
private theorem clean_layer_fan_plus_miss {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ shift : ℕ}
    {L : ℕ → Finset ℕ}
    (hC : IsCleanLayerSystem D V q Δ b₁ shift L)
    (_h1_ge : 1 ≤ b₁) (hshift_le_r : shift ≤ q + Δ) :
    let F_full := parabolicFanN D V q Δ
    let D_all := (Icc 1 b₁).filter (fun j => HasMinFanDelta D V q Δ (L j) (L (j + 1)))
    let missSet := D_all.biUnion (fun j => L j \ F_full)
    (q + Δ - 1) * layerFanDeltaCount D V q Δ L (b₁ + 1) ≤
      ((Icc 1 b₁).biUnion L ∩ F_full).card + missSet.card + (if shift = 0 then 0 else shift - 1) := by
  classical
  intro F_full D_all missSet
  have hfc_eq : D_all.card = layerFanDeltaCount D V q Δ L (b₁ + 1) := by
    dsimp only [D_all]; unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
  have hdjF : Set.PairwiseDisjoint (D_all : Set ℕ) (fun j => L j ∩ F_full) := fun i hi j hj hne =>
    (hC.disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
      (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
      inter_subset_left inter_subset_left
  have hdjM : Set.PairwiseDisjoint (D_all : Set ℕ) (fun j => L j \ F_full) := fun i hi j hj hne =>
    (hC.disj i j (mem_Icc.mp (mem_filter.mp hi).1).1 (by have := (mem_Icc.mp (mem_filter.mp hi).1).2; omega)
      (mem_Icc.mp (mem_filter.mp hj).1).1 (by have := (mem_Icc.mp (mem_filter.mp hj).1).2; omega) hne).mono
      sdiff_subset sdiff_subset
  have hF_sub : D_all.biUnion (fun j => L j ∩ F_full) ⊆ (Icc 1 b₁).biUnion L ∩ F_full := fun x hx => by
    obtain ⟨j, hjD, hxj⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, (mem_filter.mp hjD).1, (mem_inter.mp hxj).1⟩,
      (mem_inter.mp hxj).2⟩
  have hsum_F : ∑ j ∈ D_all, (L j ∩ F_full).card ≤ ((Icc 1 b₁).biUnion L ∩ F_full).card := by
    rw [← card_biUnion hdjF]; exact card_le_card hF_sub
  have hsum_M : ∑ j ∈ D_all, (L j \ F_full).card = missSet.card := (card_biUnion hdjM).symm
  have hpt : ∀ j ∈ D_all, q + Δ - 1 ≤ (L j ∩ F_full).card + (L j \ F_full).card +
      (if j = 1 then (if shift = 0 then 0 else shift - 1) else 0) := by
    intro j hjD
    have hsplit : (L j ∩ F_full).card + (L j \ F_full).card = (L j).card := by
      have hdj : Disjoint (L j ∩ F_full) (L j \ F_full) :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have hun : (L j ∩ F_full) ∪ (L j \ F_full) = L j := by
        ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      rw [← card_union_of_disjoint hdj, hun]
    rw [hsplit]
    by_cases hj1 : j = 1
    · subst hj1; rw [ite_eq_left rfl, hC.hL1]; split_ifs <;> omega
    · rw [ite_eq_right hj1, add_zero]
      have hjI := mem_Icc.mp (mem_filter.mp hjD).1
      exact (clean_card_bounds hC hjI.1 (by omega)).2 (by omega)
  have hsum := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, Nat.mul_comm, hfc_eq, sum_add_distrib, sum_add_distrib] at hsum
  have hite_le : ∑ j ∈ D_all, (if j = 1 then (if shift = 0 then 0 else shift - 1) else 0) ≤
      if shift = 0 then 0 else shift - 1 := by
    by_cases h1 : 1 ∈ D_all
    · rw [sum_ite_eq' D_all 1, ite_eq_left h1]
    · rw [sum_ite_eq' D_all 1, ite_eq_right h1]; exact Nat.zero_le _
  omega

/-- Shared helper bounding `Z(v) ≤ b₁ * (r + 5)` from `(puncture D V v b₁).card ≤ (b₁ + 1) * r - 2`. -/
private theorem pbj_Z_le_b_r_add_5 {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ v : ℕ}
    (hq65 : 65 ≤ q) (hlin : 57 + 4 * Δ ≤ q) (hb1 : b₁ = q / 2)
    (hp_hi : (puncture D V v b₁).card ≤ (b₁ + 1) * (q + Δ) - 2) :
    ∑ u ∈ puncture D V v b₁, coneTiltWeight (q + Δ - 1) (parabolicFanN D V q Δ) u ≤
      (b₁ : ℝ) * (((q + Δ : ℕ) : ℝ) + 5) := by
  set r := q + Δ
  set F_full := parabolicFanN D V q Δ
  set bR : ℝ := (b₁ : ℝ)
  set rR : ℝ := (r : ℝ)
  set r1R : ℝ := ((r - 1 : ℕ) : ℝ)
  have hb1_32 : 32 ≤ b₁ := by omega
  have hr1_eq : r1R = rR - 1 := by
    dsimp only [r1R, rR]; rw [Nat.cast_sub (by dsimp only [r]; omega)]; push_cast; ring
  have hr1_pos : 0 < r1R := Nat.cast_pos.mpr (by dsimp only [r]; omega)
  have hZ_eq := pbj_coneTilt_Z_eq (D := D) (V := V) (F_full := F_full) (r := r - 1) (b₁ := b₁) (v := v)
  have hp_R : ((puncture D V v b₁).card : ℝ) ≤ (bR + 1) * rR - 2 := by
    have h1 : ((puncture D V v b₁).card : ℝ) ≤ (((b₁ + 1) * r - 2 : ℕ) : ℝ) := by exact_mod_cast hp_hi
    have hr_ge : 65 ≤ r := by dsimp only [r]; omega
    have hge2 : 2 ≤ (b₁ + 1) * r := by nlinarith only [hb1_32, hr_ge]
    rw [Nat.cast_sub hge2, Nat.cast_mul, Nat.cast_add] at h1
    dsimp only [bR, rR]; push_cast at h1 ⊢; linarith
  have hF_le : ((puncture D V v b₁ ∩ F_full).card : ℝ) ≤ (bR + 1) * rR - 2 :=
    (by exact_mod_cast card_le_card inter_subset_left :
      ((puncture D V v b₁ ∩ F_full).card : ℝ) ≤ ((puncture D V v b₁).card : ℝ)).trans hp_R
  have h1 : ((puncture D V v b₁).card : ℝ) + (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) ≤
      ((bR + 1) * rR - 2) * (1 + 2 / r1R) := by
    have hm := mul_le_mul_of_nonneg_left hF_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
    linarith only [hp_R, hm]
  have h2 : ((bR + 1) * rR - 2) * (1 + 2 / r1R) ≤ bR * (rR + 5) := by
    have heq : bR * (rR + 5) - ((bR + 1) * rR - 2) * (1 + 2 / r1R) =
        (3 * bR * rR - rR ^ 2 - 5 * bR + rR + 2) / r1R := by
      rw [hr1_eq]; field_simp [show rR - 1 ≠ 0 by linarith]; ring
    have h2r : 2 * rR ≤ 5 * bR := by
      dsimp only [rR, bR, r]; exact_mod_cast (show 2 * (q + Δ) ≤ 5 * b₁ by omega)
    have hr65 : (65 : ℝ) ≤ rR := by dsimp only [rR, r]; exact_mod_cast (show 65 ≤ q + Δ by omega)
    have hbR32 : (32 : ℝ) ≤ bR := by dsimp only [bR]; exact_mod_cast hb1_32
    have hnum : 0 ≤ 3 * bR * rR - rR ^ 2 - 5 * bR + rR + 2 := by
      nlinarith only [h2r, hr65, hbR32]
    have hdiv := div_nonneg hnum hr1_pos.le
    linarith only [heq, hdiv]
  rw [hZ_eq]; exact h1.trans h2

open Classical in
set_option maxHeartbeats 1400000 in
/-- **Theorem 4A (Parabolic Clean-`V₀^q` Pointwise Discharging Bound — Odd `q`):**
For EVERY clean vertex `v ∈ V₀^q` (`IsCleanV0 D V q Δ b₁ v`) at odd `q = 2 * b₁ + 1`, with
`ψ = coneTiltWeight (q + Δ - 1) F_full` (`ε = 2 / (r - 1)`) and continuous redistribution
`g(z) = (L_ψ(z) - 2)_+ · 1_{V \ F_full}(z)`:
- If `v ∉ F_full`: `-1 / 4 + d₁(v) - (8 * Δ + 6) * (Δ - 1) / (r - 1) < L_ψ(v) - g(v) + (K_ψ g)(v)`.
- If `v ∈ F_full`: `-1 + d₁(v) - (8 * Δ + 6) * (Δ - 1) / (r - 1) ≤ L_ψ(v) - g(v) + (K_ψ g)(v)`. -/
theorem parabolic_clean_V0_bound_odd {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ b₂ v : ℕ}
    (hq65 : 65 ≤ q) (hodd : q % 2 = 1) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q) (h6Δ : 6 * Δ ≤ q)
    (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (hb1 : b₁ = q / 2) (hb2 : b₂ = b₁ + 1)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hv : v ∈ V) (hclean : IsCleanV0 D V q Δ b₁ v) :
    let F_full := parabolicFanN D V q Δ
    let r := q + Δ
    let ψ := coneTiltWeight (r - 1) F_full
    let Zv := ∑ u ∈ puncture D V v b₁, ψ u
    let L := pbjLpsi D V q Δ b₁ b₂
    let g := pbjRedistG D V q Δ b₁ b₂
    let Kg := ∑ u ∈ puncture D V v b₁, (ψ u / Zv) * g u
    let bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
    (v ∉ F_full → (-1 : ℝ) / 4 + pbjDropB D V q Δ b₁ v - bill < L v - g v + Kg) ∧
    (v ∈ F_full → (-1 : ℝ) + pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg) := by
  classical
  intro F_full r ψ Zv L g Kg bill
  have hb2_eq : b₂ = q - b₁ := by omega
  have hb1_32 : 32 ≤ b₁ := by omega
  have hr_ge : 65 ≤ r := by dsimp only [r]; omega
  set bR : ℝ := (b₁ : ℝ)
  set rR : ℝ := (r : ℝ)
  set r1R : ℝ := ((r - 1 : ℕ) : ℝ)
  set M₁R : ℝ := ((r * b₁ : ℕ) : ℝ)
  set M₂R : ℝ := ((r * b₂ : ℕ) : ℝ)
  have hr1_eq : r1R = rR - 1 := by
    dsimp only [r1R, rR]; rw [Nat.cast_sub (by dsimp only [r]; omega)]; push_cast; ring
  have hr1_pos : 0 < r1R := Nat.cast_pos.mpr (by dsimp only [r]; omega)
  have hM1_eq : M₁R = bR * rR := by dsimp only [M₁R, bR, rR]; push_cast; ring
  have hM1_pos : 0 < M₁R := Nat.cast_pos.mpr (Nat.mul_pos (by dsimp only [r]; omega) (by omega))
  have hZ_eq : Zv = ((puncture D V v b₁).card : ℝ) +
      (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) :=
    pbj_coneTilt_Z_eq (D := D) (V := V) (F_full := F_full) (r := r - 1) (b₁ := b₁) (v := v)
  have hZ_pos : 0 < Zv := by
    have hp1 : r ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have hpb : r ≤ (puncture D V v b₁).card := hp1.trans (card_le_card (puncture_mono (by omega)))
    have h1 : (0 : ℝ) < ((puncture D V v b₁).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) ≤ (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) := by positivity
    linarith only [hZ_eq, h1, h2]
  have hKg_nn : 0 ≤ Kg := sum_nonneg fun u _ =>
    mul_nonneg (div_nonneg (pbj_coneTiltWeight_pos u).le hZ_pos.le) (pbjRedistG_nonneg D V q Δ b₁ b₂ u)
  have hbill_nn : 0 ≤ bill := div_nonneg (Nat.cast_nonneg _) hr1_pos.le
  constructor
  · -- Branch 1: `v ∉ F_full`
    intro hvNotF
    rcases hclean with ⟨_, hC⟩ | ⟨hvF, _⟩
    · have hlayer_eq : pbjLayer D V q Δ v = bfs D V v := by
        dsimp only [pbjLayer]; rw [ite_eq_right hvNotF]
      have hdb_eq : pbjDropB D V q Δ b₁ v =
          if HasMinFanDelta D V q Δ (bfs D V v b₁) (bfs D V v (b₁ + 1)) then 1 else 0 := by
        dsimp only [pbjDropB]; rw [hlayer_eq]
      have hdb_le1 : pbjDropB D V q Δ b₁ v ≤ 1 := by rw [hdb_eq]; split_ifs <;> norm_num
      by_cases hL2 : 2 < L v
      · have hg_eq : g v = L v - 2 := by
          dsimp only [g, pbjRedistG]; rw [ite_eq_right hvNotF, max_eq_right (by linarith)]
        linarith only [hg_eq, hKg_nn, hdb_le1, hbill_nn]
      · have hg0 : g v = 0 := by
          dsimp only [g, pbjRedistG]; rw [ite_eq_right hvNotF, max_eq_left (by linarith)]
        set Ls := bfs D V v
        set c₁ := layerFanDeltaCount D V q Δ Ls b₁
        set c₂ := layerFanDeltaCount D V q Δ Ls (b₁ + 1)
        set d₁ := c₂ - c₁
        have hc1_le : c₁ ≤ b₁ - 1 := layerFanDeltaCount_le_pred D V q Δ Ls b₁
        have hc1_b1 : c₁ ≤ b₁ := by omega
        have hc12 : c₁ ≤ c₂ := layerFanDeltaCount_mono D V q Δ Ls (by omega)
        have hc2_le : c₂ ≤ c₁ + 1 := layerFanDeltaCount_succ_le D V q Δ Ls b₁
        have hc2_b2 : c₂ ≤ b₂ := by omega
        have hd1_eq : (d₁ : ℝ) = pbjDropB D V q Δ b₁ v := by
          rw [hdb_eq]; dsimp only [d₁, c₁, c₂]
          by_cases hf : HasMinFanDelta D V q Δ (Ls b₁) (Ls (b₁ + 1))
          · rw [layerFanDeltaCount_succ_of_fan D V q Δ Ls (by omega) hf, ite_eq_left hf, Nat.add_sub_cancel_left]; norm_num
          · rw [layerFanDeltaCount_succ_of_not_fan D V q Δ Ls (by omega) hf, ite_eq_right hf]; simp
        have hp1_eq : (puncture D V v b₁).card = r * b₁ - c₁ := by
          have := clean_layer_total_card (by omega) hC b₁ (by omega) (by omega)
          rwa [Nat.sub_zero] at this
        have hp2_eq : (puncture D V v b₂).card = r * b₂ - c₂ := by
          have := clean_layer_total_card (by omega) hC b₂ (by omega) (by omega)
          rw [Nat.sub_zero, show layerFanDeltaCount D V q Δ Ls b₂ = c₂ by rw [hb2]] at this
          exact this
        have hZ_hi : Zv ≤ bR * (rR + 5) := pbj_Z_le_b_r_add_5 hq65 hlin hb1
          (by rw [hp1_eq]
              have hrb : r * b₁ + 2 ≤ (b₁ + 1) * r := by nlinarith only [hb1_32, hr_ge]
              dsimp only [r] at hrb ⊢; omega)
        have hM1_le_Z : M₁R ≤ Zv := by
          have hF_ge := layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := Ls) (s := b₁)
            (fun i j _ _ _ _ hne => bfs_disj i j hne) 1 b₁ le_rfl le_rfl
          have hfc : ((Icc 1 b₁).filter (fun i => HasMinFanDelta D V q Δ (Ls i) (Ls (i + 1)))).card = c₂ := by
            dsimp only [c₂]; unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
          dsimp only at hF_ge
          rw [hfc] at hF_ge
          have hF_ge_R : ((q + 1 : ℕ) : ℝ) * (c₁ : ℝ) ≤ ((puncture D V v b₁ ∩ F_full).card : ℝ) := by
            have h1 : (q + 1) * c₁ ≤ (puncture D V v b₁ ∩ F_full).card :=
              (Nat.mul_le_mul_left _ hc12).trans hF_ge
            exact_mod_cast h1
          have hcoef : (1 : ℝ) ≤ (2 / r1R) * ((q + 1 : ℕ) : ℝ) := by
            rw [div_mul_eq_mul_div, one_le_div hr1_pos]
            dsimp only [r1R, r]; exact_mod_cast (show q + Δ - 1 ≤ 2 * (q + 1) by omega)
          have hmul : (c₁ : ℝ) ≤ (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hF_ge_R (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
            have h2 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg c₁)
            linarith only [h1, h2, show (2 / r1R) * (((q + 1 : ℕ) : ℝ) * (c₁ : ℝ)) =
              (2 / r1R) * ((q + 1 : ℕ) : ℝ) * (c₁ : ℝ) by ring]
          have hp1R : ((puncture D V v b₁).card : ℝ) = M₁R - (c₁ : ℝ) := by
            have hsub : c₁ ≤ r * b₁ := by nlinarith only [hc1_b1, hb1_32, hr_ge]
            rw [hp1_eq, Nat.cast_sub hsub]
          linarith only [hZ_eq, hp1R, hmul]
        set missSet := ((Icc 1 b₁).filter (fun j => HasMinFanDelta D V q Δ (Ls j) (Ls (j + 1)))).biUnion
          (fun j => Ls j \ F_full)
        have hunpaid := parabolic_clean_unpaid_miss_le hq65 hΔ3 hlin h6Δ hwedge hb1 hb2_eq
          free reg hC (fun i hi1 hib x hx => mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hib⟩, hx⟩)
          hZ_pos hZ_hi
        dsimp only at hunpaid
        set δ : ℝ := (2 / r1R) * (missSet.card : ℝ)
        have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
        have hZ0_ge : bR * rR + (c₁ : ℝ) + 2 * (d₁ : ℝ) ≤ Zv + δ := by
          have hfm := clean_layer_fan_plus_miss hC (by omega) (Nat.zero_le _)
          simp only [↓reduceIte, add_zero] at hfm
          have hfmR : r1R * ((c₁ : ℝ) + (d₁ : ℝ)) ≤
              ((puncture D V v b₁ ∩ F_full).card : ℝ) + (missSet.card : ℝ) := by
            have h1 : (r - 1) * (c₁ + d₁) ≤ (puncture D V v b₁ ∩ F_full).card + missSet.card := by
              have : c₁ + d₁ = c₂ := by dsimp only [d₁]; omega
              rw [this]; exact hfm
            have h2 : (((r - 1) * (c₁ + d₁) : ℕ) : ℝ) ≤
                (((puncture D V v b₁ ∩ F_full).card + missSet.card : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at h2; dsimp only [r1R]; exact h2
          have hmul := mul_le_mul_of_nonneg_left hfmR (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
          have hlhs : (2 / r1R) * (r1R * ((c₁ : ℝ) + (d₁ : ℝ))) = 2 * ((c₁ : ℝ) + (d₁ : ℝ)) := by
            field_simp [hr1_pos.ne']
          have hp1R : ((puncture D V v b₁).card : ℝ) = bR * rR - (c₁ : ℝ) := by
            have hsub : c₁ ≤ r * b₁ := by nlinarith only [hc1_b1, hb1_32, hr_ge]
            rw [hp1_eq, Nat.cast_sub hsub, ← hM1_eq]
          dsimp only [δ]; linarith only [hZ_eq, hp1R, hmul, hlhs]
        have hdec := log_div_sub_decouple hM1_pos hZ_pos hδ0
        have hM1_div : M₁R * (δ / Zv) ≤ δ := by
          have h1 : δ / Zv ≤ δ / M₁R := div_le_div_of_nonneg_left hδ0 hM1_pos hM1_le_Z
          have h2 := mul_le_mul_of_nonneg_left h1 hM1_pos.le
          have h3 : M₁R * (δ / M₁R) = δ := by field_simp [hM1_pos.ne']
          linarith only [h2, h3]
        have hlog_mono : (bR * rR) * Real.log ((bR * rR + (c₁ : ℝ) + 2 * (d₁ : ℝ)) / (bR * rR)) ≤
            M₁R * Real.log ((Zv + δ) / M₁R) := by
          rw [hM1_eq]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos (by positivity) (by positivity))
              (div_le_div_of_nonneg_right hZ0_ge (by positivity)))
            (by positivity)
        have hbase := odd_nonfan_base_r1_gt (bR := bR) (rR := rR) (c1R := (c₁ : ℝ)) (d1R := (d₁ : ℝ))
          (by dsimp only [bR]; exact_mod_cast (show 7 ≤ b₁ by omega))
          (by dsimp only [bR, rR, r]; exact_mod_cast (show 2 * b₁ + 4 ≤ q + Δ by omega))
          (Nat.cast_nonneg c₁)
          (by have : (c₁ : ℝ) ≤ ((b₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
              rw [Nat.cast_sub (by omega : 1 ≤ b₁)] at this; dsimp only [bR]; push_cast at this ⊢; linarith)
          (Nat.cast_nonneg d₁)
          (by exact_mod_cast (show d₁ ≤ 1 by dsimp only [d₁]; omega))
        have hp2R : ((puncture D V v b₂).card : ℝ) - M₂R = -((c₁ : ℝ) + (d₁ : ℝ)) := by
          have hsub : c₂ ≤ r * b₂ := by nlinarith only [hc2_b2, hb1_32, hb2, hr_ge]
          have hce : c₂ = c₁ + d₁ := by dsimp only [d₁]; omega
          rw [hp2_eq, Nat.cast_sub hsub, hce, Nat.cast_add]; dsimp only [M₂R]; ring
        have hψ1 : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvNotF]
        have hL_eq : L v = -((c₁ : ℝ) + (d₁ : ℝ)) + M₁R * Real.log (Zv / M₁R) := by
          have hL_unfold : L v = (((puncture D V v b₂).card : ℝ) - M₂R) +
              M₁R * (Real.log (Zv / M₁R) - Real.log (ψ v)) := rfl
          rw [hL_unfold, hψ1, Real.log_one, sub_zero, hp2R]
        rw [hg0, sub_zero, hL_eq, ← hd1_eq]
        linarith only [hbase, hlog_mono, hdec, hM1_div, hunpaid]
    · exact (hvNotF hvF).elim
  · -- Branch 2: `v ∈ F_full`
    intro hvF
    rcases hclean with ⟨hvNotF, _⟩ | ⟨_, hp_hi, hC⟩
    · exact (hvNotF hvF).elim
    · have hg0 : g v = 0 := by dsimp only [g, pbjRedistG]; rw [ite_eq_left hvF]
      obtain ⟨hfan0, hvN0⟩ := pbjFan_spec hvF
      set N₀ := pbjFanN D V q Δ v
      set T₀ := pbjFanT D V q Δ v
      set kw := (outN D N₀ v).card
      set Tw := outN D T₀ v
      set Ls := setLayer2 D V Tw
      have hkw_ge1 : 1 ≤ kw := minFanDelta_sinkFree (by omega) hfan0 v hvN0
      have hkw_leΔ : kw ≤ Δ := minFanDelta_outdeg_le (by omega) free hfan0 hvN0
      have hTw_sub_T : Tw ⊆ T₀ := outN_subset
      have hTw_sub_V : Tw ⊆ V := hTw_sub_T.trans hfan0.2.1
      have hball_disj : ∀ s, 1 ≤ s → s ≤ b₂ → Disjoint (setBall2 D V Tw (s - 1)) N₀ :=
        fun s hs1 hs2 => minFanDelta_ball_disj (by omega) (by omega) free reg hfan0 hTw_sub_T hs1 (by omega)
      have hball_sub_punc : ∀ s, 1 ≤ s → s ≤ b₂ → setBall2 D V Tw (s - 1) ⊆ puncture D V v s := by
        intro s hs1 hs2 x hxb
        have hx_notN : x ∉ N₀ := disjoint_left.mp (hball_disj s hs1 hs2) hxb
        have hx_ne : x ≠ v := fun h => hx_notN (h ▸ hvN0)
        obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hTw_sub_V (s - 1) x hxb
        have hball : x ∈ ball D V v s :=
          mem_ball.mpr ⟨setBall2_sub hTw_sub_V (s - 1) hxb, l + 1, by omega,
            .step (hTw_sub_V ht) (mem_outN.mp ht).2 wk⟩
        rw [ball_eq_insert_puncture hv s, mem_insert] at hball
        exact hball.resolve_left hx_ne
      have hL_punc : ∀ i, 1 ≤ i → i ≤ b₁ → Ls i ⊆ puncture D V v b₁ := fun i hi1 hib x hx =>
        hball_sub_punc b₁ (by omega) (by omega)
          (by rw [← biUnion_setLayer2 D V Tw b₁ (by omega)]; exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hib⟩, hx⟩)
      set c₁ := layerFanDeltaCount D V q Δ Ls b₁
      set c₂ := layerFanDeltaCount D V q Δ Ls (b₁ + 1)
      set d₁ := c₂ - c₁
      have hc1_le : c₁ ≤ b₁ - 1 := layerFanDeltaCount_le_pred D V q Δ Ls b₁
      have hc1_b1 : c₁ ≤ b₁ := by omega
      have hc12 : c₁ ≤ c₂ := layerFanDeltaCount_mono D V q Δ Ls (by omega)
      have hc2_le : c₂ ≤ c₁ + 1 := layerFanDeltaCount_succ_le D V q Δ Ls b₁
      have hlayer_eq : pbjLayer D V q Δ v = Ls := by
        dsimp only [pbjLayer, Ls, Tw, T₀]; rw [ite_eq_left hvF]
      have hd1_eq : (d₁ : ℝ) = pbjDropB D V q Δ b₁ v := by
        dsimp only [pbjDropB]; rw [hlayer_eq]; dsimp only [d₁, c₁, c₂]
        by_cases hf : HasMinFanDelta D V q Δ (Ls b₁) (Ls (b₁ + 1))
        · rw [layerFanDeltaCount_succ_of_fan D V q Δ Ls (by omega) hf, ite_eq_left hf, Nat.add_sub_cancel_left]; norm_num
        · rw [layerFanDeltaCount_succ_of_not_fan D V q Δ Ls (by omega) hf, ite_eq_right hf]; simp
      -- Ball-size lower bounds `r * s + (s - 1) - c(s) ≤ |puncture D V v s|` (`s ∈ {b₁, b₂}`):
      have hp_ge : ∀ s, 1 ≤ s → s ≤ b₂ →
          r * s + (s - 1) - layerFanDeltaCount D V q Δ Ls s ≤ (puncture D V v s).card := by
        intro s hs1 hs2
        have hfl := clean_layer_total_card (by omega) hC s hs1 (by omega)
        rw [biUnion_setLayer2 D V Tw s hs1] at hfl
        have hint := minFanDelta_internal_puncture_ge (by omega) free hfan0 hvN0 s hs1 (by omega)
        have hdj_IB : Disjoint (puncture D N₀ v s) (setBall2 D V Tw (s - 1)) :=
          (hball_disj s hs1 hs2).symm.mono_left (fun _ hx => puncture_sub hvN0 hx)
        have hsub : puncture D N₀ v s ∪ setBall2 D V Tw (s - 1) ⊆ puncture D V v s :=
          union_subset (fun _ hx => (mem_inter.mp (minFanDelta_internal_puncture_sub hfan0.1 hvN0 hx)).1)
            (hball_sub_punc s hs1 hs2)
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hdj_IB] at hc
        have hfc_le : layerFanDeltaCount D V q Δ Ls s ≤ s := by
          have := layerFanDeltaCount_le_pred D V q Δ Ls s; omega
        have hkw1_r : kw + 1 ≤ r := by dsimp only [r]; omega
        have hsub_ok : kw + layerFanDeltaCount D V q Δ Ls s ≤ r * s := by
          nlinarith only [hkw1_r, hs1, hfc_le]
        dsimp only [kw, r] at hfl hint hsub_ok ⊢; omega
      have hZ_hi : Zv ≤ bR * (rR + 5) := pbj_Z_le_b_r_add_5 hq65 hlin hb1 hp_hi
      have hM1_le_Z : M₁R ≤ Zv := by
        have h1 := hp_ge b₁ (by omega) (by omega)
        have h2 : r * b₁ ≤ (puncture D V v b₁).card := by dsimp only [c₁] at hc1_le; omega
        have hR : M₁R ≤ ((puncture D V v b₁).card : ℝ) := by dsimp only [M₁R]; exact_mod_cast h2
        have hnn : (0 : ℝ) ≤ (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) :=
          mul_nonneg (div_nonneg (by norm_num) hr1_pos.le) (Nat.cast_nonneg _)
        linarith only [hZ_eq, hR, hnn]
      set missSet := ((Icc 1 b₁).filter (fun j => HasMinFanDelta D V q Δ (Ls j) (Ls (j + 1)))).biUnion
        (fun j => Ls j \ F_full)
      have hunpaid := parabolic_clean_unpaid_miss_le hq65 hΔ3 hlin h6Δ hwedge hb1 hb2_eq
        free reg hC hL_punc hZ_pos hZ_hi
      dsimp only at hunpaid
      set δ : ℝ := (2 / r1R) * (missSet.card : ℝ)
      have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
      -- Exact `b₁ + (r - 1) * c₂ ≤ |P(v, b₁) ∩ F_full| + |missSet|` (`kw - 1` cancels identically!):
      have hfm_tot : b₁ + (r - 1) * c₂ ≤ (puncture D V v b₁ ∩ F_full).card + missSet.card := by
        have hfm := clean_layer_fan_plus_miss hC (by omega) (by omega)
        rw [ite_eq_right (by omega : kw ≠ 0), biUnion_setLayer2 D V Tw b₁ (by omega)] at hfm
        have hint := minFanDelta_internal_puncture_ge (by omega) free hfan0 hvN0 b₁ (by omega) (by omega)
        have hI_sub : puncture D N₀ v b₁ ⊆ puncture D V v b₁ ∩ F_full := fun x hx =>
          mem_inter.mpr ⟨(mem_inter.mp (minFanDelta_internal_puncture_sub hfan0.1 hvN0 hx)).1,
            mem_parabolicFanN hfan0 (puncture_sub hvN0 hx)⟩
        have hB_sub : setBall2 D V Tw (b₁ - 1) ∩ F_full ⊆ puncture D V v b₁ ∩ F_full :=
          inter_subset_inter (hball_sub_punc b₁ (by omega) (by omega)) Subset.rfl
        have hdj : Disjoint (puncture D N₀ v b₁) (setBall2 D V Tw (b₁ - 1) ∩ F_full) :=
          (hball_disj b₁ (by omega) (by omega)).symm.mono (fun _ hx => puncture_sub hvN0 hx) inter_subset_left
        have hc := card_le_card (union_subset hI_sub hB_sub)
        rw [card_union_of_disjoint hdj] at hc
        dsimp only [kw, r, c₂, missSet, F_full] at hfm hint hc ⊢; omega
      set Zw : ℝ := bR * rR + (bR - 1 - (c₁ : ℝ)) + (2 / (rR - 1)) * (bR + (rR - 1) * ((c₁ : ℝ) + (d₁ : ℝ)))
      have hZw_pos : 0 < Zw := by
        have h1 : 0 ≤ (2 / (rR - 1)) * (bR + (rR - 1) * ((c₁ : ℝ) + (d₁ : ℝ))) :=
          mul_nonneg (div_nonneg (by norm_num) (by rw [← hr1_eq]; exact hr1_pos.le))
            (add_nonneg (Nat.cast_nonneg b₁) (mul_nonneg (by rw [← hr1_eq]; exact hr1_pos.le) (by positivity)))
        have hcR : (c₁ : ℝ) ≤ bR - 1 := by
          have : (c₁ : ℝ) ≤ ((b₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
          rw [Nat.cast_sub (by omega : 1 ≤ b₁)] at this; dsimp only [bR]; push_cast at this ⊢; linarith
        dsimp only [Zw]; nlinarith only [hM1_pos, hM1_eq, hcR, h1]
      have hZ0_ge : Zw ≤ Zv + δ := by
        have hp1 := hp_ge b₁ (by omega) (by omega)
        have hp1R : bR * rR + (bR - 1 - (c₁ : ℝ)) ≤ ((puncture D V v b₁).card : ℝ) := by
          have h1R : ((r * b₁ + (b₁ - 1) - c₁ : ℕ) : ℝ) ≤ ((puncture D V v b₁).card : ℝ) := by
            exact_mod_cast hp1
          have hge : c₁ ≤ r * b₁ + (b₁ - 1) := by nlinarith only [hc1_b1, hb1_32, hr_ge]
          rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b₁)] at h1R
          dsimp only [bR, rR]; push_cast at h1R ⊢; linarith
        have hfmR : bR + r1R * ((c₁ : ℝ) + (d₁ : ℝ)) ≤
            ((puncture D V v b₁ ∩ F_full).card : ℝ) + (missSet.card : ℝ) := by
          have h1 : b₁ + (r - 1) * (c₁ + d₁) ≤ (puncture D V v b₁ ∩ F_full).card + missSet.card := by
            have : c₁ + d₁ = c₂ := by dsimp only [d₁]; omega
            rw [this]; exact hfm_tot
          have h2 : ((b₁ + (r - 1) * (c₁ + d₁) : ℕ) : ℝ) ≤
              (((puncture D V v b₁ ∩ F_full).card + missSet.card : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h2; dsimp only [bR, r1R]; exact h2
        have hmul := mul_le_mul_of_nonneg_left hfmR (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
        dsimp only [Zw, δ]; rw [← hr1_eq]; linarith only [hZ_eq, hp1R, hmul]
      have hdec := log_div_sub_decouple hM1_pos hZ_pos hδ0
      have hM1_div : M₁R * (δ / Zv) ≤ δ := by
        have h1 : δ / Zv ≤ δ / M₁R := div_le_div_of_nonneg_left hδ0 hM1_pos hM1_le_Z
        have h2 := mul_le_mul_of_nonneg_left h1 hM1_pos.le
        have h3 : M₁R * (δ / M₁R) = δ := by field_simp [hM1_pos.ne']
        linarith only [h2, h3]
      have hlog_mono : (bR * rR) * Real.log (Zw / (bR * rR)) ≤ M₁R * Real.log ((Zv + δ) / M₁R) := by
        rw [hM1_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hZw_pos (by positivity))
            (div_le_div_of_nonneg_right hZ0_ge (by positivity)))
          (by positivity)
      have hbase := odd_fan_base_r1_ge (bR := bR) (rR := rR) (c1R := (c₁ : ℝ)) (d1R := (d₁ : ℝ))
        (by dsimp only [bR]; exact_mod_cast (show 7 ≤ b₁ by omega))
        (by dsimp only [bR, rR, r]; exact_mod_cast (show 2 * b₁ + 3 ≤ q + Δ by omega))
        (Nat.cast_nonneg c₁)
        (by have : (c₁ : ℝ) ≤ ((b₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
            rw [Nat.cast_sub (by omega : 1 ≤ b₁)] at this; dsimp only [bR]; push_cast at this ⊢; linarith)
        (Nat.cast_nonneg d₁)
        (by exact_mod_cast (show d₁ ≤ 1 by dsimp only [d₁]; omega))
      dsimp only at hbase
      rw [mul_sub] at hbase
      have hp2R : bR - ((c₁ : ℝ) + (d₁ : ℝ)) ≤ ((puncture D V v b₂).card : ℝ) - M₂R := by
        have hp2 := hp_ge b₂ (by omega) le_rfl
        have hce : layerFanDeltaCount D V q Δ Ls b₂ = c₁ + d₁ := by
          rw [hb2]; dsimp only [d₁, c₁, c₂]; omega
        rw [hce, show b₂ - 1 = b₁ by omega] at hp2
        have h2R : ((r * b₂ + b₁ - (c₁ + d₁) : ℕ) : ℝ) ≤ ((puncture D V v b₂).card : ℝ) := by
          exact_mod_cast hp2
        have hc1d1_b2 : c₁ + d₁ ≤ b₂ := by dsimp only [d₁]; omega
        have hge : c₁ + d₁ ≤ r * b₂ + b₁ := by nlinarith only [hc1d1_b2, hb1_32, hb2, hr_ge]
        rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_add] at h2R
        dsimp only [M₂R, bR]; linarith
      have hψv : ψ v = 1 + 2 / (rR - 1) := by
        dsimp only [ψ, coneTiltWeight]; rw [ite_eq_left hvF, ← hr1_eq]
      have hL_exp : L v = (((puncture D V v b₂).card : ℝ) - M₂R) +
          M₁R * Real.log (Zv / M₁R) - (bR * rR) * Real.log (1 + 2 / (rR - 1)) := by
        have hL_unfold : L v = (((puncture D V v b₂).card : ℝ) - M₂R) +
            M₁R * (Real.log (Zv / M₁R) - Real.log (ψ v)) := rfl
        rw [hL_unfold, hψv, mul_sub, ← hM1_eq]; ring
      rw [hg0, sub_zero, hL_exp, ← hd1_eq]
      dsimp only [Zw] at hlog_mono
      linarith only [hp2R, hbase, hlog_mono, hdec, hM1_div, hunpaid]

open Classical in
set_option maxHeartbeats 1400000 in
/-- **Theorem 4B (Parabolic Clean-`V₀^q` Pointwise Discharging Bound — Even `q`):**
Symmetric `(b₁, b₁)` counterpart at even `q = 2 * b₁`:
- If `v ∉ F_full`: `-3 / 10 + 2 * d₁(v) - (8 * Δ + 6) * (Δ - 1) / (r - 1) < L_ψ(v) - g(v) + (K_ψ g)(v)`.
- If `v ∈ F_full`: `-2 + 2 * d₁(v) - (8 * Δ + 6) * (Δ - 1) / (r - 1) ≤ L_ψ(v) - g(v) + (K_ψ g)(v)`. -/
theorem parabolic_clean_V0_bound_even {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ v : ℕ}
    (hq65 : 65 ≤ q) (heven : q % 2 = 0) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q) (h6Δ : 6 * Δ ≤ q)
    (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (hb1 : b₁ = q / 2)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hv : v ∈ V) (hclean : IsCleanV0 D V q Δ b₁ v) :
    let F_full := parabolicFanN D V q Δ
    let r := q + Δ
    let ψ := coneTiltWeight (r - 1) F_full
    let Zv := ∑ u ∈ puncture D V v b₁, ψ u
    let L := pbjLpsi D V q Δ b₁ b₁
    let g := pbjRedistG D V q Δ b₁ b₁
    let Kg := ∑ u ∈ puncture D V v b₁, (ψ u / Zv) * g u
    let bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
    (v ∉ F_full → (-3 : ℝ) / 10 + 2 * pbjDropB D V q Δ b₁ v - bill < L v - g v + Kg) ∧
    (v ∈ F_full → (-2 : ℝ) + 2 * pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg) := by
  classical
  intro F_full r ψ Zv L g Kg bill
  have hb2_eq : b₁ = q - b₁ := by omega
  have hb1_32 : 32 ≤ b₁ := by omega
  have hr_ge : 65 ≤ r := by dsimp only [r]; omega
  set bR : ℝ := (b₁ : ℝ)
  set rR : ℝ := (r : ℝ)
  set r1R : ℝ := ((r - 1 : ℕ) : ℝ)
  set M₁R : ℝ := ((r * b₁ : ℕ) : ℝ)
  have hr1_eq : r1R = rR - 1 := by
    dsimp only [r1R, rR]; rw [Nat.cast_sub (by dsimp only [r]; omega)]; push_cast; ring
  have hr1_pos : 0 < r1R := Nat.cast_pos.mpr (by dsimp only [r]; omega)
  have hM1_eq : M₁R = bR * rR := by dsimp only [M₁R, bR, rR]; push_cast; ring
  have hM1_pos : 0 < M₁R := Nat.cast_pos.mpr (Nat.mul_pos (by dsimp only [r]; omega) (by omega))
  have hZ_eq : Zv = ((puncture D V v b₁).card : ℝ) +
      (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) :=
    pbj_coneTilt_Z_eq (D := D) (V := V) (F_full := F_full) (r := r - 1) (b₁ := b₁) (v := v)
  have hZ_pos : 0 < Zv := by
    have hp1 : r ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have hpb : r ≤ (puncture D V v b₁).card := hp1.trans (card_le_card (puncture_mono (by omega)))
    have h1 : (0 : ℝ) < ((puncture D V v b₁).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) ≤ (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) :=
      mul_nonneg (div_nonneg (by norm_num) hr1_pos.le) (Nat.cast_nonneg _)
    linarith only [hZ_eq, h1, h2]
  have hKg_nn : 0 ≤ Kg := sum_nonneg fun u _ =>
    mul_nonneg (div_nonneg (pbj_coneTiltWeight_pos u).le hZ_pos.le) (pbjRedistG_nonneg D V q Δ b₁ b₁ u)
  have hbill_nn : 0 ≤ bill := div_nonneg (Nat.cast_nonneg _) hr1_pos.le
  constructor
  · -- Branch 1: `v ∉ F_full`
    intro hvNotF
    rcases hclean with ⟨_, hC⟩ | ⟨hvF, _⟩
    · have hlayer_eq : pbjLayer D V q Δ v = bfs D V v := by dsimp only [pbjLayer]; rw [ite_eq_right hvNotF]
      have hdb_eq : pbjDropB D V q Δ b₁ v =
          if HasMinFanDelta D V q Δ (bfs D V v b₁) (bfs D V v (b₁ + 1)) then 1 else 0 := by
        dsimp only [pbjDropB]; rw [hlayer_eq]
      have hdb_le1 : pbjDropB D V q Δ b₁ v ≤ 1 := by rw [hdb_eq]; split_ifs <;> norm_num
      by_cases hL2 : 2 < L v
      · have hg_eq : g v = L v - 2 := by
          dsimp only [g, pbjRedistG]; rw [ite_eq_right hvNotF, max_eq_right (by linarith)]
        linarith only [hg_eq, hKg_nn, hdb_le1, hbill_nn]
      · have hg0 : g v = 0 := by
          dsimp only [g, pbjRedistG]; rw [ite_eq_right hvNotF, max_eq_left (by linarith)]
        set Ls := bfs D V v
        set c₁ := layerFanDeltaCount D V q Δ Ls b₁
        set c₂ := layerFanDeltaCount D V q Δ Ls (b₁ + 1)
        set d₁ := c₂ - c₁
        have hc1_le : c₁ ≤ b₁ - 1 := layerFanDeltaCount_le_pred D V q Δ Ls b₁
        have hc1_b1 : c₁ ≤ b₁ := by omega
        have hc12 : c₁ ≤ c₂ := layerFanDeltaCount_mono D V q Δ Ls (by omega)
        have hc2_le : c₂ ≤ c₁ + 1 := layerFanDeltaCount_succ_le D V q Δ Ls b₁
        have hd1_eq : (d₁ : ℝ) = pbjDropB D V q Δ b₁ v := by
          rw [hdb_eq]; dsimp only [d₁, c₁, c₂]
          by_cases hf : HasMinFanDelta D V q Δ (Ls b₁) (Ls (b₁ + 1))
          · rw [layerFanDeltaCount_succ_of_fan D V q Δ Ls (by omega) hf, ite_eq_left hf, Nat.add_sub_cancel_left]; norm_num
          · rw [layerFanDeltaCount_succ_of_not_fan D V q Δ Ls (by omega) hf, ite_eq_right hf]; simp
        have hp1_eq : (puncture D V v b₁).card = r * b₁ - c₁ := by
          have := clean_layer_total_card (by omega) hC b₁ (by omega) (by omega)
          rwa [Nat.sub_zero] at this
        have hZ_hi : Zv ≤ bR * (rR + 5) := pbj_Z_le_b_r_add_5 hq65 hlin hb1
          (by rw [hp1_eq]
              have hrb : r * b₁ + 2 ≤ (b₁ + 1) * r := by nlinarith only [hb1_32, hr_ge]
              dsimp only [r] at hrb ⊢; omega)
        have hM1_le_Z : M₁R ≤ Zv := by
          have hF_ge := layer_biUnion_fan_card_ge (D := D) (V := V) (q := q) (Δ := Δ) (L := Ls) (s := b₁)
            (fun i j _ _ _ _ hne => bfs_disj i j hne) 1 b₁ le_rfl le_rfl
          have hfc : ((Icc 1 b₁).filter (fun i => HasMinFanDelta D V q Δ (Ls i) (Ls (i + 1)))).card = c₂ := by
            dsimp only [c₂]; unfold layerFanDeltaCount; rw [Nat.add_sub_cancel]
          dsimp only at hF_ge
          rw [hfc] at hF_ge
          have hF_ge_R : ((q + 1 : ℕ) : ℝ) * (c₁ : ℝ) ≤ ((puncture D V v b₁ ∩ F_full).card : ℝ) := by
            have h1 : (q + 1) * c₁ ≤ (puncture D V v b₁ ∩ F_full).card :=
              (Nat.mul_le_mul_left _ hc12).trans hF_ge
            exact_mod_cast h1
          have hcoef : (1 : ℝ) ≤ (2 / r1R) * ((q + 1 : ℕ) : ℝ) := by
            rw [div_mul_eq_mul_div, one_le_div hr1_pos]
            dsimp only [r1R, r]; exact_mod_cast (show q + Δ - 1 ≤ 2 * (q + 1) by omega)
          have hmul : (c₁ : ℝ) ≤ (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hF_ge_R (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
            have h2 := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg c₁)
            linarith only [h1, h2, show (2 / r1R) * (((q + 1 : ℕ) : ℝ) * (c₁ : ℝ)) =
              (2 / r1R) * ((q + 1 : ℕ) : ℝ) * (c₁ : ℝ) by ring]
          have hp1R : ((puncture D V v b₁).card : ℝ) = M₁R - (c₁ : ℝ) := by
            have hsub : c₁ ≤ r * b₁ := by nlinarith only [hc1_b1, hb1_32, hr_ge]
            rw [hp1_eq, Nat.cast_sub hsub]
          linarith only [hZ_eq, hp1R, hmul]
        set missSet := ((Icc 1 b₁).filter (fun j => HasMinFanDelta D V q Δ (Ls j) (Ls (j + 1)))).biUnion
          (fun j => Ls j \ F_full)
        have hunpaid := parabolic_clean_unpaid_miss_le hq65 hΔ3 hlin h6Δ hwedge hb1 hb2_eq
          free reg hC (fun i hi1 hib x hx => mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hib⟩, hx⟩)
          hZ_pos hZ_hi
        dsimp only at hunpaid
        set δ : ℝ := (2 / r1R) * (missSet.card : ℝ)
        have hδ0 : 0 ≤ δ := mul_nonneg (div_nonneg (by norm_num) hr1_pos.le) (Nat.cast_nonneg _)
        have hZ0_ge : bR * rR + (c₁ : ℝ) + 2 * (d₁ : ℝ) ≤ Zv + δ := by
          have hfm := clean_layer_fan_plus_miss hC (by omega) (Nat.zero_le _)
          simp only [↓reduceIte, add_zero] at hfm
          have hfmR : r1R * ((c₁ : ℝ) + (d₁ : ℝ)) ≤
              ((puncture D V v b₁ ∩ F_full).card : ℝ) + (missSet.card : ℝ) := by
            have h1 : (r - 1) * (c₁ + d₁) ≤ (puncture D V v b₁ ∩ F_full).card + missSet.card := by
              have : c₁ + d₁ = c₂ := by dsimp only [d₁]; omega
              rw [this]; exact hfm
            have h2 : (((r - 1) * (c₁ + d₁) : ℕ) : ℝ) ≤
                (((puncture D V v b₁ ∩ F_full).card + missSet.card : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at h2; dsimp only [r1R]; exact h2
          have hmul := mul_le_mul_of_nonneg_left hfmR (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
          have hlhs : (2 / r1R) * (r1R * ((c₁ : ℝ) + (d₁ : ℝ))) = 2 * ((c₁ : ℝ) + (d₁ : ℝ)) := by
            field_simp [hr1_pos.ne']
          have hp1R : ((puncture D V v b₁).card : ℝ) = bR * rR - (c₁ : ℝ) := by
            have hsub : c₁ ≤ r * b₁ := by nlinarith only [hc1_b1, hb1_32, hr_ge]
            rw [hp1_eq, Nat.cast_sub hsub, ← hM1_eq]
          dsimp only [δ]; linarith only [hZ_eq, hp1R, hmul, hlhs]
        have hdec := log_div_sub_decouple hM1_pos hZ_pos hδ0
        have hM1_div : M₁R * (δ / Zv) ≤ δ := by
          have h1 : δ / Zv ≤ δ / M₁R := div_le_div_of_nonneg_left hδ0 hM1_pos hM1_le_Z
          have h2 := mul_le_mul_of_nonneg_left h1 hM1_pos.le
          have h3 : M₁R * (δ / M₁R) = δ := by field_simp [hM1_pos.ne']
          linarith only [h2, h3]
        have hlog_mono : (bR * rR) * Real.log ((bR * rR + (c₁ : ℝ) + 2 * (d₁ : ℝ)) / (bR * rR)) ≤
            M₁R * Real.log ((Zv + δ) / M₁R) := by
          rw [hM1_eq]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos (by positivity) (by positivity))
              (div_le_div_of_nonneg_right hZ0_ge (by positivity)))
            (by positivity)
        have hbase := even_nonfan_base_gt (bR := bR) (rR := rR) (cR := (c₁ : ℝ)) (dbR := (d₁ : ℝ))
          (by dsimp only [bR]; exact_mod_cast (show 25 ≤ b₁ by omega))
          (by dsimp only [bR, rR, r]; exact_mod_cast (show 2 * b₁ + 3 ≤ q + Δ by omega))
          (Nat.cast_nonneg c₁)
          (by have : (c₁ : ℝ) ≤ ((b₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
              rw [Nat.cast_sub (by omega : 1 ≤ b₁)] at this; dsimp only [bR]; push_cast at this ⊢; linarith)
          (Nat.cast_nonneg d₁)
          (by exact_mod_cast (show d₁ ≤ 1 by dsimp only [d₁]; omega))
        have hp1m : ((puncture D V v b₁).card : ℝ) - M₁R = -(c₁ : ℝ) := by
          have hsub : c₁ ≤ r * b₁ := by nlinarith only [hc1_b1, hb1_32, hr_ge]
          rw [hp1_eq, Nat.cast_sub hsub]; dsimp only [M₁R]; ring
        have hψ1 : ψ v = 1 := by dsimp only [ψ, coneTiltWeight]; rw [ite_eq_right hvNotF]
        have hL_eq : L v = -(c₁ : ℝ) + M₁R * Real.log (Zv / M₁R) := by
          have hL_unfold : L v = (((puncture D V v b₁).card : ℝ) - M₁R) +
              M₁R * (Real.log (Zv / M₁R) - Real.log (ψ v)) := rfl
          rw [hL_unfold, hψ1, Real.log_one, sub_zero, hp1m]
        rw [hg0, sub_zero, hL_eq, ← hd1_eq]
        linarith only [hbase, hlog_mono, hdec, hM1_div, hunpaid]
    · exact (hvNotF hvF).elim
  · -- Branch 2: `v ∈ F_full`
    intro hvF
    rcases hclean with ⟨hvNotF, _⟩ | ⟨_, hp_hi, hC⟩
    · exact (hvNotF hvF).elim
    · have hg0 : g v = 0 := by dsimp only [g, pbjRedistG]; rw [ite_eq_left hvF]
      obtain ⟨hfan0, hvN0⟩ := pbjFan_spec hvF
      set N₀ := pbjFanN D V q Δ v
      set T₀ := pbjFanT D V q Δ v
      set kw := (outN D N₀ v).card
      set Tw := outN D T₀ v
      set Ls := setLayer2 D V Tw
      have hkw_ge1 : 1 ≤ kw := minFanDelta_sinkFree (by omega) hfan0 v hvN0
      have hkw_leΔ : kw ≤ Δ := minFanDelta_outdeg_le (by omega) free hfan0 hvN0
      have hTw_sub_T : Tw ⊆ T₀ := outN_subset
      have hTw_sub_V : Tw ⊆ V := hTw_sub_T.trans hfan0.2.1
      have hball_disj : Disjoint (setBall2 D V Tw (b₁ - 1)) N₀ :=
        minFanDelta_ball_disj (by omega) (by omega) free reg hfan0 hTw_sub_T (by omega) (by omega)
      have hball_sub_punc : setBall2 D V Tw (b₁ - 1) ⊆ puncture D V v b₁ := by
        intro x hxb
        have hx_notN : x ∉ N₀ := disjoint_left.mp hball_disj hxb
        have hx_ne : x ≠ v := fun h => hx_notN (h ▸ hvN0)
        obtain ⟨t, ht, l, hl, wk⟩ := setBall2_walk hTw_sub_V (b₁ - 1) x hxb
        have hball : x ∈ ball D V v b₁ :=
          mem_ball.mpr ⟨setBall2_sub hTw_sub_V (b₁ - 1) hxb, l + 1, by omega,
            .step (hTw_sub_V ht) (mem_outN.mp ht).2 wk⟩
        rw [ball_eq_insert_puncture hv b₁, mem_insert] at hball
        exact hball.resolve_left hx_ne
      have hL_punc : ∀ i, 1 ≤ i → i ≤ b₁ → Ls i ⊆ puncture D V v b₁ := fun i hi1 hib x hx =>
        hball_sub_punc
          (by rw [← biUnion_setLayer2 D V Tw b₁ (by omega)]; exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, hib⟩, hx⟩)
      set c₁ := layerFanDeltaCount D V q Δ Ls b₁
      set c₂ := layerFanDeltaCount D V q Δ Ls (b₁ + 1)
      set d₁ := c₂ - c₁
      have hc1_le : c₁ ≤ b₁ - 1 := layerFanDeltaCount_le_pred D V q Δ Ls b₁
      have hc1_b1 : c₁ ≤ b₁ := by omega
      have hc12 : c₁ ≤ c₂ := layerFanDeltaCount_mono D V q Δ Ls (by omega)
      have hc2_le : c₂ ≤ c₁ + 1 := layerFanDeltaCount_succ_le D V q Δ Ls b₁
      have hlayer_eq : pbjLayer D V q Δ v = Ls := by
        dsimp only [pbjLayer, Ls, Tw, T₀]; rw [ite_eq_left hvF]
      have hd1_eq : (d₁ : ℝ) = pbjDropB D V q Δ b₁ v := by
        dsimp only [pbjDropB]; rw [hlayer_eq]; dsimp only [d₁, c₁, c₂]
        by_cases hf : HasMinFanDelta D V q Δ (Ls b₁) (Ls (b₁ + 1))
        · rw [layerFanDeltaCount_succ_of_fan D V q Δ Ls (by omega) hf, ite_eq_left hf, Nat.add_sub_cancel_left]; norm_num
        · rw [layerFanDeltaCount_succ_of_not_fan D V q Δ Ls (by omega) hf, ite_eq_right hf]; simp
      have hp1_ge : r * b₁ + (b₁ - 1) - c₁ ≤ (puncture D V v b₁).card := by
        have hfl := clean_layer_total_card (by omega) hC b₁ (by omega) (by omega)
        rw [biUnion_setLayer2 D V Tw b₁ (by omega)] at hfl
        have hint := minFanDelta_internal_puncture_ge (by omega) free hfan0 hvN0 b₁ (by omega) (by omega)
        have hdj_IB : Disjoint (puncture D N₀ v b₁) (setBall2 D V Tw (b₁ - 1)) :=
          hball_disj.symm.mono_left (fun _ hx => puncture_sub hvN0 hx)
        have hsub : puncture D N₀ v b₁ ∪ setBall2 D V Tw (b₁ - 1) ⊆ puncture D V v b₁ :=
          union_subset (fun _ hx => (mem_inter.mp (minFanDelta_internal_puncture_sub hfan0.1 hvN0 hx)).1)
            hball_sub_punc
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hdj_IB] at hc
        have hkw1_r : kw + 1 ≤ r := by dsimp only [r]; omega
        have hsub_ok : kw + c₁ ≤ r * b₁ := by nlinarith only [hkw1_r, hb1_32, hc1_b1]
        dsimp only [kw, r, c₁] at hfl hint hsub_ok ⊢; omega
      have hZ_hi : Zv ≤ bR * (rR + 5) := pbj_Z_le_b_r_add_5 hq65 hlin hb1 hp_hi
      have hM1_le_Z : M₁R ≤ Zv := by
        have h2 : r * b₁ ≤ (puncture D V v b₁).card := by omega
        have hR : M₁R ≤ ((puncture D V v b₁).card : ℝ) := by dsimp only [M₁R]; exact_mod_cast h2
        have hnn : (0 : ℝ) ≤ (2 / r1R) * ((puncture D V v b₁ ∩ F_full).card : ℝ) :=
          mul_nonneg (div_nonneg (by norm_num) hr1_pos.le) (Nat.cast_nonneg _)
        linarith only [hZ_eq, hR, hnn]
      set missSet := ((Icc 1 b₁).filter (fun j => HasMinFanDelta D V q Δ (Ls j) (Ls (j + 1)))).biUnion
        (fun j => Ls j \ F_full)
      have hunpaid := parabolic_clean_unpaid_miss_le hq65 hΔ3 hlin h6Δ hwedge hb1 hb2_eq
        free reg hC hL_punc hZ_pos hZ_hi
      dsimp only at hunpaid
      set δ : ℝ := (2 / r1R) * (missSet.card : ℝ)
      have hδ0 : 0 ≤ δ := mul_nonneg (div_nonneg (by norm_num) hr1_pos.le) (Nat.cast_nonneg _)
      have hfm_tot : b₁ + (r - 1) * c₂ ≤ (puncture D V v b₁ ∩ F_full).card + missSet.card := by
        have hfm := clean_layer_fan_plus_miss hC (by omega) (by omega)
        rw [ite_eq_right (by omega : kw ≠ 0), biUnion_setLayer2 D V Tw b₁ (by omega)] at hfm
        have hint := minFanDelta_internal_puncture_ge (by omega) free hfan0 hvN0 b₁ (by omega) (by omega)
        have hI_sub : puncture D N₀ v b₁ ⊆ puncture D V v b₁ ∩ F_full := fun x hx =>
          mem_inter.mpr ⟨(mem_inter.mp (minFanDelta_internal_puncture_sub hfan0.1 hvN0 hx)).1,
            mem_parabolicFanN hfan0 (puncture_sub hvN0 hx)⟩
        have hB_sub : setBall2 D V Tw (b₁ - 1) ∩ F_full ⊆ puncture D V v b₁ ∩ F_full :=
          inter_subset_inter hball_sub_punc Subset.rfl
        have hdj : Disjoint (puncture D N₀ v b₁) (setBall2 D V Tw (b₁ - 1) ∩ F_full) :=
          hball_disj.symm.mono (fun _ hx => puncture_sub hvN0 hx) inter_subset_left
        have hc := card_le_card (union_subset hI_sub hB_sub)
        rw [card_union_of_disjoint hdj] at hc
        dsimp only [kw, r, c₂, missSet, F_full] at hfm hint hc ⊢; omega
      set Zw : ℝ := bR * rR + (bR - 1 - (c₁ : ℝ)) + (2 / (rR - 1)) * (bR + (rR - 1) * ((c₁ : ℝ) + (d₁ : ℝ)))
      have hZw_pos : 0 < Zw := by
        have h1 : 0 ≤ (2 / (rR - 1)) * (bR + (rR - 1) * ((c₁ : ℝ) + (d₁ : ℝ))) :=
          mul_nonneg (div_nonneg (by norm_num) (by rw [← hr1_eq]; exact hr1_pos.le))
            (add_nonneg (Nat.cast_nonneg b₁) (mul_nonneg (by rw [← hr1_eq]; exact hr1_pos.le) (by positivity)))
        have hcR : (c₁ : ℝ) ≤ bR - 1 := by
          have : (c₁ : ℝ) ≤ ((b₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
          rw [Nat.cast_sub (by omega : 1 ≤ b₁)] at this; dsimp only [bR]; push_cast at this ⊢; linarith
        dsimp only [Zw]; nlinarith only [hM1_pos, hM1_eq, hcR, h1]
      have hp1R : bR * rR + (bR - 1 - (c₁ : ℝ)) ≤ ((puncture D V v b₁).card : ℝ) := by
        have h1R : ((r * b₁ + (b₁ - 1) - c₁ : ℕ) : ℝ) ≤ ((puncture D V v b₁).card : ℝ) := by
          exact_mod_cast hp1_ge
        have hge : c₁ ≤ r * b₁ + (b₁ - 1) := by nlinarith only [hc1_b1, hb1_32, hr_ge]
        rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b₁)] at h1R
        dsimp only [bR, rR]; push_cast at h1R ⊢; linarith
      have hZ0_ge : Zw ≤ Zv + δ := by
        have hfmR : bR + r1R * ((c₁ : ℝ) + (d₁ : ℝ)) ≤
            ((puncture D V v b₁ ∩ F_full).card : ℝ) + (missSet.card : ℝ) := by
          have h1 : b₁ + (r - 1) * (c₁ + d₁) ≤ (puncture D V v b₁ ∩ F_full).card + missSet.card := by
            have : c₁ + d₁ = c₂ := by dsimp only [d₁]; omega
            rw [this]; exact hfm_tot
          have h2 : ((b₁ + (r - 1) * (c₁ + d₁) : ℕ) : ℝ) ≤
              (((puncture D V v b₁ ∩ F_full).card + missSet.card : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at h2; dsimp only [bR, r1R]; exact h2
        have hmul := mul_le_mul_of_nonneg_left hfmR (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr1_pos.le)
        dsimp only [Zw, δ]; rw [← hr1_eq]; linarith only [hZ_eq, hp1R, hmul]
      have hdec := log_div_sub_decouple hM1_pos hZ_pos hδ0
      have hM1_div : M₁R * (δ / Zv) ≤ δ := by
        have h1 : δ / Zv ≤ δ / M₁R := div_le_div_of_nonneg_left hδ0 hM1_pos hM1_le_Z
        have h2 := mul_le_mul_of_nonneg_left h1 hM1_pos.le
        have h3 : M₁R * (δ / M₁R) = δ := by field_simp [hM1_pos.ne']
        linarith only [h2, h3]
      have hlog_mono : (bR * rR) * Real.log (Zw / (bR * rR)) ≤ M₁R * Real.log ((Zv + δ) / M₁R) := by
        rw [hM1_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hZw_pos (by positivity))
            (div_le_div_of_nonneg_right hZ0_ge (by positivity)))
          (by positivity)
      have hbase := even_fan_base_r1_ge (bR := bR) (rR := rR) (cR := (c₁ : ℝ)) (dbR := (d₁ : ℝ))
        (by dsimp only [bR]; exact_mod_cast (show 7 ≤ b₁ by omega))
        (by dsimp only [bR, rR, r]; exact_mod_cast (show 2 * b₁ + 3 ≤ q + Δ by omega))
        (Nat.cast_nonneg c₁)
        (by have : (c₁ : ℝ) ≤ ((b₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hc1_le
            rw [Nat.cast_sub (by omega : 1 ≤ b₁)] at this; dsimp only [bR]; push_cast at this ⊢; linarith)
        (Nat.cast_nonneg d₁)
        (by exact_mod_cast (show d₁ ≤ 1 by dsimp only [d₁]; omega))
      dsimp only at hbase
      rw [mul_sub] at hbase
      have hp1m : bR - 1 - (c₁ : ℝ) ≤ ((puncture D V v b₁).card : ℝ) - M₁R := by
        rw [hM1_eq]; linarith only [hp1R]
      have hψv : ψ v = 1 + 2 / (rR - 1) := by
        dsimp only [ψ, coneTiltWeight]; rw [ite_eq_left hvF, ← hr1_eq]
      have hL_exp : L v = (((puncture D V v b₁).card : ℝ) - M₁R) +
          M₁R * Real.log (Zv / M₁R) - (bR * rR) * Real.log (1 + 2 / (rR - 1)) := by
        have hL_unfold : L v = (((puncture D V v b₁).card : ℝ) - M₁R) +
            M₁R * (Real.log (Zv / M₁R) - Real.log (ψ v)) := rfl
        rw [hL_unfold, hψv, mul_sub, ← hM1_eq]; ring
      rw [hg0, sub_zero, hL_exp, ← hd1_eq]
      dsimp only [Zw] at hlog_mono
      linarith only [hp1m, hbase, hlog_mono, hdec, hM1_div, hunpaid]


/-! ### 5. Strong Drop-Base Firewall & Master Parabolic Cone Engines (`Odd` & `Even` `q`) -/

set_option maxHeartbeats 1200000 in
/-- **Strong Drop-Base Firewall Theorem (Theorem 3.1 — Uses ONLY `AboveDiagonalAll`):**
In ANY layer family `L` inside a `q`-free `(q + Δ)`-out-regular digraph `(D, V)` with
`65 ≤ q`, `3 ≤ Δ`, `25 * Δ ≤ q`, `b₁ = q / 2`, suppose layer `j₀ ≥ 1` hosts a minimal `Δ`-fan
`M₀ ⊆ L j₀` facing `L (j₀ + 1)` with `(L j₀).card ≤ q + Δ` and prefix size
`((Icc 1 (j₀ - 1)).biUnion L).card ≤ (j₀ - 1) * (q + Δ) + 4 * Δ`.
Then for EVERY layer `i` with `j₀ + 1 ≤ i ≤ b₁ - (Δ + 1) / 2`, **NO** vertex `y ∈ L i`
sends a back-arc into `(Icc 1 j₀).biUnion L`! -/
theorem strong_dropBase_firewall {D : CH.Digraph} {V : Finset ℕ} {q Δ b₁ j₀ : ℕ}
    {L : ℕ → Finset ℕ} {M₀ : Finset ℕ}
    (hq65 : 65 ≤ q) (hΔ3 : 3 ≤ Δ) (h25Δ : 25 * Δ ≤ q) (hb1 : b₁ = q / 2)
    (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hsub : ∀ s, 1 ≤ s → s ≤ b₁ → L s ⊆ V)
    (hstep : ∀ s, 1 ≤ s → s < b₁ → ∀ u ∈ L s, outN D V u ⊆ (Icc 1 (s + 1)).biUnion L)
    (hparent : ∀ s, 2 ≤ s → s ≤ b₁ → ∀ x ∈ L s, ∃ p ∈ L (s - 1), D p x = true)
    (hj0_1 : 1 ≤ j₀)
    (hM0_sub : M₀ ⊆ L j₀) (hM0_fan : IsMinFanDelta D V q Δ M₀ (L (j₀ + 1)))
    (hLj0_le : (L j₀).card ≤ q + Δ)
    (hU_card : ((Icc 1 (j₀ - 1)).biUnion L).card ≤ (j₀ - 1) * (q + Δ) + 4 * Δ) :
    ∀ i, j₀ + 1 ≤ i → i ≤ b₁ - (Δ + 1) / 2 →
      ∀ y ∈ L i, Disjoint (outN D V y) ((Icc 1 j₀).biUnion L) := by
  classical
  set U := (Icc 1 (j₀ - 1)).biUnion L
  set R₀ := L j₀ \ M₀
  intro i hi_lo hi_hi y hyL
  have hi_le_b1 : i ≤ b₁ := by omega
  have hj0_lt_b1 : j₀ < b₁ := by omega
  have hUV : U ⊆ V := biUnion_subset.mpr fun s hs =>
    hsub s (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega)
  have hR0V : R₀ ⊆ V := sdiff_subset.trans (hsub j₀ hj0_1 (by omega))
  have hR0_card : R₀.card ≤ Δ - 1 := by
    have h1 := card_sdiff_add_card_eq_card hM0_sub
    have h2 := hM0_fan.2.2.2.1
    dsimp only [R₀] at h1 ⊢; omega
  -- Step 1: Parent walk `x →^{i - (j₀ + 1)} y` from `L (j₀ + 1)` forbids short walks `y → M₀`:
  have hpath_up : ∀ t, j₀ + 1 + t ≤ b₁ → ∀ z ∈ L (j₀ + 1 + t),
      ∃ x ∈ L (j₀ + 1), Walk D V x z t := by
    intro t
    induction t with
    | zero => intro _ z hz; exact ⟨z, hz, .refl z⟩
    | succ t ih =>
      intro htb z hz
      obtain ⟨p, hp, hpz⟩ := hparent (j₀ + 1 + t + 1) (by omega) (by omega) z hz
      rw [Nat.add_sub_cancel] at hp
      obtain ⟨x, hx, wk⟩ := ih (by omega) p hp
      exact ⟨x, hx, wk.snoc (hsub (j₀ + 1 + t + 1) (by omega) htb hz) hpz⟩
  have hi_eq : j₀ + 1 + (i - (j₀ + 1)) = i := by omega
  have hyL' : y ∈ L (j₀ + 1 + (i - (j₀ + 1))) := by rwa [hi_eq]
  obtain ⟨x_top, hx_top, wk_top⟩ := hpath_up (i - (j₀ + 1)) (by omega) y hyL'
  have hno_M0 : ∀ u ∈ M₀, ∀ m, m + (i - (j₀ + 1)) + 2 * Δ ≤ q → ¬ Walk D V y u m := by
    intro u huM m hm wk
    exact minFanDelta_no_short_walk_T_to_N' (by omega) (by omega) free reg hM0_fan
      hx_top huM (by omega) (wk_top.append wk)
  -- Assume for contradiction `w ∈ outN D V y ∩ (Icc 1 j₀).biUnion L`:
  refine disjoint_left.mpr fun w hwy hwI => ?_
  obtain ⟨hwV, hyw⟩ := mem_outN.mp hwy
  -- Step 2: Produce a walk `y →^{≤ Δ} w₀ ∈ U` (kills `j₀ = 1` automatically too!):
  have hex_U : ∃ w₀ ∈ U, ∃ l ≤ Δ, Walk D V y w₀ l := by
    obtain ⟨s0, hs0, hws0⟩ := mem_biUnion.mp hwI
    obtain ⟨hs0_1, hs0_j0⟩ := mem_Icc.mp hs0
    by_cases hs0_lt : s0 ≤ j₀ - 1
    · exact ⟨w, mem_biUnion.mpr ⟨s0, mem_Icc.mpr ⟨hs0_1, hs0_lt⟩, hws0⟩,
        1, by omega, .step hwV hyw (.refl w)⟩
    · have hs0_eq : s0 = j₀ := by omega
      have hwLj0 : w ∈ L j₀ := hs0_eq ▸ hws0
      have hwNotM0 : w ∉ M₀ := fun hwM =>
        hno_M0 w hwM 1 (by omega) (.step hwV hyw (.refl w))
      have hwR0 : w ∈ R₀ := mem_sdiff.mpr ⟨hwLj0, hwNotM0⟩
      have hR0_pos : 1 ≤ R₀.card := card_pos.mpr ⟨w, hwR0⟩
      set R_reach := ball D R₀ w (R₀.card - 1)
      have hR_sub : R_reach ⊆ R₀ := ball_subset
      have hR_closed : ∀ z ∈ R_reach, outN D R₀ z ⊆ R_reach := by
        intro z hz u hu
        obtain ⟨_, l, hl, wkz⟩ := mem_ball.mp hz
        obtain ⟨huR0, hzu⟩ := mem_outN.mp hu
        obtain ⟨len, p, hp0, hpL, hpMem, hparc, hmin⟩ :=
          exists_shortest_path_fun hwR0 ⟨l + 1, wkz.snoc huR0 hzu⟩
        have hinj : Set.InjOn p (range (len + 1) : Set ℕ) := by
          intro a ha b hb heq
          exact (shortest_walk_subpath (fun k _ hk => hpMem k hk) hparc
            (by rw [hp0, hpL]; exact hmin)).2 a b
            (by have := mem_range.mp ha; omega) (by have := mem_range.mp hb; omega) heq
        have himg_sub : (range (len + 1)).image p ⊆ R₀ := by
          intro z' hz'
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hz'
          exact hpMem k (by have := mem_range.mp hk; omega)
        have hlen_le : len ≤ R₀.card - 1 := by
          have hc := card_le_card himg_sub
          rw [card_image_of_injOn hinj, card_range] at hc
          omega
        have wkp := walk_of_path_fun (fun k _ hk => hpMem k hk) hparc 0 len (Nat.zero_le len) le_rfl
        rw [hp0, hpL, Nat.sub_zero] at wkp
        exact mem_ball.mpr ⟨huR0, len, hlen_le, wkp⟩
      have hR_card_q : R_reach.card ≤ q := by
        have := card_le_card hR_sub; omega
      obtain ⟨z', hz'R, hz'sink⟩ := exists_sink (free.mono_set (hR_sub.trans hR0V))
        ⟨w, self_mem_ball hwR0⟩ hR_card_q
      obtain ⟨hz'R0, lz, hlz, wkz'⟩ := mem_ball.mp hz'R
      have hz'Lj0 : z' ∈ L j₀ := (mem_sdiff.mp hz'R0).1
      have hwk_yz' : Walk D V y z' (lz + 1) :=
        .step hwV hyw (wkz'.mono hR0V)
      -- Every out-neighbor of `z'` avoids `R₀` (sink) and `M₀` (Step 1), hence lands in `U ∪ L (j₀ + 1)`:
      have hz'_out_sub : outN D V z' ⊆ U ∪ L (j₀ + 1) := by
        intro u hu
        have huStep := hstep j₀ hj0_1 hj0_lt_b1 z' hz'Lj0 hu
        obtain ⟨su, hsu, husu⟩ := mem_biUnion.mp huStep
        obtain ⟨hsu1, hsuj⟩ := mem_Icc.mp hsu
        by_cases hsuU : su ≤ j₀ - 1
        · exact mem_union_left _ (mem_biUnion.mpr ⟨su, mem_Icc.mpr ⟨hsu1, hsuU⟩, husu⟩)
        · by_cases hsuj0 : su = j₀
          · exfalso
            have huLj0 : u ∈ L j₀ := hsuj0 ▸ husu
            by_cases huM0 : u ∈ M₀
            · exact hno_M0 u huM0 (lz + 2) (by omega)
                (hwk_yz'.snoc (hM0_fan.1 huM0) (mem_outN.mp hu).2)
            · have huR0 : u ∈ R₀ := mem_sdiff.mpr ⟨huLj0, huM0⟩
              have huRr : u ∈ R_reach := hR_closed z' hz'R (mem_outN.mpr ⟨huR0, (mem_outN.mp hu).2⟩)
              exact hz'sink u huRr (mem_outN.mp hu).2
          · have hsu_next : su = j₀ + 1 := by omega
            exact mem_union_right _ (hsu_next ▸ husu)
      have hex_outU : (outN D V z' ∩ U).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hsubT : outN D V z' ⊆ L (j₀ + 1) := by
          intro u hu
          rcases mem_union.mp (hz'_out_sub hu) with huU | huT
          · exfalso
            have : u ∈ outN D V z' ∩ U := mem_inter.mpr ⟨hu, huU⟩
            rw [hemp] at this; exact notMem_empty u this
          · exact huT
        have hc1 := card_le_card hsubT
        have hc2 := reg z' (hR0V hz'R0)
        have hc3 := hM0_fan.2.2.2.2.2.1
        omega
      obtain ⟨w₀, hw₀⟩ := hex_outU
      obtain ⟨hw₀out, hw₀U⟩ := mem_inter.mp hw₀
      exact ⟨w₀, hw₀U, lz + 2, by omega, hwk_yz'.snoc (hUV hw₀U) (mem_outN.mp hw₀out).2⟩
  obtain ⟨w₀, hw₀U, l₀, hl₀_le, wk_y_w0⟩ := hex_U
  -- Step 3 & 4: Uniform `q`-out-degree in `U` and `AboveDiagonalAll` recurrence on `S k := ball D U w₀ k`:
  set D_rad := q - (i - j₀) - 3 * Δ
  have hD_pos : 1 ≤ D_rad := by omega
  let S : ℕ → Finset ℕ := fun k => ball D U w₀ k
  have hS_rec : ∀ k, 1 ≤ k → k ≤ D_rad →
      (q - 1) * (S (k - 1)).card + q * q ≤ q * (S k).card := by
    intro k hk1 hkD
    have hS_sub_U : S (k - 1) ⊆ U := ball_subset
    have hS_mono : S (k - 1) ⊆ S k := ball_mono (by omega)
    have hdeg_Sk : ∀ u ∈ S (k - 1), q ≤ (outN D (S k) u).card := by
      intro u huS
      obtain ⟨huU, lu, hlu, wku⟩ := mem_ball.mp huS
      obtain ⟨su, hsu, husu⟩ := mem_biUnion.mp huU
      obtain ⟨hsu1, hsuj⟩ := mem_Icc.mp hsu
      have hout_sub : outN D V u ⊆ S k ∪ R₀ := by
        intro z hz
        have hzStep := hstep su hsu1 (by omega) u husu hz
        obtain ⟨sz, hsz, hzsz⟩ := mem_biUnion.mp hzStep
        obtain ⟨hsz1, hszu⟩ := mem_Icc.mp hsz
        by_cases hszU : sz ≤ j₀ - 1
        · have hzU : z ∈ U := mem_biUnion.mpr ⟨sz, mem_Icc.mpr ⟨hsz1, hszU⟩, hzsz⟩
          exact mem_union_left _ (mem_ball.mpr ⟨hzU, lu + 1, by omega, wku.snoc hzU (mem_outN.mp hz).2⟩)
        · have hszj0 : sz = j₀ := by omega
          have hzLj0 : z ∈ L j₀ := hszj0 ▸ hzsz
          by_cases hzM0 : z ∈ M₀
          · exfalso
            have wk_yz : Walk D V y z (l₀ + lu + 1) :=
              (wk_y_w0.append (wku.mono hUV)).snoc (hM0_fan.1 hzM0) (mem_outN.mp hz).2
            exact hno_M0 z hzM0 (l₀ + lu + 1) (by dsimp only [D_rad] at hkD; omega) wk_yz
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hzLj0, hzM0⟩)
      have hsplit : outN D V u ⊆ outN D (S k) u ∪ R₀ := fun z hz => by
        rcases mem_union.mp (hout_sub hz) with hzSk | hzR0
        · exact mem_union_left _ (mem_outN.mpr ⟨hzSk, (mem_outN.mp hz).2⟩)
        · exact mem_union_right _ hzR0
      have hc := (reg u (hUV huU)).ge.trans ((card_le_card hsplit).trans (card_union_le _ _))
      omega
    set Lstar := S k \ S (k - 1)
    have hcard_Sk : (S k).card = (S (k - 1)).card + Lstar.card := by
      have := card_sdiff_add_card_eq_card hS_mono
      dsimp only [Lstar]; omega
    by_cases hLq : q ≤ Lstar.card
    · rw [hcard_Sk]
      have h1 : (q - 1) * (S (k - 1)).card ≤ q * (S (k - 1)).card := Nat.mul_le_mul_right _ (by omega)
      have h2 : q * q ≤ q * Lstar.card := Nat.mul_le_mul_left q hLq
      nlinarith only [h1, h2]
    · set d' := q - Lstar.card
      have hd'1 : 1 ≤ d' := by omega
      have hd'q : d' ≤ q := by omega
      have hdeg_prev : ∀ u ∈ S (k - 1), d' ≤ (outN D (S (k - 1)) u).card := by
        intro u hu
        have hsplit : outN D (S k) u ⊆ outN D (S (k - 1)) u ∪ Lstar := fun z hz => by
          obtain ⟨hzSk, huz⟩ := mem_outN.mp hz
          by_cases hzp : z ∈ S (k - 1)
          · exact mem_union_left _ (mem_outN.mpr ⟨hzp, huz⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hzSk, hzp⟩)
        have hc := (hdeg_Sk u hu).trans ((card_le_card hsplit).trans (card_union_le _ _))
        omega
      have hbig := above_diagonal_all (q := q) (r := d') hd'q D (S (k - 1))
        ⟨w₀, self_mem_ball hw₀U⟩ hdeg_prev (free.mono_set (hS_sub_U.trans hUV))
      rw [hcard_Sk]
      have hmul_sub : q * d' + q * Lstar.card = q * q := by
        rw [← Nat.mul_add]; congr 1; dsimp only [d']; omega
      have hq1 : (q - 1) * (S (k - 1)).card + (S (k - 1)).card = q * (S (k - 1)).card := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.succ_mul]
      nlinarith only [hbig, hmul_sub, hq1]
  -- Step 5: Telescoping in `ℝ` + 6-term positive Bernstein certificate → contradiction!
  set qR : ℝ := (q : ℝ)
  have hqR_pos : 0 < qR := Nat.cast_pos.mpr (by omega)
  have hqR_ge1 : 1 ≤ qR := by dsimp only [qR]; exact_mod_cast (show 1 ≤ q by omega)
  have h1m_nn : 0 ≤ 1 - 1 / qR := by
    have : 1 / qR ≤ 1 := div_le_one_of_le₀ hqR_ge1 hqR_pos.le
    linarith
  have hS_tele : ∀ k ≤ D_rad, qR ^ 2 - ((S k).card : ℝ) ≤ (1 - 1 / qR) ^ k * qR ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have hnn : (0 : ℝ) ≤ ((S 0).card : ℝ) := Nat.cast_nonneg _
      simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
      intro hkD
      have hprev := ih (by omega)
      have hrecN := hS_rec (k + 1) (by omega) hkD
      rw [Nat.add_sub_cancel] at hrecN
      have hrecR : (qR - 1) * ((S k).card : ℝ) + qR ^ 2 ≤ qR * ((S (k + 1)).card : ℝ) := by
        have h1 : (((q - 1) * (S k).card + q * q : ℕ) : ℝ) ≤ ((q * (S (k + 1)).card : ℕ) : ℝ) := by
          exact_mod_cast hrecN
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)] at h1
        dsimp only [qR]; push_cast at h1 ⊢; linarith
      have hstepR : qR ^ 2 - ((S (k + 1)).card : ℝ) ≤ (1 - 1 / qR) * (qR ^ 2 - ((S k).card : ℝ)) := by
        have hmul : qR * (qR ^ 2 - ((S (k + 1)).card : ℝ)) ≤
            qR * ((1 - 1 / qR) * (qR ^ 2 - ((S k).card : ℝ))) := by
          have hrhs : qR * ((1 - 1 / qR) * (qR ^ 2 - ((S k).card : ℝ))) =
              (qR - 1) * (qR ^ 2 - ((S k).card : ℝ)) := by field_simp [hqR_pos.ne']
          rw [hrhs]; nlinarith only [hrecR]
        exact le_of_mul_le_mul_left hmul hqR_pos
      have hmul_ih := mul_le_mul_of_nonneg_left hprev h1m_nn
      rw [pow_succ' (1 - 1 / qR) k]
      have hassoc : (1 - 1 / qR) * ((1 - 1 / qR) ^ k * qR ^ 2) =
          (1 - 1 / qR) * (1 - 1 / qR) ^ k * qR ^ 2 := by ring
      linarith only [hstepR, hmul_ih, hassoc]
  have hSD := hS_tele D_rad le_rfl
  have hSD_le_U : ((S D_rad).card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast card_le_card (ball_subset : S D_rad ⊆ U)
  have h1m_U : 1 - (U.card : ℝ) / qR ^ 2 ≤ (1 - 1 / qR) ^ D_rad := by
    have hq2_pos : 0 < qR ^ 2 := sq_pos_of_pos hqR_pos
    have hmul : qR ^ 2 * (1 - (U.card : ℝ) / qR ^ 2) ≤ qR ^ 2 * (1 - 1 / qR) ^ D_rad := by
      have hlhs : qR ^ 2 * (1 - (U.card : ℝ) / qR ^ 2) = qR ^ 2 - (U.card : ℝ) := by
        field_simp [hq2_pos.ne']
      rw [hlhs]; linarith only [hSD, hSD_le_U]
    exact le_of_mul_le_mul_left hmul hq2_pos
  have hpow_exp : (1 - 1 / qR) ^ D_rad ≤ Real.exp (-((D_rad : ℝ) / qR)) := by
    have h1 : 1 - 1 / qR ≤ Real.exp (-(1 / qR)) := by
      have := Real.add_one_le_exp (-(1 / qR)); linarith
    have h2 : (1 - 1 / qR) ^ D_rad ≤ Real.exp (-(1 / qR)) ^ D_rad :=
      pow_le_pow_left₀ h1m_nn h1 D_rad
    rw [← Real.exp_nat_mul] at h2
    have harg : (D_rad : ℝ) * -(1 / qR) = -((D_rad : ℝ) / qR) := by ring
    rwa [harg] at h2
  set α : ℝ := (j₀ : ℝ) / qR
  set x₀ : ℝ := (19 : ℝ) / 50 + α
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg j₀) hqR_pos.le
  have hα_half : α ≤ 1 / 2 := by
    dsimp only [α]
    rw [div_le_div_iff₀ hqR_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [qR]; exact_mod_cast (show j₀ * 2 ≤ 1 * q by omega)
  have hD_ge : x₀ ≤ (D_rad : ℝ) / qR := by
    have hN : q + 2 * j₀ ≤ 2 * D_rad + 5 * Δ := by dsimp only [D_rad]; omega
    have hR : qR + 2 * (j₀ : ℝ) ≤ 2 * (D_rad : ℝ) + 5 * (Δ : ℝ) := by
      dsimp only [qR]; exact_mod_cast hN
    have h25R : 25 * (Δ : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast h25Δ
    have h2D : (19 : ℝ) / 25 * qR + 2 * (j₀ : ℝ) ≤ 2 * (D_rad : ℝ) := by linarith only [hR, h25R]
    have hmul : (2 * qR) * x₀ ≤ (2 * qR) * ((D_rad : ℝ) / qR) := by
      have hlhs : (2 * qR) * x₀ = (19 : ℝ) / 25 * qR + 2 * (j₀ : ℝ) := by
        dsimp only [x₀, α]; field_simp [hqR_pos.ne']; ring
      have hrhs : (2 * qR) * ((D_rad : ℝ) / qR) = 2 * (D_rad : ℝ) := by
        field_simp [hqR_pos.ne']
      rw [hlhs, hrhs]; exact h2D
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hU_le : (U.card : ℝ) / qR ^ 2 ≤ α + 1 / 25 := by
    have hU_N : 25 * U.card ≤ 25 * j₀ * q + q * q := by
      have h1 : (j₀ - 1) * (q + Δ) + (q + Δ) = j₀ * (q + Δ) := by
        cases j₀ with
        | zero => omega
        | succ j' => simp [Nat.succ_mul]
      have h2 : U.card + q ≤ j₀ * q + j₀ * Δ + 3 * Δ := by nlinarith only [hU_card, h1]
      have h3 : U.card ≤ j₀ * q + j₀ * Δ := by omega
      have h4 : j₀ * (25 * Δ) ≤ q * q := Nat.mul_le_mul (by omega) h25Δ
      nlinarith only [h3, h4]
    have hU_R : 25 * (U.card : ℝ) ≤ 25 * (j₀ : ℝ) * qR + qR ^ 2 := by
      have hcast : ((25 * U.card : ℕ) : ℝ) ≤ ((25 * j₀ * q + q * q : ℕ) : ℝ) := by
        exact_mod_cast hU_N
      dsimp only [qR]; push_cast at hcast ⊢; linarith
    have hmul : (25 * qR ^ 2) * ((U.card : ℝ) / qR ^ 2) ≤ (25 * qR ^ 2) * (α + 1 / 25) := by
      have hlhs : (25 * qR ^ 2) * ((U.card : ℝ) / qR ^ 2) = 25 * (U.card : ℝ) := by
        field_simp [hqR_pos.ne']
      have hrhs : (25 * qR ^ 2) * (α + 1 / 25) = 25 * (j₀ : ℝ) * qR + qR ^ 2 := by
        dsimp only [α]; field_simp [hqR_pos.ne']
      rw [hlhs, hrhs]; exact hU_R
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hexp_le1 : (1 - (U.card : ℝ) / qR ^ 2) * Real.exp x₀ ≤ 1 := by
    have h1 : 1 - (U.card : ℝ) / qR ^ 2 ≤ Real.exp (-x₀) :=
      (h1m_U.trans hpow_exp).trans (Real.exp_le_exp.mpr (by linarith only [hD_ge]))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x₀).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    exact h2
  set v : ℝ := 2 * α
  set u : ℝ := 1 - 2 * α
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have huv : u + v = 1 := by dsimp only [u, v]; ring
  have hlhs1_ge : (48 * (u + v) - 25 * v) / 50 ≤ 1 - (U.card : ℝ) / qR ^ 2 := by
    have heq : (48 * (u + v) - 25 * v) / 50 = 1 - (α + 1 / 25) := by
      dsimp only [u, v]; ring
    linarith only [hU_le, heq]
  have hlhs1_nn : 0 ≤ (48 * (u + v) - 25 * v) / 50 := by
    rw [huv]; linarith only [hα_half, show v ≤ 1 by dsimp only [v]; linarith]
  have hexp_ge : ((219 * (u + v) + 25 * v) / 200) ^ 4 ≤ Real.exp x₀ := by
    have h1 : 1 + x₀ / 4 ≤ Real.exp (x₀ / 4) := by
      have := Real.add_one_le_exp (x₀ / 4); linarith
    have hnn : 0 ≤ 1 + x₀ / 4 := by dsimp only [x₀]; linarith
    have h4 : (1 + x₀ / 4) ^ 4 ≤ Real.exp (x₀ / 4) ^ 4 := pow_le_pow_left₀ hnn h1 4
    rw [← Real.exp_nat_mul] at h4
    have harg : ((4 : ℕ) : ℝ) * (x₀ / 4) = x₀ := by push_cast; ring
    have hbase : (219 * (u + v) + 25 * v) / 200 = 1 + x₀ / 4 := by
      dsimp only [u, v, x₀]; ring
    rw [harg] at h4; rwa [← hbase] at h4
  have hprod_le1 : ((48 * (u + v) - 25 * v) / 50) * ((219 * (u + v) + 25 * v) / 200) ^ 4 ≤ 1 := by
    have h1 := mul_le_mul hlhs1_ge hexp_ge (by positivity) (by linarith only [hlhs1_ge, hlhs1_nn])
    linarith only [h1, hexp_le1]
  have hpoly_le : (48 * (u + v) - 25 * v) * (219 * (u + v) + 25 * v) ^ 4 ≤
      80000000000 * (u + v) ^ 5 := by
    have hmul : 80000000000 * (((48 * (u + v) - 25 * v) / 50) *
        ((219 * (u + v) + 25 * v) / 200) ^ 4) ≤ 80000000000 * 1 :=
      mul_le_mul_of_nonneg_left hprod_le1 (by norm_num)
    have hlhs : 80000000000 * (((48 * (u + v) - 25 * v) / 50) *
        ((219 * (u + v) + 25 * v) / 200) ^ 4) =
        (48 * (u + v) - 25 * v) * (219 * (u + v) + 25 * v) ^ 4 := by ring
    rw [hlhs, mul_one] at hmul
    have hrhs : 80000000000 * (u + v) ^ 5 = (80000000000 : ℝ) := by rw [huv]; norm_num
    rw [hrhs]
    exact hmul
  -- SymPy-verified 6-term positive Bernstein certificate (`u, v ≥ 0`, `u + v = 1`):
  have hpoly_pos : 0 < (48 * (u + v) - 25 * v) * (219 * (u + v) + 25 * v) ^ 4 -
      80000000000 * (u + v) ^ 5 := by
    have hid : (48 * (u + v) - 25 * v) * (219 * (u + v) + 25 * v) ^ 4 -
        80000000000 * (u + v) ^ 5 =
        30412361008 * u ^ 5 + 144971970215 * u ^ 4 * v + 258138603280 * u ^ 3 * v ^ 2 +
          204868254880 * u ^ 2 * v ^ 3 + 62823338240 * u * v ^ 4 + 1524311808 * v ^ 5 := by ring
    rw [hid]
    have ht1 : 0 ≤ 30412361008 * u ^ 5 := by positivity
    have ht2 : 0 ≤ 144971970215 * u ^ 4 * v := by positivity
    have ht3 : 0 ≤ 258138603280 * u ^ 3 * v ^ 2 := by positivity
    have ht4 : 0 ≤ 204868254880 * u ^ 2 * v ^ 3 := by positivity
    have ht5 : 0 ≤ 62823338240 * u * v ^ 4 := by positivity
    have ht6 : 0 ≤ 1524311808 * v ^ 5 := by positivity
    by_cases hu12 : (1 : ℝ) / 2 ≤ u
    · have h1 : (0 : ℝ) < 30412361008 * u ^ 5 := by positivity
      linarith only [h1, ht2, ht3, ht4, ht5, ht6]
    · have hv12 : (1 : ℝ) / 2 ≤ v := by linarith only [huv, hu12]
      have h6 : (0 : ℝ) < 1524311808 * v ^ 5 := by positivity
      linarith only [ht1, ht2, ht3, ht4, ht5, h6]
  linarith only [hpoly_le, hpoly_pos]

/-- **Exact Stationary Redistribution Identity (`E_μ[L - g + K_ψ g] = E_μ[L]`):**
For any stationary measure `IsTiltedStationary D V b₁ ψ μ` and any `L, g : ℕ → ℝ`,
  `∑ v ∈ V, μ v * (L v - g v + ∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) = ∑ v ∈ V, μ v * L v`. -/
theorem tilted_expect_redistribution_eq {D : CH.Digraph} {V : Finset ℕ} {b₁ : ℕ}
    {ψ μ L g : ℕ → ℝ}
    (hstat_all : IsTiltedStationary D V b₁ ψ μ) :
    let Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
    ∑ v ∈ V, μ v * (L v - g v + ∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) =
      ∑ v ∈ V, μ v * L v := by
  classical
  obtain ⟨_, _, hstat⟩ := hstat_all
  intro Z
  have hKg_eq : ∑ v ∈ V, μ v * (∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) =
      ∑ u ∈ V, μ u * g u := by
    have hinner : ∀ v ∈ V, μ v * (∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) =
        ∑ u ∈ V, μ v * (if u ∈ puncture D V v b₁ then (ψ u / Z v) * g u else 0) := by
      intro v hv
      have hflt : V.filter (fun u => u ∈ puncture D V v b₁) = puncture D V v b₁ := by
        ext u; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hm => puncture_sub hv hm
      rw [← mul_sum, ← sum_filter, hflt]
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun u hu => ?_
    have hfac : ∀ v ∈ V, μ v * (if u ∈ puncture D V v b₁ then (ψ u / Z v) * g u else 0) =
        (μ v * (if u ∈ puncture D V v b₁ then ψ u / Z v else 0)) * g u := fun v _ => by
      split_ifs <;> ring
    rw [sum_congr rfl hfac, ← sum_mul]
    dsimp only [Z]
    rw [← hstat u hu]
  have hsplit : ∑ v ∈ V, μ v * (L v - g v + ∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) =
      (∑ v ∈ V, μ v * L v) - (∑ v ∈ V, μ v * g v) +
        ∑ v ∈ V, μ v * (∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) := by
    have h1 : ∀ v ∈ V, μ v * (L v - g v + ∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) =
        μ v * L v - μ v * g v + μ v * (∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u) :=
      fun v _ => by ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib]
  linarith only [hsplit, hKg_eq]

/-- **Abstract Geometric-Series Drop-Frequency Conservation (`GeomSeriesPotentialR1`, `ε = 2 / (r - 1)`):**
Encapsulates the Route 1B conservation inequality `γ * μ(F_full) ≤ E_μ[δ_b]` with respect to the
`(r - 1)`-tilted stationary measure `ψ = coneTiltWeight (q + Δ - 1) F_full`.
- For **odd `q`**, ANY `0 < γ` closes `((8 * Δ + 6) * (Δ - 1)) / (q + Δ - 1) < min (3 / 4) γ`
  (at Wave 4A's Route 1B value `γ = 436 / 1000`, asymptotic `Δ ≤ 0.23 √q`, 100% immune to the
  consecutive-drop obstruction `G(b, Δ)`!).
- For **even `q`**, ANY `1 / 2 < γ` (ideal `1 - e⁻¹ ≈ 0.632`) closes
  `((8 * Δ + 6) * (Δ - 1)) / (q + Δ - 1) < min (7 / 10) (2 * γ - 1)`. -/
structure GeomSeriesPotentialR1 (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ)
    (δb : ℕ → ℝ) (γ : ℝ) : Prop where
  hγ0 : 0 < γ
  hδb0 : ∀ v ∈ V, 0 ≤ δb v
  hδb1 : ∀ v ∈ V, δb v ≤ 1
  hcons : ∀ μ : ℕ → ℝ,
    IsTiltedStationary D V (q / 2) (coneTiltWeight (q + Δ - 1) (parabolicFanN D V q Δ)) μ →
      γ * (∑ w ∈ parabolicFanN D V q Δ, μ w) ≤ ∑ v ∈ V, μ v * δb v

/-- **Wave 4B Master Parabolic Ball-Walk Theorem (Odd `q`, `ε = 2 / (r - 1)`):**
Proves `q * (q + Δ) < V.card` for every nonempty `q`-free `(q + Δ)`-out-regular digraph `(D, V)`
with odd `q ≥ 65`, `3 ≤ Δ`, `57 + 4 * Δ ≤ q`, `6 * Δ ≤ q`, `70 * (q + Δ) ^ 2 < q ^ 3`,
drop-frequency conservation `GeomSeriesPotentialR1`, parabolic cone bound
  `((8 * Δ + 6) * (Δ - 1)) / (q + Δ - 1) < min (3 / 4) γ`,
and the non-clean `V \ V₀^q` pointwise discharging hypothesis `hnonV0`. -/
theorem ballWalk_parabolic_odd {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ} {γ : ℝ}
    (hq65 : 65 ≤ q) (hodd : q % 2 = 1) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q)
    (h6Δ : 6 * Δ ≤ q) (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (ne : V.Nonempty) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hgeom : GeomSeriesPotentialR1 D V q Δ (pbjDropB D V q Δ (q / 2)) γ)
    (hcone : (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((q + Δ - 1 : ℕ) : ℝ) < min ((3 : ℝ) / 4) γ)
    (hnonV0 : ∀ v ∈ V, ¬ IsCleanV0 D V q Δ (q / 2) v →
      let F_full := parabolicFanN D V q Δ
      let r := q + Δ
      let b₁ := q / 2
      let b₂ := b₁ + 1
      let ψ := coneTiltWeight (r - 1) F_full
      let Zv := ∑ u ∈ puncture D V v b₁, ψ u
      let L := pbjLpsi D V q Δ b₁ b₂
      let g := pbjRedistG D V q Δ b₁ b₂
      let Kg := ∑ u ∈ puncture D V v b₁, (ψ u / Zv) * g u
      let bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
      (v ∉ F_full → (-1 : ℝ) / 4 + pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg) ∧
      (v ∈ F_full → (-1 : ℝ) + pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg)) :
    q * (q + Δ) < V.card := by
  classical
  set r := q + Δ
  set b₁ := q / 2
  set b₂ := b₁ + 1
  set F_full := parabolicFanN D V q Δ
  set ψ := coneTiltWeight (r - 1) F_full
  set Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
  set L := pbjLpsi D V q Δ b₁ b₂
  set g := pbjRedistG D V q Δ b₁ b₂
  set Kg : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u
  set bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hbsum : b₁ + b₂ = q := by dsimp only [b₁, b₂]; omega
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card := fun v hv => by
    have hp1 : r ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have hpb : r ≤ (puncture D V v b₁).card := hp1.trans (card_le_card (puncture_mono (show 1 ≤ b₁ by dsimp only [b₁]; omega)))
    dsimp only [r] at hpb; omega
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => pbj_coneTiltWeight_pos w
  obtain ⟨μ, hstat_all⟩ := pbj_exists_tilted_stationary ne hppos hψpos
  have ⟨hnn, hsum, _⟩ := hstat_all
  have hM1_pos : (0 : ℝ) < ((r * b₁ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by dsimp only [r]; omega) (by dsimp only [b₁]; omega))
  have hMsumR : ((r * b₁ : ℕ) : ℝ) + ((r * b₂ : ℕ) : ℝ) = ((q * r : ℕ) : ℝ) := by
    exact_mod_cast (show r * b₁ + r * b₂ = q * r by rw [← Nat.mul_add, hbsum, Nat.mul_comm])
  have hglobal := tilted_global_avg_le_general (D := D) (V := V) (q := q) (r := r) (b₁ := b₁)
    (b₂ := b₂) (M₁R := ((r * b₁ : ℕ) : ℝ)) (M₂R := ((r * b₂ : ℕ) : ℝ)) (ψ := ψ) (μ := μ)
    free hbsum hppos hψpos hstat_all hM1_pos hMsumR
  dsimp only at hglobal
  have hL_def : ∀ v, (((puncture D V v b₂).card : ℝ) - ((r * b₂ : ℕ) : ℝ)) +
      ((r * b₁ : ℕ) : ℝ) * (Real.log ((∑ u ∈ puncture D V v b₁, ψ u) / ((r * b₁ : ℕ) : ℝ)) -
        Real.log (ψ v)) = L v := fun _ => rfl
  simp_rw [hL_def] at hglobal
  have hredist := tilted_expect_redistribution_eq (D := D) (V := V) (b₁ := b₁)
    (ψ := ψ) (μ := μ) (L := L) (g := g) hstat_all
  dsimp only at hredist
  -- Pointwise minorant across all `v ∈ V` (clean `V₀^q` + non-clean `hnonV0`):
  let m : ℕ → ℝ := fun v =>
    (if v ∈ F_full then (-1 : ℝ) else (-1 : ℝ) / 4) + pbjDropB D V q Δ b₁ v - bill
  have hpt : ∀ v ∈ V, m v ≤ L v - g v + Kg v := by
    intro v hv
    by_cases hcl : IsCleanV0 D V q Δ b₁ v
    · have hbd := parabolic_clean_V0_bound_odd hq65 hodd hΔ3 hlin h6Δ hwedge rfl rfl free reg hv hcl
      dsimp only at hbd
      dsimp only [m]
      by_cases hvF : v ∈ F_full
      · rw [ite_eq_left hvF]; exact hbd.2 hvF
      · rw [ite_eq_right hvF]; exact (hbd.1 hvF).le
    · have hbd := hnonV0 v hv hcl
      dsimp only at hbd
      dsimp only [m]
      by_cases hvF : v ∈ F_full
      · rw [ite_eq_left hvF]; exact hbd.2 hvF
      · rw [ite_eq_right hvF]; exact hbd.1 hvF
  have hsum_le : ∑ v ∈ V, μ v * m v ≤ ∑ v ∈ V, μ v * L v := by
    rw [← hredist]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt v hv) (hnn v hv)
  have hF_sub : F_full ⊆ V := parabolicFanN_subset D V q Δ
  set p : ℝ := ∑ w ∈ F_full, μ w
  have hp0 : 0 ≤ p := sum_nonneg fun w hw => hnn w (hF_sub hw)
  have hp1 : p ≤ 1 := by
    have := sum_le_sum_of_subset_of_nonneg hF_sub (fun v hv _ => hnn v hv)
    linarith only [this, hsum]
  have hsum_m : ∑ v ∈ V, μ v * m v =
      (-1 : ℝ) / 4 - (3 : ℝ) / 4 * p + (∑ v ∈ V, μ v * pbjDropB D V q Δ b₁ v) - bill := by
    have h1 : ∀ v ∈ V, μ v * m v =
        μ v * ((-1 : ℝ) / 4 - bill) + μ v * (if v ∈ F_full then (-3 : ℝ) / 4 else 0) +
          μ v * pbjDropB D V q Δ b₁ v := fun v _ => by
      dsimp only [m]; split_ifs <;> ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← sum_mul, hsum, one_mul,
        pbj_sum_mul_ite_mem hF_sub]
    dsimp only [p]; ring
  have hcons : γ * p ≤ ∑ v ∈ V, μ v * pbjDropB D V q Δ b₁ v := hgeom.hcons μ hstat_all
  have hmix : min ((3 : ℝ) / 4) γ ≤ (3 : ℝ) / 4 * (1 - p) + γ * p := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left ((3 : ℝ) / 4) γ) (by linarith only [hp1] : 0 ≤ 1 - p)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right ((3 : ℝ) / 4) γ) hp0
    linarith only [h1, h2]
  have hgt : (-1 : ℝ) < ∑ v ∈ V, μ v * L v := by
    have hcone' : bill < min ((3 : ℝ) / 4) γ := hcone
    linarith only [hsum_le, hsum_m, hcons, hmix, hcone']
  have hVcardR : ((q * r : ℕ) : ℝ) < (V.card : ℝ) := by linarith only [hgt, hglobal]
  exact_mod_cast hVcardR

/-- Odd-`q` contradiction form of `ballWalk_parabolic_odd`. -/
theorem parabolic_odd_contradiction {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ} {γ : ℝ}
    (hodd : Odd q) (hq65 : 65 ≤ q) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q)
    (h6Δ : 6 * Δ ≤ q) (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (ne : V.Nonempty) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hcard : V.card ≤ q * (q + Δ))
    (hgeom : GeomSeriesPotentialR1 D V q Δ (pbjDropB D V q Δ (q / 2)) γ)
    (hcone : (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((q + Δ - 1 : ℕ) : ℝ) < min ((3 : ℝ) / 4) γ)
    (hnonV0 : ∀ v ∈ V, ¬ IsCleanV0 D V q Δ (q / 2) v →
      let F_full := parabolicFanN D V q Δ
      let r := q + Δ
      let b₁ := q / 2
      let b₂ := b₁ + 1
      let ψ := coneTiltWeight (r - 1) F_full
      let Zv := ∑ u ∈ puncture D V v b₁, ψ u
      let L := pbjLpsi D V q Δ b₁ b₂
      let g := pbjRedistG D V q Δ b₁ b₂
      let Kg := ∑ u ∈ puncture D V v b₁, (ψ u / Zv) * g u
      let bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
      (v ∉ F_full → (-1 : ℝ) / 4 + pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg) ∧
      (v ∈ F_full → (-1 : ℝ) + pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg)) :
    False := by
  obtain ⟨k, hk⟩ := hodd
  have hlt := ballWalk_parabolic_odd hq65 (by omega) hΔ3 hlin h6Δ hwedge ne free reg hgeom hcone hnonV0
  omega

/-- **Wave 4B Master Parabolic Ball-Walk Theorem (Even `q`, `ε = 2 / (r - 1)`):**
Symmetric `(b₁, b₁)` counterpart at even `q = 2 * b₁`: proves `q * (q + Δ) < V.card` whenever
  `((8 * Δ + 6) * (Δ - 1)) / (q + Δ - 1) < min (7 / 10) (2 * γ - 1)`
(requiring `1 / 2 < γ`, automatically implied by `hcone` and `0 ≤ bill`). -/
theorem ballWalk_parabolic_even {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ} {γ : ℝ}
    (hq65 : 65 ≤ q) (heven : q % 2 = 0) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q)
    (h6Δ : 6 * Δ ≤ q) (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (ne : V.Nonempty) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hgeom : GeomSeriesPotentialR1 D V q Δ (pbjDropB D V q Δ (q / 2)) γ)
    (hcone : (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((q + Δ - 1 : ℕ) : ℝ) <
      min ((7 : ℝ) / 10) (2 * γ - 1))
    (hnonV0 : ∀ v ∈ V, ¬ IsCleanV0 D V q Δ (q / 2) v →
      let F_full := parabolicFanN D V q Δ
      let r := q + Δ
      let b₁ := q / 2
      let ψ := coneTiltWeight (r - 1) F_full
      let Zv := ∑ u ∈ puncture D V v b₁, ψ u
      let L := pbjLpsi D V q Δ b₁ b₁
      let g := pbjRedistG D V q Δ b₁ b₁
      let Kg := ∑ u ∈ puncture D V v b₁, (ψ u / Zv) * g u
      let bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
      (v ∉ F_full → (-3 : ℝ) / 10 + 2 * pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg) ∧
      (v ∈ F_full → (-2 : ℝ) + 2 * pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg)) :
    q * (q + Δ) < V.card := by
  classical
  set r := q + Δ
  set b₁ := q / 2
  set F_full := parabolicFanN D V q Δ
  set ψ := coneTiltWeight (r - 1) F_full
  set Z : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, ψ u
  set L := pbjLpsi D V q Δ b₁ b₁
  set g := pbjRedistG D V q Δ b₁ b₁
  set Kg : ℕ → ℝ := fun v => ∑ u ∈ puncture D V v b₁, (ψ u / Z v) * g u
  set bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
  have hbsum : b₁ + b₁ = q := by dsimp only [b₁]; omega
  have hppos : ∀ v ∈ V, 0 < (puncture D V v b₁).card := fun v hv => by
    have hp1 : r ≤ (puncture D V v 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hv, reg v hv]
    have hpb : r ≤ (puncture D V v b₁).card := hp1.trans (card_le_card (puncture_mono (show 1 ≤ b₁ by dsimp only [b₁]; omega)))
    dsimp only [r] at hpb; omega
  have hψpos : ∀ w ∈ V, 0 < ψ w := fun w _ => pbj_coneTiltWeight_pos w
  obtain ⟨μ, hstat_all⟩ := pbj_exists_tilted_stationary ne hppos hψpos
  have ⟨hnn, hsum, _⟩ := hstat_all
  have hM1_pos : (0 : ℝ) < ((r * b₁ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by dsimp only [r]; omega) (by dsimp only [b₁]; omega))
  have hMsumR : ((r * b₁ : ℕ) : ℝ) + ((r * b₁ : ℕ) : ℝ) = ((q * r : ℕ) : ℝ) := by
    exact_mod_cast (show r * b₁ + r * b₁ = q * r by rw [← Nat.mul_add, hbsum, Nat.mul_comm])
  have hglobal := tilted_global_avg_le_general (D := D) (V := V) (q := q) (r := r) (b₁ := b₁)
    (b₂ := b₁) (M₁R := ((r * b₁ : ℕ) : ℝ)) (M₂R := ((r * b₁ : ℕ) : ℝ)) (ψ := ψ) (μ := μ)
    free hbsum hppos hψpos hstat_all hM1_pos hMsumR
  dsimp only at hglobal
  have hL_def : ∀ v, (((puncture D V v b₁).card : ℝ) - ((r * b₁ : ℕ) : ℝ)) +
      ((r * b₁ : ℕ) : ℝ) * (Real.log ((∑ u ∈ puncture D V v b₁, ψ u) / ((r * b₁ : ℕ) : ℝ)) -
        Real.log (ψ v)) = L v := fun _ => rfl
  simp_rw [hL_def] at hglobal
  have hredist := tilted_expect_redistribution_eq (D := D) (V := V) (b₁ := b₁)
    (ψ := ψ) (μ := μ) (L := L) (g := g) hstat_all
  dsimp only at hredist
  let m : ℕ → ℝ := fun v =>
    (if v ∈ F_full then (-2 : ℝ) else (-3 : ℝ) / 10) + 2 * pbjDropB D V q Δ b₁ v - bill
  have hpt : ∀ v ∈ V, m v ≤ L v - g v + Kg v := by
    intro v hv
    by_cases hcl : IsCleanV0 D V q Δ b₁ v
    · have hbd := parabolic_clean_V0_bound_even hq65 heven hΔ3 hlin h6Δ hwedge rfl free reg hv hcl
      dsimp only at hbd
      dsimp only [m]
      by_cases hvF : v ∈ F_full
      · rw [ite_eq_left hvF]; exact hbd.2 hvF
      · rw [ite_eq_right hvF]; exact (hbd.1 hvF).le
    · have hbd := hnonV0 v hv hcl
      dsimp only at hbd
      dsimp only [m]
      by_cases hvF : v ∈ F_full
      · rw [ite_eq_left hvF]; exact hbd.2 hvF
      · rw [ite_eq_right hvF]; exact hbd.1 hvF
  have hsum_le : ∑ v ∈ V, μ v * m v ≤ ∑ v ∈ V, μ v * L v := by
    rw [← hredist]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hpt v hv) (hnn v hv)
  have hF_sub : F_full ⊆ V := parabolicFanN_subset D V q Δ
  set p : ℝ := ∑ w ∈ F_full, μ w
  have hp0 : 0 ≤ p := sum_nonneg fun w hw => hnn w (hF_sub hw)
  have hp1 : p ≤ 1 := by
    have := sum_le_sum_of_subset_of_nonneg hF_sub (fun v hv _ => hnn v hv)
    linarith only [this, hsum]
  have hsum_m : ∑ v ∈ V, μ v * m v =
      (-3 : ℝ) / 10 - (17 : ℝ) / 10 * p + 2 * (∑ v ∈ V, μ v * pbjDropB D V q Δ b₁ v) - bill := by
    have h1 : ∀ v ∈ V, μ v * m v =
        μ v * ((-3 : ℝ) / 10 - bill) + μ v * (if v ∈ F_full then (-17 : ℝ) / 10 else 0) +
          2 * (μ v * pbjDropB D V q Δ b₁ v) := fun v _ => by
      dsimp only [m]; split_ifs <;> ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, ← sum_mul, hsum, one_mul,
        pbj_sum_mul_ite_mem hF_sub, ← mul_sum]
    dsimp only [p]; ring
  have hcons : γ * p ≤ ∑ v ∈ V, μ v * pbjDropB D V q Δ b₁ v := hgeom.hcons μ hstat_all
  have hmix : min ((7 : ℝ) / 10) (2 * γ - 1) ≤ (7 : ℝ) / 10 * (1 - p) + (2 * γ - 1) * p := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left ((7 : ℝ) / 10) (2 * γ - 1))
      (by linarith only [hp1] : 0 ≤ 1 - p)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right ((7 : ℝ) / 10) (2 * γ - 1)) hp0
    linarith only [h1, h2]
  have hgt : (-1 : ℝ) < ∑ v ∈ V, μ v * L v := by
    have hcone' : bill < min ((7 : ℝ) / 10) (2 * γ - 1) := hcone
    linarith only [hsum_le, hsum_m, hcons, hmix, hcone']
  have hVcardR : ((q * r : ℕ) : ℝ) < (V.card : ℝ) := by linarith only [hgt, hglobal]
  exact_mod_cast hVcardR

/-- Even-`q` contradiction form of `ballWalk_parabolic_even`. -/
theorem parabolic_even_contradiction {D : CH.Digraph} {V : Finset ℕ} {q Δ : ℕ} {γ : ℝ}
    (heven : Even q) (hq65 : 65 ≤ q) (hΔ3 : 3 ≤ Δ) (hlin : 57 + 4 * Δ ≤ q)
    (h6Δ : 6 * Δ ≤ q) (hwedge : 70 * (q + Δ) ^ 2 < q ^ 3)
    (ne : V.Nonempty) (free : QFree D V q) (reg : ∀ u ∈ V, (outN D V u).card = q + Δ)
    (hcard : V.card ≤ q * (q + Δ))
    (hgeom : GeomSeriesPotentialR1 D V q Δ (pbjDropB D V q Δ (q / 2)) γ)
    (hcone : (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((q + Δ - 1 : ℕ) : ℝ) <
      min ((7 : ℝ) / 10) (2 * γ - 1))
    (hnonV0 : ∀ v ∈ V, ¬ IsCleanV0 D V q Δ (q / 2) v →
      let F_full := parabolicFanN D V q Δ
      let r := q + Δ
      let b₁ := q / 2
      let ψ := coneTiltWeight (r - 1) F_full
      let Zv := ∑ u ∈ puncture D V v b₁, ψ u
      let L := pbjLpsi D V q Δ b₁ b₁
      let g := pbjRedistG D V q Δ b₁ b₁
      let Kg := ∑ u ∈ puncture D V v b₁, (ψ u / Zv) * g u
      let bill : ℝ := (((8 * Δ + 6) * (Δ - 1) : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)
      (v ∉ F_full → (-3 : ℝ) / 10 + 2 * pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg) ∧
      (v ∈ F_full → (-2 : ℝ) + 2 * pbjDropB D V q Δ b₁ v - bill ≤ L v - g v + Kg)) :
    False := by
  obtain ⟨k, hk⟩ := heven
  have hlt := ballWalk_parabolic_even hq65 (by omega) hΔ3 hlin h6Δ hwedge ne free reg hgeom hcone hnonV0
  omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.linear_dirty_vertex_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.linear_dirty_vertex_bound
/-- info: 'LeanCH.Subdiagonal.strong_at_most_one_back_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.strong_at_most_one_back_arc
/-- info: 'LeanCH.Subdiagonal.parabolic_clean_V0_bound_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.parabolic_clean_V0_bound_odd
/-- info: 'LeanCH.Subdiagonal.parabolic_clean_V0_bound_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.parabolic_clean_V0_bound_even
/-- info: 'LeanCH.Subdiagonal.strong_dropBase_firewall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.strong_dropBase_firewall
/-- info: 'LeanCH.Subdiagonal.ballWalk_parabolic_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_parabolic_odd
/-- info: 'LeanCH.Subdiagonal.ballWalk_parabolic_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.ballWalk_parabolic_even
