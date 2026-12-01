import checkpoints.r10_20261128.claude_LawS17m
-- claude: module-path copy of claude_LawS18.lean (the original imports bare oleans).

/-!
# Law S, part 20 (claude, 30 Nov): tails charged once, coupled far-set DP.

* `far_tail` (charge-once lemma): a vertex `y` of the tail closure `Tl ℓ` that misses the target `s` within `t`
  steps forces either `t < |Tl ℓ|` or a far vertex of a LOWER layer at budget `t - |Tl ℓ|` (walk inside `Tl ℓ`
  to a tail, of length `≤ |Tl ℓ| - 1`, then the back arc).
* `cdp_cert`: certificate form of the coupled DP. Functions `F G : layer → budget → ℕ` satisfying the core
  recurrence (`far_rec` on the closed core `Yc ℓ`), the tail rule (charge `|Tl ℓ|` only when `far_tail`'s
  condition holds) and a top bound on the target layer bound every far set, at every budget.
* `cdp_contra`: certificate + an arc `s → a`, `a ∈ L j` below, `F j (q-1) = 0` is impossible.
* `cdpGF`: the concrete DP; `cdpGF_cert`: it is a certificate.
* `cvS_dp2`: clean top vertex from the top-step coupled DP (target = a sink of `L k`), top bound function and
  tail-bound vector as hypotheses, or from the old `cvS_dp` arithmetic; `cvS_dp2_plain`, `cvS_flat2` (litmus).
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS18
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS14
  LeanCH.BR.ClaudeLawS17

variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **Charge-once lemma for the tail closure.** -/
theorem far_tail (H : LP D V L q r k u) {ℓ y s t : ℕ} (l1 : 1 ≤ ℓ) (lk : ℓ ≤ k) (wq : (L ℓ).card ≤ q)
    (yT : y ∈ Tl D V L ℓ) (yfar : ¬ ReachLe D V y s t) :
    t < (Tl D V L ℓ).card ∨
      ∃ j, 1 ≤ j ∧ j < ℓ ∧ (farSet D V s (L j) (t - (Tl D V L ℓ).card)).Nonempty := by
  classical
  obtain ⟨yL, x, xL, n0, wk0, xt⟩ := mem_Tl.mp yT
  have wkT := walk_Tl wk0 xL xt
  have TV : Tl D V L ℓ ⊆ V := Tl_sub.trans (H.sub ℓ)
  obtain ⟨_, hh⟩ := exists_rank (D := D) (Tl D V L ℓ) (H.free.mono_set TV)
    (by have := card_le_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := ℓ)); omega)
  have xT : x ∈ Tl D V L ℓ := mem_Tl.mpr ⟨xL, x, xL, 0, .refl x, xt⟩
  have xR : x ∈ Rch D (Tl D V L ℓ) y := mem_Rch.mpr ⟨xT, n0, wkT⟩
  obtain ⟨n, hn, wk⟩ := Rch_short hh yT xR
  obtain ⟨b, bo, bn⟩ := not_subset.mp xt
  obtain ⟨j, jle, bj⟩ := H.step ℓ l1 lk x xL b bo
  have jl : j < ℓ := by
    rcases (show j < ℓ ∨ j = ℓ ∨ j = ℓ + 1 by omega) with h1 | h1 | h1
    · exact h1
    · subst h1; exact absurd (mem_union_left _ bj) bn
    · subst h1; exact absurd (mem_union_right _ bj) bn
  have j1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this; exact H.noRoot l1 lk xL bo bj
  by_cases ht : t < (Tl D V L ℓ).card
  · exact Or.inl ht
  right
  refine ⟨j, j1, jl, b, mem_farSet.mpr ⟨bj, ?_⟩⟩
  rintro ⟨m, mle, wb⟩
  apply yfar
  have w1 := ((wk.mono TV).snoc (mem_outN.mp bo).1 (mem_outN.mp bo).2).append wb
  exact ⟨n + 1 + m, by omega, w1⟩

/-- **Coupled far-set DP, certificate form.** Target `s`, target layer `L i`; `F ℓ t` bounds the far set of
`L ℓ` at budget `t`, `G ℓ t` that of the core `Yc ℓ`. -/
theorem cdp_cert (H : LP D V L q r k u) {s i : ℕ} (ik : i ≤ k) (F G : ℕ → ℕ → ℕ)
    (wq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i → (L ℓ).card ≤ q)
    (top : ∀ t, (farSet D V s (L i) t).card ≤ F i t)
    (g0 : ∀ ℓ, 1 ≤ ℓ → ℓ < i → (Yc D V L ℓ).card ≤ G ℓ 0)
    (gs : ∀ ℓ t, 1 ≤ ℓ → ℓ < i → min (G ℓ t) (G ℓ t + F (ℓ + 1) t - r) ≤ G ℓ (t + 1))
    (fg : ∀ ℓ t, 1 ≤ ℓ → ℓ < i → G ℓ t ≤ F ℓ t)
    (ft : ∀ ℓ t, 1 ≤ ℓ → ℓ < i →
      (t < (Tl D V L ℓ).card ∨ ∃ j, 1 ≤ j ∧ j < ℓ ∧ 0 < F j (t - (Tl D V L ℓ).card)) →
      G ℓ t + (Tl D V L ℓ).card ≤ F ℓ t) :
    ∀ t ℓ, 1 ≤ ℓ → ℓ ≤ i → (farSet D V s (L ℓ) t).card ≤ F ℓ t := by
  classical
  have YL : ∀ ℓ, Yc D V L ℓ ⊆ L ℓ := fun ℓ => sdiff_subset
  -- core bound at `t` from the layer bounds at `t - 1`
  have core : ∀ t, (∀ t', t' < t → ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i → (farSet D V s (L ℓ) t').card ≤ F ℓ t') →
      (∀ t', t' < t → ∀ ℓ, 1 ≤ ℓ → ℓ < i → (farSet D V s (Yc D V L ℓ) t').card ≤ G ℓ t') →
      ∀ ℓ, 1 ≤ ℓ → ℓ < i → (farSet D V s (Yc D V L ℓ) t).card ≤ G ℓ t := by
    intro t ihL ihY ℓ l1 li
    rcases t with _ | t
    · exact (card_le_card farSet_sub).trans (g0 ℓ l1 li)
    · obtain ⟨h, hh⟩ := exists_rank (D := D) (Yc D V L ℓ) (H.free.mono_set ((YL ℓ).trans (H.sub ℓ)))
        ((card_le_card (YL ℓ)).trans (wq ℓ l1 (by omega)))
      have a1 := ihY t (by omega) ℓ l1 li
      have a2 := ihL t (by omega) (ℓ + 1) (by omega) (by omega)
      have a3 := gs ℓ t l1 li
      have mono := card_le_card (farSet_anti (D := D) (V := V) (s := s) (X := Yc D V L ℓ) (by omega : t ≤ t + 1))
      refine le_trans ?_ a3
      apply le_min (mono.trans a1)
      rcases (farSet D V s (Yc D V L ℓ) (t + 1)).eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]; omega
      · have := far_rec hh (fun v hv => Yc_closed hv)
          (fun v hv => H.quota ℓ l1 (by omega) v (YL ℓ hv)) ne
        omega
  have main : ∀ t, (∀ ℓ, 1 ≤ ℓ → ℓ < i → (farSet D V s (Yc D V L ℓ) t).card ≤ G ℓ t) ∧
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ i → (farSet D V s (L ℓ) t).card ≤ F ℓ t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    have hY := core t (fun t' h' => (ih t' h').2) (fun t' h' => (ih t' h').1)
    refine ⟨hY, ?_⟩
    intro ℓ l1 li
    rcases (show ℓ = i ∨ ℓ < i by omega) with e | li'
    · subst e; exact top t
    have sub : farSet D V s (L ℓ) t ⊆ farSet D V s (Yc D V L ℓ) t ∪ farSet D V s (Tl D V L ℓ) t := by
      intro v hv
      rw [mem_farSet] at hv
      by_cases vT : v ∈ Tl D V L ℓ
      · exact mem_union_right _ (mem_farSet.mpr ⟨vT, hv.2⟩)
      · exact mem_union_left _ (mem_farSet.mpr ⟨mem_sdiff.mpr ⟨hv.1, vT⟩, hv.2⟩)
    have c1 := (card_le_card sub).trans (card_union_le _ _)
    have c2 := hY ℓ l1 li'
    rcases (farSet D V s (Tl D V L ℓ) t).eq_empty_or_nonempty with e | ⟨y, yf⟩
    · rw [e, card_empty] at c1; have := fg ℓ t l1 li'; omega
    · have c3 : (farSet D V s (Tl D V L ℓ) t).card ≤ (Tl D V L ℓ).card := card_le_card farSet_sub
      obtain ⟨yT, ynr⟩ := mem_farSet.mp yf
      have Tpos : 0 < (Tl D V L ℓ).card := card_pos.mpr ⟨y, yT⟩
      have cond : t < (Tl D V L ℓ).card ∨
          ∃ j, 1 ≤ j ∧ j < ℓ ∧ 0 < F j (t - (Tl D V L ℓ).card) := by
        rcases far_tail H l1 (by omega) (wq ℓ l1 li) yT ynr with h1 | ⟨j, j1, jl, ne⟩
        · exact Or.inl h1
        · by_cases ht : t < (Tl D V L ℓ).card
          · exact Or.inl ht
          · have := (ih (t - (Tl D V L ℓ).card) (by omega)).2 j j1 (by omega)
            exact Or.inr ⟨j, j1, jl, lt_of_lt_of_le (card_pos.mpr ne) this⟩
      have := ft ℓ t l1 li' cond
      omega
  exact fun t ℓ h1 h2 => (main t).2 ℓ h1 h2

/-- **Contradiction from a certificate.** An arc `s → a` with `a ∈ L j`, `1 ≤ j < i`, and `F j (q-1) = 0`. -/
theorem cdp_contra (H : LP D V L q r k u) {s a i j : ℕ} (ik : i ≤ k) (F G : ℕ → ℕ → ℕ)
    (wq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i → (L ℓ).card ≤ q)
    (top : ∀ t, (farSet D V s (L i) t).card ≤ F i t)
    (g0 : ∀ ℓ, 1 ≤ ℓ → ℓ < i → (Yc D V L ℓ).card ≤ G ℓ 0)
    (gs : ∀ ℓ t, 1 ≤ ℓ → ℓ < i → min (G ℓ t) (G ℓ t + F (ℓ + 1) t - r) ≤ G ℓ (t + 1))
    (fg : ∀ ℓ t, 1 ≤ ℓ → ℓ < i → G ℓ t ≤ F ℓ t)
    (ft : ∀ ℓ t, 1 ≤ ℓ → ℓ < i →
      (t < (Tl D V L ℓ).card ∨ ∃ j, 1 ≤ j ∧ j < ℓ ∧ 0 < F j (t - (Tl D V L ℓ).card)) →
      G ℓ t + (Tl D V L ℓ).card ≤ F ℓ t)
    (ao : a ∈ outN D V s) (aj : a ∈ L j) (j1 : 1 ≤ j) (ji : j < i) (zero : F j (q - 1) = 0) : False := by
  have b := cdp_cert H ik F G wq top g0 gs fg ft (q - 1) j j1 (by omega)
  rw [zero] at b
  have kq := H.kq
  have aV : a ∈ V := (mem_outN.mp ao).1
  have afar : a ∈ farSet D V s (L j) (q - 1) := by
    refine mem_farSet.mpr ⟨aj, ?_⟩
    rintro ⟨m, mle, wk⟩
    exact H.free a (m + 1) (by omega) (by omega) (wk.snoc aV (mem_outN.mp ao).2)
  have := card_pos.mpr ⟨a, afar⟩
  omega

/-- The concrete coupled DP: `(G ℓ t, F ℓ t)`; layers `ℓ ≥ i` carry the top bound `tp`. -/
def cdpGF (r : ℕ) (tp w T : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, ℓ => if i ≤ ℓ then (0, tp 0) else (w ℓ - T ℓ, w ℓ - T ℓ + T ℓ)
  | t + 1, ℓ =>
    if i ≤ ℓ then (0, tp (t + 1)) else
    let g := min (cdpGF r tp w T i t ℓ).1 ((cdpGF r tp w T i t ℓ).1 + (cdpGF r tp w T i t (ℓ + 1)).2 - r)
    if _h : T ℓ = 0 then (g, g) else
    if t + 1 < T ℓ then (g, g + T ℓ) else
    if (List.range ℓ).any (fun j => decide (1 ≤ j) && decide (0 < (cdpGF r tp w T i (t + 1 - T ℓ) j).2))
    then (g, g + T ℓ) else (g, g)
termination_by t => t
decreasing_by all_goals omega

theorem cdpGF_cert (H : LP D V L q r k u) {s i : ℕ} (ik : i ≤ k) (tp : ℕ → ℕ)
    (wq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ i → (L ℓ).card ≤ q)
    (top : ∀ t, (farSet D V s (L i) t).card ≤ tp t) :
    ∀ t ℓ, 1 ≤ ℓ → ℓ ≤ i → (farSet D V s (L ℓ) t).card ≤
      (cdpGF r tp (fun m => (L m).card) (fun m => (Tl D V L m).card) i t ℓ).2 := by
  classical
  set w : ℕ → ℕ := fun m => (L m).card
  set T : ℕ → ℕ := fun m => (Tl D V L m).card
  have TL : ∀ ℓ, T ℓ ≤ w ℓ := fun ℓ => card_le_card Tl_sub
  apply cdp_cert H ik (fun ℓ t => (cdpGF r tp w T i t ℓ).2) (fun ℓ t => (cdpGF r tp w T i t ℓ).1) wq
  · intro t
    rcases t with _ | t <;> simp [cdpGF, top]
  · intro ℓ l1 li
    have : ¬ i ≤ ℓ := by omega
    have e : (Yc D V L ℓ).card = w ℓ - T ℓ := card_sdiff_of_subset Tl_sub
    simp [cdpGF, this, e]
  · intro ℓ t l1 li
    have : ¬ i ≤ ℓ := by omega
    simp only [cdpGF, this, ite_false]
    split_ifs <;> simp
  · intro ℓ t l1 li
    have : ¬ i ≤ ℓ := by omega
    rcases t with _ | t
    · simp [cdpGF, this]
    · simp only [cdpGF, this, ite_false]
      split_ifs <;> simp
  · intro ℓ t l1 li cond
    have hn : ¬ i ≤ ℓ := by omega
    have TLl := TL ℓ
    change t < T ℓ ∨ ∃ j, 1 ≤ j ∧ j < ℓ ∧ 0 < (cdpGF r tp w T i (t - T ℓ) j).2 at cond
    change (cdpGF r tp w T i t ℓ).1 + T ℓ ≤ (cdpGF r tp w T i t ℓ).2
    rcases t with _ | t
    · simp only [cdpGF, hn, ite_false]; omega
    · simp only [cdpGF, hn, ite_false]
      split_ifs with h0 h1 h2
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · exfalso
        rcases cond with c | ⟨j, j1, jl, jp⟩
        · exact h1 c
        · apply h2
          rw [List.any_eq_true]
          exact ⟨j, List.mem_range.mpr jl, by simp [j1, jp]⟩

/-- **Clean top vertex, coupled top-step DP or lowest-tail DP.** `tp` bounds the far sets of the top layer
seen from any sink `z` of `L k`; `β` bounds the tail closures below the top. The arithmetic hypothesis is the
old `cvS_dp` condition OR the coupled condition for every tail vector `T ≤ β`. -/
theorem cvS_dp2 (H : LP D V L q r k u) (ne : (L k).Nonempty)
    (wq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → (L ℓ).card ≤ q) (tp β : ℕ → ℕ)
    (htop : ∀ z ∈ L k, (∀ y ∈ L k, D z y = false) → ∀ t, (farSet D V z (L k) t).card ≤ tp t)
    (hβ : ∀ ℓ, 1 ≤ ℓ → ℓ < k → (Tl D V L ℓ).card ≤ β ℓ)
    (dp : (∀ i j, 1 ≤ j → j < i → i ≤ k →
        nb r ((L i).card - 1) (fun m => (L (i - m)).card) (fun _ => 0) (q - 1 - (i - j)) (i - j) = 0) ∨
      (∀ T : ℕ → ℕ, (∀ ℓ, 1 ≤ ℓ → ℓ < k → T ℓ ≤ β ℓ) → ∀ j, 1 ≤ j → j < k →
        (cdpGF r tp (fun m => (L m).card) T k (q - 1) j).2 = 0)) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  rcases dp with dp | dp
  · exact cvS_dp H ne wq dp
  have kq := H.kq; have k2 := H.k2
  by_cases hz : ∃ z ∈ L k, outN D V z ⊆ L (k + 1)
  · obtain ⟨z, zL, hz⟩ := hz
    exact ⟨z, zL, hz, (H.quota k (by omega) le_rfl z zL).trans (card_le_card hz)⟩
  exfalso
  obtain ⟨h, hh⟩ := exists_rank (D := D) (L k) ((H.free).mono_set (H.sub k)) (wq k (by omega) le_rfl)
  obtain ⟨z, zL, zmax⟩ := (L k).exists_max_image h ne
  have sink : ∀ y ∈ L k, D z y = false := by
    intro y yL
    by_contra hc
    have := hh z zL y yL (by simpa using hc)
    have := zmax y yL; omega
  obtain ⟨a, ao, an⟩ := not_subset.mp (fun hs => hz ⟨z, zL, hs⟩)
  obtain ⟨j, jle, aj⟩ := H.step k (by omega) le_rfl z zL a ao
  have jk : j < k := by
    rcases (show j < k ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
    · exact h1
    · subst h1; have := sink a aj; rw [(mem_outN.mp ao).2] at this; exact absurd this (by simp)
    · subst h1; exact absurd aj an
  have j1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this; exact H.noRoot (by omega) le_rfl zL ao aj
  have b := cdpGF_cert (r := r) H (s := z) (i := k) le_rfl tp wq (htop z zL sink) (q - 1) j j1 (by omega)
  rw [dp (fun m => (Tl D V L m).card) hβ j j1 jk] at b
  have aV : a ∈ V := (mem_outN.mp ao).1
  have afar : a ∈ farSet D V z (L j) (q - 1) := by
    refine mem_farSet.mpr ⟨aj, ?_⟩
    rintro ⟨m, mle, wk⟩
    exact H.free a (m + 1) (by omega) (by omega) (wk.snoc aV (mem_outN.mp ao).2)
  have := card_pos.mpr ⟨a, afar⟩
  omega

/-- The plain top bound: a sink is not far from itself. -/
theorem top_plain {z : ℕ} {X : Finset ℕ} (zX : z ∈ X) (t : ℕ) : (farSet D V z X t).card ≤ X.card - 1 := by
  classical
  have sub : farSet D V z X t ⊆ X.erase z := by
    intro v hv
    rw [mem_farSet] at hv
    refine mem_erase.mpr ⟨fun e => hv.2 ?_, hv.1⟩
    subst e; exact ⟨0, Nat.zero_le _, .refl _⟩
  have := card_le_card sub
  rwa [card_erase_of_mem zX] at this

/-- `cvS_dp2` with the plain top bound `|L k| - 1` (no top lemma needed). -/
theorem cvS_dp2_plain (H : LP D V L q r k u) (ne : (L k).Nonempty)
    (wq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → (L ℓ).card ≤ q) (β : ℕ → ℕ)
    (hβ : ∀ ℓ, 1 ≤ ℓ → ℓ < k → (Tl D V L ℓ).card ≤ β ℓ)
    (dp : (∀ i j, 1 ≤ j → j < i → i ≤ k →
        nb r ((L i).card - 1) (fun m => (L (i - m)).card) (fun _ => 0) (q - 1 - (i - j)) (i - j) = 0) ∨
      (∀ T : ℕ → ℕ, (∀ ℓ, 1 ≤ ℓ → ℓ < k → T ℓ ≤ β ℓ) → ∀ j, 1 ≤ j → j < k →
        (cdpGF r (fun _ => (L k).card - 1) (fun m => (L m).card) T k (q - 1) j).2 = 0)) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card :=
  cvS_dp2 H ne wq (fun _ => (L k).card - 1) β (fun _ zL _ t => top_plain zL t) hβ dp

/-- **Litmus:** the flat prefix law from `cvS_dp2_plain`. -/
theorem cvS_flat2 (H : LP D V L q r k u) (ne : (L k).Nonempty) (rq : r + 1 ≤ q)
    (flat : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → (L ℓ).card = r) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have kq := H.kq; have r3 := H.r3
  refine cvS_dp2_plain H ne (fun ℓ h1 h2 => by rw [flat ℓ h1 h2]; omega) (fun ℓ => (Tl D V L ℓ).card)
    (fun _ _ _ => le_rfl) (Or.inl ?_)
  intro i j j1 ji ik
  have hb := nb_flat (r := r) (c := (L i).card - 1) (w := fun m => (L (i - m)).card)
    (by rw [flat i (by omega) ik]; omega) (q - 1 - (i - j)) (i - j)
    (fun m h1 h2 => by rw [flat (i - m) (by omega) (by omega)])
  have hc := choose_ge_self (K := i - j) (by omega) (q - 1 - (i - j)) (by omega)
  have : min r (Nat.choose (i - j + (q - 1 - (i - j))) (q - 1 - (i - j))) = r := by
    apply min_eq_left; omega
  omega

end LeanCH.BR.ClaudeLawS18

open LeanCH.BR.ClaudeLawS18 in
#print axioms far_tail
open LeanCH.BR.ClaudeLawS18 in
#print axioms cdp_cert
open LeanCH.BR.ClaudeLawS18 in
#print axioms cdp_contra
open LeanCH.BR.ClaudeLawS18 in
#print axioms cdpGF_cert
open LeanCH.BR.ClaudeLawS18 in
#print axioms cvS_dp2
open LeanCH.BR.ClaudeLawS18 in
#print axioms cvS_flat2
