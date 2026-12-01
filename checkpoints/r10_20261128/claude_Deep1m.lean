import checkpoints.r10_20261128.claude_LawS17m
-- claude: module-path copy of claude_Deep1.lean (the original imports bare oleans).

/-!
# Deep segment, part 1 (claude, 30 Nov): rank-free far step, the DP `nbL3`, the two-ball bound.

* `far_step_wide`: the far-set step of `far_rec` with no rank. For `X = far(Y, t+1)`:
  `|X| ≤ q` gives a sink of `X` (q-free), so `|X| + r ≤ far(Y,t) + far(U,t)`;
  `|X| ≤ 2q` gives a vertex with at most one head in `X` (CH at degree two, `corB`), so one unit is lost.
* `stepB`, `nbL3`, `far_dp3`: the far-set DP with tails charged once (vector `β`) and the degree-two rule
  while a far set exceeds `q`. No width or rank hypothesis on the layers.
* `two_ball`: out-ball of radius `a` and in-ball of radius `b`, `a + b ≤ q`, share only the centre.

NOT proved here: any bound on the tail counts `β` (the tail-floor problem); see `claude_handoff_deep.md`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeDeep
open Finset BRq2 BRq3 LeanCH.BR.ClaudeLawS17

/-- One far step with `e` heads allowed inside the new far set. -/
theorem far_step_e {D : CH.Digraph} {V : Finset ℕ} {s r t e : ℕ} {Y U : Finset ℕ}
    (closed : ∀ v ∈ Y, outN D V v ⊆ Y ∪ U)
    (quota : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (v : ℕ) (vX : v ∈ farSet D V s Y (t + 1))
    (few : (outN D V v ∩ farSet D V s Y (t + 1)).card ≤ e) :
    (farSet D V s Y (t + 1)).card + r ≤ (farSet D V s Y t).card + (farSet D V s U t).card + e := by
  classical
  set X := farSet D V s Y (t + 1)
  set F0 := farSet D V s Y t
  set FU := farSet D V s U t
  have vY : v ∈ Y := farSet_sub vX
  have vfar : ¬ ReachLe D V v s (t + 1) := (mem_farSet.mp vX).2
  have sub : outN D V v ⊆ (outN D V v ∩ X) ∪ ((F0 \ X) ∪ FU) := by
    intro w hw
    by_cases wX : w ∈ X
    · exact mem_union_left _ (mem_inter.mpr ⟨hw, wX⟩)
    · have wfar : ¬ ReachLe D V w s t := fun h' => vfar (h'.pre hw)
      rcases mem_union.mp (closed v vY hw) with wY | wU
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_farSet.mpr ⟨wY, wfar⟩, wX⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_farSet.mpr ⟨wU, wfar⟩))
  have c1 := (quota v vY).trans (card_le_card sub)
  have c2 := card_union_le (outN D V v ∩ X) ((F0 \ X) ∪ FU)
  have c3 := card_union_le (F0 \ X) FU
  have c4 : (F0 \ X).card = F0.card - X.card := card_sdiff_of_subset (farSet_anti (Nat.le_succ t))
  have c5 : X.card ≤ F0.card := card_le_card (farSet_anti (Nat.le_succ t))
  omega

/-- **Rank-free far step.** In a `q`-free host: if the new far set has at most `q` vertices it has a
sink (no loss); if it has at most `2q` vertices it has a vertex with at most one head inside (loss one). -/
theorem far_step_wide {D : CH.Digraph} {V : Finset ℕ} {s r t q : ℕ} {Y U : Finset ℕ}
    (free : QFree D V q) (hq : 1 ≤ q) (YV : Y ⊆ V)
    (closed : ∀ v ∈ Y, outN D V v ⊆ Y ∪ U)
    (quota : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (ne : (farSet D V s Y (t + 1)).Nonempty) :
    ((farSet D V s Y (t + 1)).card ≤ q →
      (farSet D V s Y (t + 1)).card + r ≤ (farSet D V s Y t).card + (farSet D V s U t).card) ∧
    ((farSet D V s Y (t + 1)).card ≤ 2 * q →
      (farSet D V s Y (t + 1)).card + r ≤ (farSet D V s Y t).card + (farSet D V s U t).card + 1) := by
  classical
  set X := farSet D V s Y (t + 1)
  have XV : X ⊆ V := (farSet_sub (X := Y)).trans YV
  have fX : QFree D X q := free.mono_set XV
  constructor
  · intro hX
    obtain ⟨v, vX, sink⟩ := exists_sink fX ne hX
    have e0 : outN D V v ∩ X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨h1, h2⟩ := mem_inter.mp hw
      exact sink w h2 (mem_outN.mp h1).2
    have := far_step_e (e := 0) closed quota v vX (by rw [e0]; simp)
    omega
  · intro hX
    have : ∃ v ∈ X, (outN D V v ∩ X).card ≤ 1 := by
      by_contra! all
      have m2 : MinOut2 D X := by
        intro v vX
        have h := all v vX
        have sub : outN D V v ∩ X ⊆ X.filter (fun w => D v w = true) := by
          intro w hw
          obtain ⟨h1, h2⟩ := mem_inter.mp hw
          exact mem_filter.mpr ⟨h2, (mem_outN.mp h1).2⟩
        have := card_le_card sub
        omega
      have := corB hq fX m2 ne
      omega
    obtain ⟨v, vX, few⟩ := this
    exact far_step_e closed quota v vX few

/-- The numeric step bound. -/
def stepB (q r f A : ℕ) : ℕ :=
  min f (if 2 * q < f then f else if q < f + A + 1 - r then f + A + 1 - r else f + A - r)

theorem far_step_bound {D : CH.Digraph} {V : Finset ℕ} {s r t q f A : ℕ} {Y U : Finset ℕ}
    (free : QFree D V q) (hq : 1 ≤ q) (YV : Y ⊆ V)
    (closed : ∀ v ∈ Y, outN D V v ⊆ Y ∪ U)
    (quota : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hf : (farSet D V s Y t).card ≤ f) (hA : (farSet D V s U t).card ≤ A) :
    (farSet D V s Y (t + 1)).card ≤ stepB q r f A := by
  have anti := card_le_card (farSet_anti (s := s) (X := Y) (D := D) (V := V) (Nat.le_succ t))
  rcases (farSet D V s Y (t + 1)).eq_empty_or_nonempty with e | ne
  · rw [e, card_empty]; exact Nat.zero_le _
  obtain ⟨h1, h2⟩ := far_step_wide free hq YV closed quota ne
  unfold stepB
  set x := (farSet D V s Y (t + 1)).card
  by_cases a : x ≤ q
  · have := h1 a
    split_ifs <;> omega
  · by_cases b : x ≤ 2 * q
    · have := h2 b
      split_ifs <;> omega
    · split_ifs <;> omega

/-- **The DP.** `nbY3 d k`: far part of the core of the layer `k` below the target at budget `k + d`;
`nbL3 d k`: the whole layer (core plus at most `β k` tails, capped by the width `w k`). `c` bounds the
target layer. -/
def nb3 (q r c : ℕ) (w β : ℕ → ℕ) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (c, c)
  | 0, k + 1 =>
    let y := stepB q r (w (k + 1)) (nb3 q r c w β 0 k).2
    (y, min (w (k + 1)) (β (k + 1) + y))
  | d + 1, k + 1 =>
    let y := stepB q r (nb3 q r c w β d (k + 1)).1 (nb3 q r c w β (d + 1) k).2
    (y, min (w (k + 1)) (β (k + 1) + y))

/-- Far bound of a whole layer. -/
def nbL3 (q r c : ℕ) (w β : ℕ → ℕ) (d k : ℕ) : ℕ := (nb3 q r c w β d k).2

/-- **Far-set DP, rank-free.** Layers `L (i - k)`, `1 ≤ k ≤ K`, below a target layer `L i`; closed cores
`Y k ⊆ L (i - k)` (heads in `Y k ∪ L (i - k + 1)`, out-degree `≥ r`); at most `β k` tails; width `≤ w k`. -/
theorem far_dp3 {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ} {s q r c i K : ℕ} {w β : ℕ → ℕ}
    (free : QFree D V q) (hq : 1 ≤ q) (Ki : K ≤ i)
    (top : ∀ d, (farSet D V s (L i) d).card ≤ c)
    (YV : ∀ k, 1 ≤ k → k ≤ K → Y k ⊆ V)
    (closed : ∀ k, 1 ≤ k → k ≤ K → ∀ v ∈ Y k, outN D V v ⊆ Y k ∪ L (i - k + 1))
    (quota : ∀ k, 1 ≤ k → k ≤ K → ∀ v ∈ Y k, r ≤ (outN D V v).card)
    (YL : ∀ k, 1 ≤ k → k ≤ K → Y k ⊆ L (i - k))
    (wid : ∀ k, 1 ≤ k → k ≤ K → (L (i - k)).card ≤ w k)
    (tl : ∀ k, 1 ≤ k → k ≤ K → (L (i - k) \ Y k).card ≤ β k) :
    ∀ d k, k ≤ K → (k = 0 ∨ (farSet D V s (Y k) (k + d)).card ≤ (nb3 q r c w β d k).1) ∧
      (farSet D V s (L (i - k)) (k + d)).card ≤ nbL3 q r c w β d k := by
  classical
  have layer : ∀ k t y, 1 ≤ k → k ≤ K → (farSet D V s (Y k) t).card ≤ y →
      (farSet D V s (L (i - k)) t).card ≤ min (w k) (β k + y) := by
    intro k t y h1 h2 hy
    have sub : farSet D V s (L (i - k)) t ⊆ (L (i - k) \ Y k) ∪ farSet D V s (Y k) t := by
      intro v hv
      rw [mem_farSet] at hv
      by_cases vY : v ∈ Y k
      · exact mem_union_right _ (mem_farSet.mpr ⟨vY, hv.2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hv.1, vY⟩)
    have c1 := (card_le_card sub).trans (card_union_le _ _)
    have c2 := card_le_card (farSet_sub (D := D) (V := V) (s := s) (X := L (i - k)) (t := t))
    have := tl k h1 h2
    have := wid k h1 h2
    omega
  have step : ∀ k t f A, k + 1 ≤ K → (farSet D V s (Y (k + 1)) t).card ≤ f →
      (farSet D V s (L (i - k)) t).card ≤ A →
      (farSet D V s (Y (k + 1)) (t + 1)).card ≤ stepB q r f A := by
    intro k t f A hk hf hA
    have cl : ∀ v ∈ Y (k + 1), outN D V v ⊆ Y (k + 1) ∪ L (i - k) := by
      have e : i - (k + 1) + 1 = i - k := by omega
      intro v hv; have := closed (k + 1) (by omega) hk v hv; rwa [e] at this
    exact far_step_bound free hq (YV (k + 1) (by omega) hk) cl (quota (k + 1) (by omega) hk) hf hA
  intro d
  induction d with
  | zero =>
    intro k
    induction k with
    | zero => intro _; exact ⟨Or.inl rfl, by simpa [nbL3, nb3] using top 0⟩
    | succ k ih =>
      intro hk
      have hY0 : (farSet D V s (Y (k + 1)) (k + 0)).card ≤ w (k + 1) :=
        (card_le_card (farSet_sub.trans (YL (k + 1) (by omega) hk))).trans (wid (k + 1) (by omega) hk)
      have hA := (ih (by omega)).2
      have hy := step k (k + 0) _ _ hk hY0 hA
      rw [show k + 0 + 1 = k + 1 + 0 by omega] at hy
      refine ⟨Or.inr (by simpa [nb3, nbL3] using hy), ?_⟩
      have := layer (k + 1) _ _ (by omega) hk hy
      simpa [nb3, nbL3] using this
  | succ d ihd =>
    intro k
    induction k with
    | zero => intro _; exact ⟨Or.inl rfl, by simpa [nbL3, nb3] using top (0 + (d + 1))⟩
    | succ k ih =>
      intro hk
      have hY := (ihd (k + 1) hk).1.resolve_left (by omega)
      have hA := (ih (by omega)).2
      rw [show k + (d + 1) = k + 1 + d by omega] at hA
      have hy := step k (k + 1 + d) _ _ hk hY hA
      rw [show k + 1 + d + 1 = k + 1 + (d + 1) by omega] at hy
      refine ⟨Or.inr (by simpa [nb3, nbL3] using hy), ?_⟩
      have := layer (k + 1) _ _ (by omega) hk hy
      simpa [nb3, nbL3] using this

/-- The vertices of `V` reaching `z` within `b` steps. -/
noncomputable def inBallR (D : CH.Digraph) (V : Finset ℕ) (z b : ℕ) : Finset ℕ := by
  classical exact V.filter (fun v => ReachLe D V v z b)

theorem mem_inBallR {D : CH.Digraph} {V : Finset ℕ} {z b v : ℕ} :
    v ∈ inBallR D V z b ↔ v ∈ V ∧ ReachLe D V v z b := by
  classical
  unfold inBallR; simp

/-- **Two balls.** In a `q`-free host, an out-ball of radius `a` and an in-ball of radius `b` around the
same vertex, `a + b ≤ q`, meet only in the centre. -/
theorem two_ball {D : CH.Digraph} {V : Finset ℕ} {q a b z : ℕ} (free : QFree D V q) (ab : a + b ≤ q) :
    (ball D V z a).card + (inBallR D V z b).card ≤ V.card + 1 := by
  classical
  have inter : ball D V z a ∩ inBallR D V z b ⊆ {z} := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_inter.mp hv
    obtain ⟨_, i, ia, w1⟩ := mem_ball.mp h1
    obtain ⟨j, jb, w2⟩ := (mem_inBallR.mp h2).2
    by_contra hz
    rw [mem_singleton] at hz
    have pos : 1 ≤ i + j := by
      by_contra h0
      have : i = 0 := by omega
      subst this
      exact hz (walk_zero w1).symm
    exact free z (i + j) pos (by omega) (w1.append w2)
  have u := card_union_add_card_inter (ball D V z a) (inBallR D V z b)
  have s1 : ball D V z a ∪ inBallR D V z b ⊆ V := union_subset ball_subset (filter_subset _ _)
  have := card_le_card s1
  have := card_le_card inter
  rw [card_singleton] at this
  omega

end LeanCH.BR.ClaudeDeep

open LeanCH.BR.ClaudeDeep in
#print axioms far_step_wide
open LeanCH.BR.ClaudeDeep in
#print axioms far_dp3
open LeanCH.BR.ClaudeDeep in
#print axioms two_ball
