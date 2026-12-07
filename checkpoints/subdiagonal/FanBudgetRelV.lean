import checkpoints.subdiagonal.MultiFanContraction
import checkpoints.subdiagonal.TiltedBallWalk
import checkpoints.subdiagonal.Weapon4And5
import checkpoints.subdiagonal.Weapon6EvenClose

/-!
# General Fan-Budgeted Subdiagonal Induction Engine (`FanBudgetRelV`)
(`checkpoints/subdiagonal/FanBudgetRelV.lean`)

Connects the complete non-bi-regular subdiagonal stack (`MultiFanContraction`, `NestedSuperRelV`,
`TiltedBallWalk`, `Weapon4And5`, and `Weapon6EvenClose`) into ONE unified fan-budgeted layer-growth
engine for ALL `9 ≤ q ≤ 363` (and even `6 ≤ q` for even `q`):

1. **Fan-Budget Counting & `fanCap` Inside the Induction:**
   Defines `fanN D V q`, `completeFanBasesIn D V q S`, `completeFansIn D V q S`, and the
   capped induction budget
   `fanCap D V q shift bCap L s := min (completeFansIn D V q ((Icc 1 (min s bCap - 1)).biUnion L)) ((s - shift) / 2)`.
   Proves:
   - `fanBudget_counting`: `(q + 1) * completeFansIn D V q S ≤ (S ∩ fanN D V q).card`.
   - `completeFansIn_insert_disjoint_base` & `completeFansIn_le_pred_of_order`.
   - `fanCap_mono`, `fanCap_succ_succ_of_fan`, `fanCap_interior_le_prev`, `fanCap_interior_le_curr`.
2. **`q`-Freeness Exclusion Lemmas (`P_boost` / `T₀`-exclusion):**
   - `completeFansIn_drop_of_excluded`, `completeFansIn_drop_of_mem_base`,
     `completeFansIn_drop_of_mem_setBall`, `completeFansIn_drop_of_mem_target`.
3. **`T₀`-Rooted Layer System & `fan_vertex_ball_lower`:**
   Clean public `setBall` / `setLayer` plus `fan_vertex_ball_lower`:
   every fan base vertex `w ∈ N₀` (`IsCompleteFan D V q N₀ T₀`) satisfies for all `1 ≤ s ≤ q`:
   `Disjoint (setBall D V T₀ (s - 1)) N₀`, `setBall D V T₀ (s - 1) ⊆ puncture D V w s`,
   `s + (setBall D V T₀ (s - 1)).card ≤ (puncture D V w s).card`, and
   `s + (q + 1) * completeFansIn D V q (setBall D V T₀ (s - 1)) ≤ (puncture D V w s ∩ fanN D V q).card`.
4. **Unified Jump-Over Lemma & Endpoints (`TiltedBallWalk` & `Weapon4And5`):**
   - `fanCap_jump_over_step`: handles BOTH `k + 2 ≤ bCap` (via `fanCap(k) + 1 ≤ fanCap(k + 2)`)
     AND `a(k) + 1 ≤ a(k + 2)` (`W4_even` jump-over at `L_b`).
   - `odd_tilted_of_fanCap_floor`: closes ALL odd `q ≥ 9` via `TiltedBallWalk.ballWalk_tilted_odd_allow1`.
   - `even_shifted_of_fanCap_floor`: closes ALL even `q ≥ 6` via `Weapon4And5.ballWalk_shifted_allow`
     (deriving `hsmall_eq` directly from `bfs2_lt_implies_completeFan`).
5. **Pointwise `NestedSuperRelV`, Sound `min_j` `P_boost`, Abel Summation, `low_kill`, and
   Collar Extra-Fan Dichotomy:**
   - `closed_layer_nested_super_relV_pointwise`: arbitrary per-vertex floors `Pz` on `U`.
   - `sum_layer_boost_subset_min_gain`: sound `min_j` fan-boost reduction (requires NO antitonicity
     of `gb j - g0 j`).
   - `sum_layer_antitone_lower_of_prefix`, `gSink_antitone_j`, `gNoSink_antitone_j`.
   - `low_kill_nested`: `U.card + billNested ... ≤ q * dL → False` via `above_diagonal_all`.
   - `collar_extra_fan_dichotomy`, `no_completeFan_in_collar_of_small_U`, `absorbCollar_valid`,
     `outClosed_card_gt_q_sq`: cleanly handles `completeFansIn(U ∪ N) > completeFansIn(U)`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Fan-Budget Definitions & Counting Lemmas -/

/-- The set of vertices in `V` belonging to the `C_{q+1}` base `N` of some complete fan `(N, T)`. -/
noncomputable def fanN (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Finset ℕ := by
  classical exact V.filter (fun w => ∃ N T, IsCompleteFan D V q N T ∧ w ∈ N)

theorem mem_fanN {D : CH.Digraph} {V : Finset ℕ} {q w : ℕ} :
    w ∈ fanN D V q ↔ w ∈ V ∧ ∃ N T, IsCompleteFan D V q N T ∧ w ∈ N := by
  classical simp [fanN]

theorem mem_fanN_of_fan {D : CH.Digraph} {V N T : Finset ℕ} {q w : ℕ}
    (hfan : IsCompleteFan D V q N T) (hw : w ∈ N) : w ∈ fanN D V q :=
  mem_fanN.mpr ⟨hfan.1 hw, N, T, hfan, hw⟩

theorem fanN_sub {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} : fanN D V q ⊆ V := by
  classical exact filter_subset _ V

/-- The family of complete-fan `C_{q+1}` bases `N₀` completely contained inside `S`. -/
noncomputable def completeFanBasesIn (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (S : Finset ℕ) :
    Finset (Finset ℕ) := by
  classical exact V.powerset.filter (fun N₀ => N₀ ⊆ S ∧ ∃ T₀, IsCompleteFan D V q N₀ T₀)

/-- Number of distinct complete-fan bases `N₀ ⊆ S`. -/
noncomputable def completeFansIn (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (S : Finset ℕ) : ℕ :=
  (completeFanBasesIn D V q S).card

theorem mem_completeFanBasesIn {D : CH.Digraph} {V S N₀ : Finset ℕ} {q : ℕ} :
    N₀ ∈ completeFanBasesIn D V q S ↔ N₀ ⊆ S ∧ ∃ T₀, IsCompleteFan D V q N₀ T₀ := by
  classical
  simp only [completeFanBasesIn, mem_filter, mem_powerset]
  constructor
  · rintro ⟨_, hsub, hfan⟩; exact ⟨hsub, hfan⟩
  · rintro ⟨hsub, T₀, hfan⟩; exact ⟨hfan.1, hsub, T₀, hfan⟩

theorem completeFanBasesIn_mono {D : CH.Digraph} {V S₁ S₂ : Finset ℕ} {q : ℕ} (hsub : S₁ ⊆ S₂) :
    completeFanBasesIn D V q S₁ ⊆ completeFanBasesIn D V q S₂ := by
  intro N₀ hN₀
  obtain ⟨hN₀S₁, hfan⟩ := mem_completeFanBasesIn.mp hN₀
  exact mem_completeFanBasesIn.mpr ⟨hN₀S₁.trans hsub, hfan⟩

theorem completeFansIn_mono {D : CH.Digraph} {V S₁ S₂ : Finset ℕ} {q : ℕ} (hsub : S₁ ⊆ S₂) :
    completeFansIn D V q S₁ ≤ completeFansIn D V q S₂ :=
  card_le_card (completeFanBasesIn_mono hsub)

theorem completeFanBasesIn_pairwiseDisjoint {D : CH.Digraph} {V S : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    (completeFanBasesIn D V q S : Set (Finset ℕ)).PairwiseDisjoint id := by
  intro N₁ hN₁ N₂ hN₂ hne
  obtain ⟨_, T₁, hfan₁⟩ := mem_completeFanBasesIn.mp (Finset.mem_coe.mp hN₁)
  obtain ⟨_, T₂, hfan₂⟩ := mem_completeFanBasesIn.mp (Finset.mem_coe.mp hN₂)
  exact (completeFan_disjoint_or_eq hq2 free reg hfan₁ hfan₂).resolve_right hne

/-- The union of all complete-fan bases inside `S` has exact cardinality `(q + 1) * completeFansIn D V q S`
and lies inside `S ∩ fanN D V q`. -/
theorem completeFanBasesIn_biUnion_card {D : CH.Digraph} {V S : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    ((completeFanBasesIn D V q S).biUnion id).card = (q + 1) * completeFansIn D V q S := by
  rw [card_biUnion (completeFanBasesIn_pairwiseDisjoint hq2 free reg)]
  have hpt : ∀ N₀ ∈ completeFanBasesIn D V q S, (id N₀).card = q + 1 := fun N₀ hN₀ => by
    obtain ⟨_, _, hfan⟩ := mem_completeFanBasesIn.mp hN₀
    exact hfan.2.2.2.1
  rw [sum_congr rfl hpt, sum_const, smul_eq_mul, Nat.mul_comm]
  rfl

theorem completeFanBasesIn_biUnion_sub {D : CH.Digraph} {V S : Finset ℕ} {q : ℕ} :
    (completeFanBasesIn D V q S).biUnion id ⊆ S ∩ fanN D V q := by
  intro w hw
  obtain ⟨N₀, hN₀, hwN₀⟩ := mem_biUnion.mp hw
  obtain ⟨hN₀S, T₀, hfan⟩ := mem_completeFanBasesIn.mp hN₀
  exact mem_inter.mpr ⟨hN₀S hwN₀, mem_fanN_of_fan hfan hwN₀⟩

/-- **Fan-Budget Counting Lemma:** Every complete-fan base inside `S` contributes `q + 1` pairwise
disjoint vertices to `S ∩ fanN D V q`. -/
theorem fanBudget_counting {D : CH.Digraph} {V S : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    (q + 1) * completeFansIn D V q S ≤ (S ∩ fanN D V q).card := by
  rw [← completeFanBasesIn_biUnion_card hq2 free reg]
  exact card_le_card completeFanBasesIn_biUnion_sub

/-- Adjoining a complete-fan base `N₀ ⊆ S₂` disjoint from `S₁ ⊆ S₂` increments `completeFansIn` by `≥ 1`. -/
theorem completeFansIn_insert_disjoint_base {D : CH.Digraph} {V S₁ S₂ N₀ T₀ : Finset ℕ} {q : ℕ}
    (hfan : IsCompleteFan D V q N₀ T₀) (hS : S₁ ⊆ S₂) (hN₀S₂ : N₀ ⊆ S₂) (hdisj : Disjoint N₀ S₁) :
    completeFansIn D V q S₁ + 1 ≤ completeFansIn D V q S₂ := by
  have hN₀_not : N₀ ∉ completeFanBasesIn D V q S₁ := by
    intro hm
    have hsub : N₀ ⊆ S₁ := (mem_completeFanBasesIn.mp hm).1
    obtain ⟨w, hw⟩ := card_pos.mp (by rw [hfan.2.2.2.1]; exact Nat.succ_pos q : 0 < N₀.card)
    exact disjoint_left.mp hdisj hw (hsub hw)
  have hsub_ins : insert N₀ (completeFanBasesIn D V q S₁) ⊆ completeFanBasesIn D V q S₂ :=
    insert_subset (mem_completeFanBasesIn.mpr ⟨hN₀S₂, T₀, hfan⟩) (completeFanBasesIn_mono hS)
  have hc := card_le_card hsub_ins
  rw [card_insert_of_notMem hN₀_not] at hc
  exact hc

/-- Global critical-order cap from `MultiFanContraction.completeFan_count_le_pred`:
when `V.card ≤ q * (q + 1)`, `completeFansIn D V q S ≤ q - 1`. -/
theorem completeFansIn_le_pred_of_order {D : CH.Digraph} {V S : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hVne : V.Nonempty) (hV : V.card ≤ q * (q + 1)) :
    completeFansIn D V q S ≤ q - 1 := by
  classical
  let B := completeFanBasesIn D V q S
  let pickT : Finset ℕ → Finset ℕ := fun N₀ =>
    if h : ∃ T₀, IsCompleteFan D V q N₀ T₀ then Classical.choose h else ∅
  let P : Finset (Finset ℕ × Finset ℕ) := B.image (fun N₀ => (N₀, pickT N₀))
  have hPcard : P.card = B.card :=
    card_image_of_injective B fun _ _ h => (Prod.mk.inj h).1
  have hPfan : ∀ p ∈ P, IsCompleteFan D V q p.1 p.2 := by
    intro p hp
    obtain ⟨N₀, hN₀, rfl⟩ := mem_image.mp hp
    have hex : ∃ T₀, IsCompleteFan D V q N₀ T₀ := (mem_completeFanBasesIn.mp hN₀).2
    dsimp only [pickT]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hPinj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨N₁, _, rfl⟩ := mem_image.mp hp₁
    obtain ⟨N₂, _, rfl⟩ := mem_image.mp hp₂
    dsimp only at heq
    subst heq; rfl
  have hcap := completeFan_count_le_pred hq2 free reg hPfan hPinj hVne hV
  rw [hPcard] at hcap
  exact hcap

/-! ### 2. `q`-Freeness Exclusion Lemmas (`P_boost` / `T₀`-Exclusion) -/

/-- General fan-count drop: if `M` is a set of complete-fan bases in `S` none of which lies inside
`A ⊆ S`, then `completeFansIn D V q A + M.card ≤ completeFansIn D V q S`. -/
theorem completeFansIn_drop_of_excluded {D : CH.Digraph} {V S A : Finset ℕ}
    {M : Finset (Finset ℕ)} {q : ℕ}
    (hAS : A ⊆ S) (hMsub : M ⊆ completeFanBasesIn D V q S)
    (hMexcl : ∀ N₀ ∈ M, ¬ (N₀ ⊆ A)) :
    completeFansIn D V q A + M.card ≤ completeFansIn D V q S := by
  have hdisj : Disjoint (completeFanBasesIn D V q A) M := disjoint_left.mpr fun N₀ hA hM =>
    hMexcl N₀ hM (mem_completeFanBasesIn.mp hA).1
  have hsub : completeFanBasesIn D V q A ∪ M ⊆ completeFanBasesIn D V q S :=
    union_subset (completeFanBasesIn_mono hAS) hMsub
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at hc
  exact hc

/-- Self-exclusion: if `z ∈ N₀` for a complete-fan base `N₀ ⊆ S` and `puncture D V z r ⊆ S`,
then `completeFansIn D V q (puncture D V z r) + 1 ≤ completeFansIn D V q S`. -/
theorem completeFansIn_drop_of_mem_base {D : CH.Digraph} {V S N₀ T₀ : Finset ℕ} {q z r : ℕ}
    (hfan : IsCompleteFan D V q N₀ T₀) (hN₀S : N₀ ⊆ S) (hz : z ∈ N₀)
    (hpS : puncture D V z r ⊆ S) :
    completeFansIn D V q (puncture D V z r) + 1 ≤ completeFansIn D V q S := by
  have h := completeFansIn_drop_of_excluded (M := {N₀}) hpS
    (singleton_subset_iff.mpr (mem_completeFanBasesIn.mpr ⟨hN₀S, T₀, hfan⟩))
    (fun N₁ hN₁ hsub => by
      rw [mem_singleton.mp hN₁] at hsub
      exact root_not_mem_puncture (hsub hz))
  rwa [card_singleton] at h

/-- Disjointness exclusion: if `IsCompleteFan D V q N₀ T₀`, `N₀ ⊆ S`, `A ⊆ S`, and `Disjoint A N₀`,
then `completeFansIn D V q A + 1 ≤ completeFansIn D V q S`. -/
theorem completeFansIn_drop_of_disjoint_base {D : CH.Digraph} {V S A N₀ T₀ : Finset ℕ} {q : ℕ}
    (hfan : IsCompleteFan D V q N₀ T₀) (hN₀S : N₀ ⊆ S) (hAS : A ⊆ S) (hdisj : Disjoint A N₀) :
    completeFansIn D V q A + 1 ≤ completeFansIn D V q S := by
  have h := completeFansIn_drop_of_excluded (M := {N₀}) hAS
    (singleton_subset_iff.mpr (mem_completeFanBasesIn.mpr ⟨hN₀S, T₀, hfan⟩))
    (fun N₁ hN₁ hsub => by
      rw [mem_singleton.mp hN₁] at hsub
      obtain ⟨w, hw⟩ := card_pos.mp (by rw [hfan.2.2.2.1]; exact Nat.succ_pos q : 0 < N₀.card)
      exact disjoint_left.mp hdisj (hsub hw) hw)
  rwa [card_singleton] at h

/-! ### 3. Public `T₀`-Rooted Layer System (`setBall`, `setLayer`) & `fan_vertex_ball_lower` -/

/-- Iterative ball from a seed set `T₀` inside `(D, V)`. -/
noncomputable def setBall (D : CH.Digraph) (V T₀ : Finset ℕ) : ℕ → Finset ℕ
  | 0 => T₀
  | m + 1 => by
      classical exact setBall D V T₀ m ∪ V.filter (fun y => ∃ x ∈ setBall D V T₀ m, D x y = true)

theorem setBall_mono (D : CH.Digraph) (V T₀ : Finset ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    setBall D V T₀ m₁ ⊆ setBall D V T₀ m₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx; unfold setBall; exact mem_union_left _ (ih hx)

theorem setBall_sub {D : CH.Digraph} {V T₀ : Finset ℕ} (hT₀ : T₀ ⊆ V) :
    ∀ m, setBall D V T₀ m ⊆ V
  | 0 => hT₀
  | m + 1 => by
      classical exact union_subset (setBall_sub hT₀ m) (filter_subset _ V)

theorem setBall_walk {D : CH.Digraph} {V T₀ : Finset ℕ} (hT₀ : T₀ ⊆ V) :
    ∀ m x, x ∈ setBall D V T₀ m → ∃ t ∈ T₀, ∃ l ≤ m, Walk D V t x l
  | 0, x, hx => ⟨x, hx, 0, le_rfl, .refl x⟩
  | m + 1, x, hx => by
      classical
      unfold setBall at hx
      rcases mem_union.mp hx with hprev | hnew
      · obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hT₀ m x hprev
        exact ⟨t, ht, l, by omega, wk⟩
      · obtain ⟨hxV, y, hy, hyx⟩ := mem_filter.mp hnew
        obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hT₀ m y hy
        exact ⟨t, ht, l + 1, by omega, wk.snoc hxV hyx⟩

/-- `T₀`-exclusion (`q`-freeness): if `z ∈ setBall D V T₀ d`, `d + r < q`, `N₀ ⊆ S`, and
`puncture D V z r ⊆ S`, then `N₀` cannot lie in `puncture D V z r`, dropping `completeFansIn` by `1`. -/
theorem completeFansIn_drop_of_mem_setBall {D : CH.Digraph} {V S N₀ T₀ : Finset ℕ} {q d r z : ℕ}
    (free : QFree D V q) (hfan : IsCompleteFan D V q N₀ T₀)
    (hN₀S : N₀ ⊆ S) (hdr : d + r < q) (hz : z ∈ setBall D V T₀ d)
    (hpS : puncture D V z r ⊆ S) :
    completeFansIn D V q (puncture D V z r) + 1 ≤ completeFansIn D V q S := by
  have hdisj : Disjoint (puncture D V z r) N₀ := disjoint_left.mpr fun x hxp hxN => by
    obtain ⟨t, ht, l, hl, w1⟩ := setBall_walk hfan.2.1 d z hz
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
    obtain ⟨_, hmr⟩ := mem_Icc.mp hm
    have w2 := bfs_depth m x hxm
    exact completeFan_no_short_walk_T_to_N free hfan ht hxN (by omega) (w1.append w2)
  exact completeFansIn_drop_of_disjoint_base hfan hN₀S hpS hdisj

/-- Special case `d = 0`: every `z ∈ T₀` excludes `N₀` from `puncture D V z r` for all `r < q`. -/
theorem completeFansIn_drop_of_mem_target {D : CH.Digraph} {V S N₀ T₀ : Finset ℕ} {q r z : ℕ}
    (free : QFree D V q) (hfan : IsCompleteFan D V q N₀ T₀)
    (hN₀S : N₀ ⊆ S) (hrq : r < q) (hz : z ∈ T₀) (hpS : puncture D V z r ⊆ S) :
    completeFansIn D V q (puncture D V z r) + 1 ≤ completeFansIn D V q S :=
  completeFansIn_drop_of_mem_setBall (d := 0) free hfan hN₀S (by omega) hz hpS

/-- Disjoint BFS layers starting at `L_T 1 = T₀`, `L_T (m + 2) = setBall (m + 1) \ setBall m`. -/
noncomputable def setLayer (D : CH.Digraph) (V T₀ : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => T₀
  | m + 2 => by classical exact setBall D V T₀ (m + 1) \ setBall D V T₀ m

theorem biUnion_setLayer (D : CH.Digraph) (V T₀ : Finset ℕ) :
    ∀ s, 1 ≤ s → (Icc 1 s).biUnion (setLayer D V T₀) = setBall D V T₀ (s - 1) := by
  classical
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => simp [setLayer, setBall]
  | succ s hs ih =>
    have heq : Icc 1 (s + 1) = insert (s + 1) (Icc 1 s) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [heq, biUnion_insert, ih]
    have hlayer : setLayer D V T₀ (s + 1) = setBall D V T₀ s \ setBall D V T₀ (s - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
      rfl
    rw [hlayer, Nat.add_sub_cancel, sdiff_union_of_subset (setBall_mono D V T₀ (by omega))]

theorem setLayer_sub {D : CH.Digraph} {V T₀ : Finset ℕ} (hT₀ : T₀ ⊆ V) :
    ∀ i, 1 ≤ i → setLayer D V T₀ i ⊆ V := by
  intro i hi
  have h1 : setLayer D V T₀ i ⊆ (Icc 1 i).biUnion (setLayer D V T₀) :=
    subset_biUnion_of_mem (setLayer D V T₀) (mem_Icc.mpr ⟨hi, le_rfl⟩)
  rw [biUnion_setLayer D V T₀ i hi] at h1
  exact h1.trans (setBall_sub hT₀ (i - 1))

theorem setLayer_disj (D : CH.Digraph) (V T₀ : Finset ℕ) :
    ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (setLayer D V T₀ i) (setLayer D V T₀ j) := by
  classical
  intro i j hi hj hne
  wlog hlt : i < j generalizing i j
  · exact (this j i hj hi hne.symm (by omega)).symm
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have hsub_i : setLayer D V T₀ i ⊆ setBall D V T₀ m := by
    have h1 : setLayer D V T₀ i ⊆ (Icc 1 i).biUnion (setLayer D V T₀) :=
      subset_biUnion_of_mem _ (mem_Icc.mpr ⟨hi, le_rfl⟩)
    rw [biUnion_setLayer D V T₀ i hi] at h1
    exact h1.trans (setBall_mono D V T₀ (by omega))
  exact disjoint_left.mpr fun x hxi hxj => (Finset.mem_sdiff.mp hxj).2 (hsub_i hxi)

theorem setLayer_step {D : CH.Digraph} {V T₀ : Finset ℕ} :
    ∀ i, 1 ≤ i → ∀ v ∈ setLayer D V T₀ i,
      outN D V v ⊆ (Icc 1 (i + 1)).biUnion (setLayer D V T₀) := by
  classical
  intro i hi v hv y hy
  rw [biUnion_setLayer D V T₀ (i + 1) (by omega), Nat.add_sub_cancel]
  have hv_ball : v ∈ setBall D V T₀ (i - 1) := by
    rw [← biUnion_setLayer D V T₀ i hi]
    exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi, le_rfl⟩, hv⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hv_ball
  unfold setBall
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hy).1, v, hv_ball, (mem_outN.mp hy).2⟩)

theorem setLayer_base_one {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {q : ℕ}
    (hfan : IsCompleteFan D V q N₀ T₀) :
    (setLayer D V T₀ 1).card = q :=
  hfan.2.2.2.2.1

theorem setLayer_base_two {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {q : ℕ}
    (hq1 : 1 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hfan : IsCompleteFan D V q N₀ T₀) :
    2 * (q + 1) - 1 ≤ ((Icc 1 2).biUnion (setLayer D V T₀)).card := by
  classical
  rw [biUnion_setLayer D V T₀ 2 (by decide)]
  obtain ⟨t0, ht0, hsink⟩ := exists_sink (q := q) (free.mono_set hfan.2.1)
    (card_pos.mp (by rw [hfan.2.2.2.2.1]; omega)) (by rw [hfan.2.2.2.2.1])
  have hsub : T₀ ∪ outN D V t0 ⊆ setBall D V T₀ 1 := by
    refine union_subset (setBall_mono D V T₀ (by decide : 0 ≤ 1)) ?_
    intro y hy; unfold setBall
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_outN.mp hy).1, t0, ht0, (mem_outN.mp hy).2⟩)
  have hdisj : Disjoint T₀ (outN D V t0) := disjoint_left.mpr fun y hyT hyo =>
    hsink y hyT (mem_outN.mp hyo).2
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hfan.2.2.2.2.1, reg t0 (hfan.2.1 ht0)] at hc
  change 2 * (q + 1) - 1 ≤ (setBall D V T₀ 1).card
  omega

/-- **Fan-Vertex Ball Lower Bound (`fan_vertex_ball_lower`):**
For any complete fan `(N₀, T₀)`, any `w ∈ N₀`, and any `1 ≤ s ≤ q`:
1. `Disjoint (setBall D V T₀ (s - 1)) N₀`,
2. `setBall D V T₀ (s - 1) ⊆ puncture D V w s`,
3. `s + (setBall D V T₀ (s - 1)).card ≤ (puncture D V w s).card`,
4. (For `2 ≤ q` and exact `(q + 1)`-out-regularity):
   `s + (q + 1) * completeFansIn D V q (setBall D V T₀ (s - 1)) ≤ (puncture D V w s ∩ fanN D V q).card`. -/
theorem fan_vertex_ball_lower {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {q w s : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hfan : IsCompleteFan D V q N₀ T₀) (hwN : w ∈ N₀) (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    Disjoint (setBall D V T₀ (s - 1)) N₀ ∧
    setBall D V T₀ (s - 1) ⊆ puncture D V w s ∧
    s + (setBall D V T₀ (s - 1)).card ≤ (puncture D V w s).card ∧
    s + (q + 1) * completeFansIn D V q (setBall D V T₀ (s - 1)) ≤
      (puncture D V w s ∩ fanN D V q).card := by
  have hwV : w ∈ V := hfan.1 hwN
  have hdisj_ball : Disjoint (setBall D V T₀ (s - 1)) N₀ := disjoint_left.mpr fun x hxb hxN => by
    obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (s - 1) x hxb
    exact completeFan_no_short_walk_T_to_N free hfan ht hxN (by omega) wk
  have hball_sub_punc : setBall D V T₀ (s - 1) ⊆ puncture D V w s := by
    intro x hxb
    have hx_notN : x ∉ N₀ := disjoint_left.mp hdisj_ball hxb
    have hx_ne_w : x ≠ w := fun he => hx_notN (he ▸ hwN)
    obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (s - 1) x hxb
    have hwt : D w t = true := (mem_outN.mp ((hfan.2.2.2.2.2 w hwN).2 ht)).2
    have hball : x ∈ ball D V w s :=
      mem_ball.mpr ⟨setBall_sub hfan.2.1 (s - 1) hxb, l + 1, by omega, .step (hfan.2.1 ht) hwt wk⟩
    rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
    exact hball.resolve_left hx_ne_w
  let cycNext : ℕ → ℕ := fun u => by
    classical exact if h : ∃ y, outN D N₀ u = {y} then Classical.choose h else u
  have hcyc_step : ∀ u ∈ N₀, cycNext u ∈ N₀ ∧ D u (cycNext u) = true := by
    intro u hu
    have hex : ∃ y, outN D N₀ u = {y} := card_eq_one.mp (hfan.2.2.2.2.2 u hu).1
    have hmem : cycNext u ∈ outN D N₀ u := by
      classical
      dsimp only [cycNext]; rw [dite_eq_left hex]
      have hspec : outN D N₀ u = {Classical.choose hex} := Classical.choose_spec hex
      have hself : Classical.choose hex ∈ ({Classical.choose hex} : Finset ℕ) := mem_singleton_self _
      rwa [← hspec] at hself
    exact mem_outN.mp hmem
  have hcyc_walk : ∀ m u, u ∈ N₀ → cycNext^[m] u ∈ N₀ ∧ Walk D V u (cycNext^[m] u) m := by
    intro m
    induction m with
    | zero => intro u hu; exact ⟨hu, .refl u⟩
    | succ m ih =>
      intro u hu
      rw [Function.iterate_succ_apply]
      obtain ⟨h1N, h1a⟩ := hcyc_step u hu
      obtain ⟨hmN, hmw⟩ := ih (cycNext u) h1N
      exact ⟨hmN, .step (hfan.1 h1N) h1a hmw⟩
  have hcyc_inj : Set.InjOn (fun i => cycNext^[i] w) (Icc 1 s : Set ℕ) := by
    intro i hi j hj heq
    by_contra hne
    have hlt_kill : ∀ a b', a ∈ (Icc 1 s : Set ℕ) → b' ∈ (Icc 1 s : Set ℕ) →
        a < b' → cycNext^[a] w = cycNext^[b'] w → False := by
      intro a b' _ hb' hab hab_eq
      have hdiff : cycNext^[b' - a] (cycNext^[a] w) = cycNext^[a] w := by
        rw [← Function.iterate_add_apply, show b' - a + a = b' by omega]; exact hab_eq.symm
      have haN : cycNext^[a] w ∈ N₀ := (hcyc_walk a w hwN).1
      have hwk := (hcyc_walk (b' - a) (cycNext^[a] w) haN).2
      rw [hdiff] at hwk
      have hb'_le := (mem_Icc.mp hb').2
      exact free (cycNext^[a] w) (b' - a) (by omega) (by omega) hwk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_kill i j hi hj hlt heq
    · exact hlt_kill j i hj hi hgt heq.symm
  let C := (Icc 1 s).image (fun i => cycNext^[i] w)
  have hCcard : C.card = s := by
    rw [card_image_of_injOn hcyc_inj, Nat.card_Icc]; omega
  have hCsub : C ⊆ puncture D V w s ∩ N₀ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hi1, his⟩ := mem_Icc.mp hi
    obtain ⟨hiN, hiw⟩ := hcyc_walk i w hwN
    have hne_w : cycNext^[i] w ≠ w := fun he => by
      rw [he] at hiw; exact free w i hi1 (by omega) hiw
    have hball : cycNext^[i] w ∈ ball D V w s := mem_ball.mpr ⟨hfan.1 hiN, i, his, hiw⟩
    rw [ball_eq_insert_puncture hwV s, mem_insert] at hball
    exact mem_inter.mpr ⟨hball.resolve_left hne_w, hiN⟩
  have hdisj_CB : Disjoint C (setBall D V T₀ (s - 1)) :=
    hdisj_ball.symm.mono_left fun x hx => (mem_inter.mp (hCsub hx)).2
  have hpunc_ge : s + (setBall D V T₀ (s - 1)).card ≤ (puncture D V w s).card := by
    have hsub : C ∪ setBall D V T₀ (s - 1) ⊆ puncture D V w s :=
      union_subset (fun x hx => (mem_inter.mp (hCsub hx)).1) hball_sub_punc
    have hc := card_le_card hsub
    rwa [card_union_of_disjoint hdisj_CB, hCcard] at hc
  let Fb := (completeFanBasesIn D V q (setBall D V T₀ (s - 1))).biUnion id
  have hC_fan : C ⊆ puncture D V w s ∩ fanN D V q := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp (hCsub hx)).1, mem_fanN_of_fan hfan (mem_inter.mp (hCsub hx)).2⟩
  have hFb_fan : Fb ⊆ puncture D V w s ∩ fanN D V q := fun x hx => by
    have h1 := completeFanBasesIn_biUnion_sub hx
    exact mem_inter.mpr ⟨hball_sub_punc (mem_inter.mp h1).1, (mem_inter.mp h1).2⟩
  have hdisj_CF : Disjoint C Fb :=
    hdisj_CB.mono_right fun x hx => (mem_inter.mp (completeFanBasesIn_biUnion_sub hx)).1
  have hcap : s + (q + 1) * completeFansIn D V q (setBall D V T₀ (s - 1)) ≤
      (puncture D V w s ∩ fanN D V q).card := by
    have hc := card_le_card (union_subset hC_fan hFb_fan)
    rw [card_union_of_disjoint hdisj_CF, hCcard] at hc
    dsimp only [Fb] at hc
    rw [completeFanBasesIn_biUnion_card hq2 free reg] at hc
    exact hc
  exact ⟨hdisj_ball, hball_sub_punc, hpunc_ge, hcap⟩

/-! ### 4. Capped Induction Budget `fanCap`, Interior Bounds, Jump-Over & Endpoints -/

/-- Capped fan-count budget baked directly into the layer-growth induction:
`fanCap D V q shift bCap L s := min (completeFansIn D V q ((Icc 1 (min s bCap - 1)).biUnion L)) ((s - shift) / 2)`.
Use `bCap = q / 2 + 1` for odd `O_std_TILTED`, and `bCap = q / 2` for even `W4_even`. -/
noncomputable def fanCap (D : CH.Digraph) (V : Finset ℕ) (q shift bCap : ℕ)
    (L : ℕ → Finset ℕ) (s : ℕ) : ℕ :=
  min (completeFansIn D V q ((Icc 1 (min s bCap - 1)).biUnion L)) ((s - shift) / 2)

theorem fanCap_mono {D : CH.Digraph} {V : Finset ℕ} {q shift bCap : ℕ}
    {L : ℕ → Finset ℕ} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    fanCap D V q shift bCap L s₁ ≤ fanCap D V q shift bCap L s₂ := by
  unfold fanCap
  refine min_le_min ?_ (Nat.div_le_div_right (Nat.sub_le_sub_right hle shift))
  refine completeFansIn_mono ?_
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hxi⟩

theorem fanCap_le_completeFansIn {D : CH.Digraph} {V : Finset ℕ} {q shift bCap : ℕ}
    {L : ℕ → Finset ℕ} {s : ℕ} :
    fanCap D V q shift bCap L s ≤ completeFansIn D V q ((Icc 1 (min s bCap - 1)).biUnion L) :=
  min_le_left _ _

theorem fanCap_le_half {D : CH.Digraph} {V : Finset ℕ} {q shift bCap : ℕ}
    {L : ℕ → Finset ℕ} {s : ℕ} :
    fanCap D V q shift bCap L s ≤ (s - shift) / 2 :=
  min_le_right _ _

/-- At a fan step `(L (k + 1), L (k + 2))` with `k + 2 ≤ bCap` and `shift ≤ 1`,
`fanCap` increases by at least `1` across the 2-step jump `k → k + 2`! -/
theorem fanCap_succ_succ_of_fan {D : CH.Digraph} {V : Finset ℕ} {q shift bCap k : ℕ}
    {L : ℕ → Finset ℕ}
    (hk1 : 1 ≤ k) (hshift : shift ≤ 1) (hb : k + 2 ≤ bCap)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 1 → 1 ≤ j → j ≤ k + 1 → i ≠ j → Disjoint (L i) (L j))
    (hfan : IsCompleteFan D V q (L (k + 1)) (L (k + 2))) :
    fanCap D V q shift bCap L k + 1 ≤ fanCap D V q shift bCap L (k + 2) := by
  unfold fanCap
  have hm1 : min k bCap - 1 = k - 1 := by omega
  have hm2 : min (k + 2) bCap - 1 = k + 1 := by omega
  rw [hm1, hm2]
  have hSsub : (Icc 1 (k - 1)).biUnion L ⊆ (Icc 1 (k + 1)).biUnion L := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hxi⟩
  have hLsub : L (k + 1) ⊆ (Icc 1 (k + 1)).biUnion L :=
    subset_biUnion_of_mem L (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hdisj : Disjoint (L (k + 1)) ((Icc 1 (k - 1)).biUnion L) := disjoint_left.mpr fun x hxL hxU => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj (k + 1) i (by omega) le_rfl (mem_Icc.mp hi).1
      (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hxL hxi
  have hinc := completeFansIn_insert_disjoint_base hfan hSsub hLsub hdisj
  have hdiv : (k - shift) / 2 + 1 = (k + 2 - shift) / 2 := by omega
  omega

/-- **Unified Fan-Step Jump-Over Lemma (`a`-schedule + `fanCap`):**
When `(L (k + 1), L (k + 2))` is a complete fan (`|L (k + 1)| = q + 1`, `|L (k + 2)| = q`),
jumping over `L (k + 1)` preserves `(q + 1) * s - shift - fanCap s - a s ≤ |S(s)|` whenever
EITHER `k + 2 ≤ bCap ∧ a k ≤ a (k + 2)` OR `a k + 1 ≤ a (k + 2)` (`W4_even` at `k = b - 1`)! -/
theorem fanCap_jump_over_step {D : CH.Digraph} {V : Finset ℕ} {q shift bCap k : ℕ}
    {L : ℕ → Finset ℕ} {a : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hshift : shift ≤ 1)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (hprev : (q + 1) * k - shift - fanCap D V q shift bCap L k - a k ≤ ((Icc 1 k).biUnion L).card)
    (hfan : IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hsched : (k + 2 ≤ bCap ∧ a k ≤ a (k + 2)) ∨ a k + 1 ≤ a (k + 2)) :
    (q + 1) * (k + 2) - shift - fanCap D V q shift bCap L (k + 2) - a (k + 2) ≤
      ((Icc 1 (k + 2)).biUnion L).card := by
  have hdisj_all : Set.PairwiseDisjoint (Icc 1 (k + 2) : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 hne
  have hdisj_k : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hIcc_split : Icc 1 (k + 2) = insert (k + 2) (insert (k + 1) (Icc 1 k)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hnot2 : k + 2 ∉ insert (k + 1) (Icc 1 k) := by simp
  have hnot1 : k + 1 ∉ Icc 1 k := by simp
  have hcard : ((Icc 1 (k + 2)).biUnion L).card =
      ((Icc 1 k).biUnion L).card + (L (k + 1)).card + (L (k + 2)).card := by
    rw [card_biUnion hdisj_all, card_biUnion hdisj_k, hIcc_split, sum_insert hnot2, sum_insert hnot1]
    omega
  rw [hfan.2.2.2.1, hfan.2.2.2.2.1] at hcard
  have hmul : (q + 1) * (k + 2) = (q + 1) * k + (q + 1) + (q + 1) := by ring
  rcases hsched with ⟨hb, ha⟩ | ha1
  · have hfc := fanCap_succ_succ_of_fan hk1 hshift hb
      (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne) hfan
    omega
  · have hfc := fanCap_mono (D := D) (V := V) (q := q) (shift := shift) (bCap := bCap) (L := L)
      (by omega : k ≤ k + 2)
    omega

private theorem walk_in_layers_fb {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j u x, 1 ≤ j → j + m ≤ k + 2 →
      u ∈ (Icc 1 j).biUnion L → Walk D V u x m →
      x ∈ (Icc 1 (j + m)).biUnion L
  | 0, _, _, _, _, _, hu, .refl _ => hu
  | m + 1, j, u, x, hj1, hjm, hu, .step (b := v) hv huv wk => by
      obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (stepL i hi1 (by omega) u hui (mem_outN.mpr ⟨hv, huv⟩))
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hx := walk_in_layers_fb stepL m (j + 1) v x (by omega) (by omega) hv_in wk
      rwa [show j + 1 + m = j + (m + 1) by omega] at hx

/-- For any `z ∈ L j` (`1 ≤ j ≤ k`) and `s ≤ k - j + 1`, `puncture D V z (s - 1) ⊆ U = S(k)`,
so `fanCap` of `bfs D V z` at radius `s` is bounded by `min (fanCap L (k + 1)) (s / 2)`! -/
theorem fanCap_interior_le_prev {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q shift bCap k j z s : ℕ}
    (hshift : shift ≤ 1) (hk_le : k + 1 ≤ bCap)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hz : z ∈ L j) (hs : s ≤ k - j + 1) :
    fanCap D V q 0 bCap (bfs D V z) s ≤
      min (fanCap D V q shift bCap L (k + 1)) (s / 2) := by
  have hp_sub : (Icc 1 (min s bCap - 1)).biUnion (bfs D V z) ⊆ (Icc 1 k).biUnion L := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
    obtain ⟨_, hms⟩ := mem_Icc.mp hm
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    have hx_in := walk_in_layers_fb stepL m j z x hj1 (by omega) hz_in (bfs_depth m x hxm)
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
    exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
  have hcf := completeFansIn_mono (D := D) (V := V) (q := q) hp_sub
  unfold fanCap
  have hmk : min (k + 1) bCap - 1 = k := by omega
  rw [hmk, Nat.sub_zero]
  have hdiv : s / 2 ≤ (k + 1 - shift) / 2 := by omega
  omega

/-- For any `z ∈ L j` (`1 ≤ j ≤ k`) and `s ≤ k - j + 2`, `puncture D V z (s - 1) ⊆ U ∪ N = S(k + 1)`,
so `fanCap` of `bfs D V z` at radius `s` is bounded by `min (completeFansIn (S(k + 1))) (s / 2)`
(and by `min (fanCap L (k + 2)) (s / 2)` whenever `k + 2 ≤ bCap`)! -/
theorem fanCap_interior_le_curr {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q bCap k j z s : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hz : z ∈ L j) (hs : s ≤ k - j + 2) :
    fanCap D V q 0 bCap (bfs D V z) s ≤
      min (completeFansIn D V q ((Icc 1 (k + 1)).biUnion L)) (s / 2) := by
  have hp_sub : (Icc 1 (min s bCap - 1)).biUnion (bfs D V z) ⊆ (Icc 1 (k + 1)).biUnion L := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
    obtain ⟨_, hms⟩ := mem_Icc.mp hm
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    have hx_in := walk_in_layers_fb stepL m j z x hj1 (by omega) hz_in (bfs_depth m x hxm)
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
    exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
  have hcf := completeFansIn_mono (D := D) (V := V) (q := q) hp_sub
  unfold fanCap
  rw [Nat.sub_zero]
  omega

/-- Self-exclusion interior `fanCap` bound for any fan base vertex `w ∈ L j ∩ N₀` (`N₀ ⊆ S(k)`)
using its `T₀`-rooted layer system `setLayer D V T₀` (`shift = 1`):
for `s ≤ k - j + 1` and `s ≤ q`, `fanCap D V q 1 bCap (setLayer D V T₀) s ≤ min (completeFansIn U - 1) ((s - 1) / 2)`. -/
theorem fanCap_fanVertex_interior_le_prev {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {L : ℕ → Finset ℕ}
    {q bCap k j w s : ℕ}
    (free : QFree D V q)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfan : IsCompleteFan D V q N₀ T₀) (hN₀U : N₀ ⊆ (Icc 1 k).biUnion L)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hwL : w ∈ L j) (hwN : w ∈ N₀)
    (hs_le : s ≤ k - j + 1) (hsq : s ≤ q) :
    fanCap D V q 1 bCap (setLayer D V T₀) s ≤
      min (completeFansIn D V q ((Icc 1 k).biUnion L) - 1) ((s - 1) / 2) := by
  by_cases hs2 : min s bCap ≤ 1
  · unfold fanCap
    have hemp_u : (Icc 1 (min s bCap - 1)).biUnion (setLayer D V T₀) = ∅ := by
      ext x; simp only [mem_biUnion, mem_Icc, notMem_empty, iff_false, not_exists, not_and]; omega
    rw [hemp_u]
    have h0 : completeFansIn D V q ∅ = 0 := by
      rw [completeFansIn, card_eq_zero, eq_empty_iff_forall_notMem]
      intro N₁ hN₁
      obtain ⟨hN₁e, _, hfan₁⟩ := mem_completeFanBasesIn.mp hN₁
      have hcard := hfan₁.2.2.2.1
      rw [subset_empty.mp hN₁e, card_empty] at hcard
      omega
    rw [h0]; omega
  · set m := min s bCap - 1
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have hball_sub_U : (Icc 1 m).biUnion (setLayer D V T₀) ⊆ (Icc 1 k).biUnion L := by
      rw [biUnion_setLayer D V T₀ m hm1]
      intro x hx
      obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (m - 1) x hx
      have hwt : D w t = true := (mem_outN.mp ((hfan.2.2.2.2.2 w hwN).2 ht)).2
      have hw_in : w ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hwL⟩
      have hx_in := walk_in_layers_fb stepL (l + 1) j w x hj1 (by dsimp only [m] at hl; omega)
        hw_in (.step (hfan.2.1 ht) hwt wk)
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
      exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
        by have := (mem_Icc.mp ha).2; dsimp only [m] at hl; omega⟩, hxa⟩
    have hdisj_ball : Disjoint ((Icc 1 m).biUnion (setLayer D V T₀)) N₀ := by
      rw [biUnion_setLayer D V T₀ m hm1]
      exact disjoint_left.mpr fun x hx hxN => by
        obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (m - 1) x hx
        exact completeFan_no_short_walk_T_to_N free hfan ht hxN (by dsimp only [m] at hl; omega) wk
    have hdrop := completeFansIn_drop_of_disjoint_base hfan hN₀U hball_sub_U hdisj_ball
    unfold fanCap
    dsimp only [m] at hdrop
    omega

/-- Self-exclusion interior `fanCap` bound at `s ≤ k - j + 2` (`U ∪ N` horizon) for `w ∈ L j ∩ N₀`. -/
theorem fanCap_fanVertex_interior_le_curr {D : CH.Digraph} {V N₀ T₀ : Finset ℕ} {L : ℕ → Finset ℕ}
    {q bCap k j w s : ℕ}
    (free : QFree D V q)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hfan : IsCompleteFan D V q N₀ T₀) (hN₀UN : N₀ ⊆ (Icc 1 (k + 1)).biUnion L)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hwL : w ∈ L j) (hwN : w ∈ N₀)
    (hs_le : s ≤ k - j + 2) (hsq : s ≤ q) :
    fanCap D V q 1 bCap (setLayer D V T₀) s ≤
      min (completeFansIn D V q ((Icc 1 (k + 1)).biUnion L) - 1) ((s - 1) / 2) := by
  by_cases hs2 : min s bCap ≤ 1
  · unfold fanCap
    have hemp_u : (Icc 1 (min s bCap - 1)).biUnion (setLayer D V T₀) = ∅ := by
      ext x; simp only [mem_biUnion, mem_Icc, notMem_empty, iff_false, not_exists, not_and]; omega
    rw [hemp_u]
    have h0 : completeFansIn D V q ∅ = 0 := by
      rw [completeFansIn, card_eq_zero, eq_empty_iff_forall_notMem]
      intro N₁ hN₁
      obtain ⟨hN₁e, _, hfan₁⟩ := mem_completeFanBasesIn.mp hN₁
      have hcard := hfan₁.2.2.2.1
      rw [subset_empty.mp hN₁e, card_empty] at hcard
      omega
    rw [h0]; omega
  · set m := min s bCap - 1
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have hball_sub_UN : (Icc 1 m).biUnion (setLayer D V T₀) ⊆ (Icc 1 (k + 1)).biUnion L := by
      rw [biUnion_setLayer D V T₀ m hm1]
      intro x hx
      obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (m - 1) x hx
      have hwt : D w t = true := (mem_outN.mp ((hfan.2.2.2.2.2 w hwN).2 ht)).2
      have hw_in : w ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hwL⟩
      have hx_in := walk_in_layers_fb stepL (l + 1) j w x hj1 (by dsimp only [m] at hl; omega)
        hw_in (.step (hfan.2.1 ht) hwt wk)
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx_in
      exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
        by have := (mem_Icc.mp ha).2; dsimp only [m] at hl; omega⟩, hxa⟩
    have hdisj_ball : Disjoint ((Icc 1 m).biUnion (setLayer D V T₀)) N₀ := by
      rw [biUnion_setLayer D V T₀ m hm1]
      exact disjoint_left.mpr fun x hx hxN => by
        obtain ⟨t, ht, l, hl, wk⟩ := setBall_walk hfan.2.1 (m - 1) x hx
        exact completeFan_no_short_walk_T_to_N free hfan ht hxN (by dsimp only [m] at hl; omega) wk
    have hdrop := completeFansIn_drop_of_disjoint_base hfan hN₀UN hball_sub_UN hdisj_ball
    unfold fanCap
    dsimp only [m] at hdrop
    omega

/-- **Odd-`q` Endpoint (`O_std_TILTED`, ALL odd `q ≥ 9`):**
Links a `fanCap` floor (at `bCap = q / 2 + 1`, `a(b) = 0`, `a(b + 1) = 1`) for both `bfs D V v`
and `setLayer D V T₀` directly into `TiltedBallWalk.ballWalk_tilted_odd_allow1`! -/
theorem odd_tilted_of_fanCap_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq9 : 9 ≤ q) (hodd : q % 2 = 1)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hbfs : ∀ v ∈ V,
      (q + 1) * (q / 2) - fanCap D V q 0 (q / 2 + 1) (bfs D V v) (q / 2) ≤
        (puncture D V v (q / 2)).card ∧
      (q + 1) * (q - q / 2) - fanCap D V q 0 (q / 2 + 1) (bfs D V v) (q - q / 2) - 1 ≤
        (puncture D V v (q - q / 2)).card)
    (hset : ∀ N₀ T₀, IsCompleteFan D V q N₀ T₀ →
      (q + 1) * (q / 2) - 1 - fanCap D V q 1 (q / 2 + 1) (setLayer D V T₀) (q / 2) ≤
        (setBall D V T₀ (q / 2 - 1)).card ∧
      (q + 1) * (q - q / 2) - 1 - fanCap D V q 1 (q / 2 + 1) (setLayer D V T₀) (q - q / 2) - 1 ≤
        (setBall D V T₀ (q - q / 2 - 1)).card) :
    q * (q + 1) < V.card := by
  refine ballWalk_tilted_odd_allow1 (fanN := fanN D V q) hq9 hodd ne free reg ?_ ?_
  · intro v hv _
    set c := fanCap D V q 0 (q / 2 + 1) (bfs D V v) (q - q / 2)
    have hc_2 : 2 * c ≤ q / 2 + 1 := by
      have h1 : c ≤ (q - q / 2 - 0) / 2 := fanCap_le_half
      omega
    have hcap : (q + 1) * c ≤ (puncture D V v (q / 2) ∩ fanN D V q).card := by
      have hle : c ≤ completeFansIn D V q ((Icc 1 (min (q - q / 2) (q / 2 + 1) - 1)).biUnion (bfs D V v)) :=
        fanCap_le_completeFansIn
      have hm : min (q - q / 2) (q / 2 + 1) - 1 = q / 2 := by omega
      rw [hm] at hle
      exact (Nat.mul_le_mul_left (q + 1) hle).trans (fanBudget_counting (by omega) free reg)
    have hcb : fanCap D V q 0 (q / 2 + 1) (bfs D V v) (q / 2) ≤ c := fanCap_mono (by omega)
    obtain ⟨hb1, hb2⟩ := hbfs v hv
    exact ⟨c, hc_2, hcap, by omega, hb2⟩
  · intro w _ hwf
    obtain ⟨_, N₀, T₀, hfan, hwN⟩ := mem_fanN.mp hwf
    set c := fanCap D V q 1 (q / 2 + 1) (setLayer D V T₀) (q - q / 2)
    have hc_2 : 2 * c ≤ q / 2 + 1 := by
      have h1 : c ≤ (q - q / 2 - 1) / 2 := fanCap_le_half
      omega
    have hle_cf : c ≤ completeFansIn D V q (setBall D V T₀ (q / 2 - 1)) := by
      have h1 : c ≤ completeFansIn D V q ((Icc 1 (min (q - q / 2) (q / 2 + 1) - 1)).biUnion (setLayer D V T₀)) :=
        fanCap_le_completeFansIn
      have hm : min (q - q / 2) (q / 2 + 1) - 1 = q / 2 := by omega
      rw [hm, biUnion_setLayer D V T₀ (q / 2) (by omega)] at h1
      exact h1
    have hlow_b := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := q / 2) (by omega) (by omega)
    have hlow_hi := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := q - q / 2) (by omega) (by omega)
    have hcap : q / 2 + (q + 1) * c ≤ (puncture D V w (q / 2) ∩ fanN D V q).card :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left (q + 1) hle_cf) (q / 2)).trans hlow_b.2.2.2
    have hcb : fanCap D V q 1 (q / 2 + 1) (setLayer D V T₀) (q / 2) ≤ c := fanCap_mono (by omega)
    obtain ⟨hs1, hs2⟩ := hset N₀ T₀ hfan
    have hm1_big : 1 + c ≤ (q + 1) * (q / 2) := by
      have hb4 : 4 ≤ q / 2 := by omega
      have hcq : c ≤ q / 2 := by omega
      nlinarith only [hq9, hb4, hcq]
    have hm2_big : 2 + c ≤ (q + 1) * (q - q / 2) := by
      have hb5 : 5 ≤ q - q / 2 := by omega
      have hcq : c ≤ q := by omega
      nlinarith only [hb5, hcq]
    have hpb : (q + 1) * (q / 2) + (q / 2 - 1) - c ≤ (puncture D V w (q / 2)).card := by
      have := hlow_b.2.2.1; omega
    have hphi : (q + 1) * (q - q / 2) + (q / 2 - 1) - c ≤ (puncture D V w (q - q / 2)).card := by
      have := hlow_hi.2.2.1; omega
    exact ⟨c, hc_2, hcap, hpb, hphi⟩

/-- **Even-`q` Endpoint (`W4_even`, ALL even `q ≥ 6`):**
Links a `fanCap` floor (at `bCap = q / 2`, `a(b - 1) = 0`, `a(b + 1) = 1`) for both `bfs D V v`
and `setLayer D V T₀` directly into `Weapon4And5.ballWalk_shifted_allow`! -/
theorem even_shifted_of_fanCap_floor {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq6 : 6 ≤ q) (heven : q % 2 = 0)
    (ne : V.Nonempty) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hbfs : ∀ v ∈ V,
      (q + 1) * (q / 2 - 1) - fanCap D V q 0 (q / 2) (bfs D V v) (q / 2 - 1) ≤
        (puncture D V v (q / 2 - 1)).card ∧
      (q + 1) * (q - (q / 2 - 1)) - fanCap D V q 0 (q / 2) (bfs D V v) (q - (q / 2 - 1)) - 1 ≤
        (puncture D V v (q - (q / 2 - 1))).card)
    (hset : ∀ N₀ T₀, IsCompleteFan D V q N₀ T₀ →
      (q + 1) * (q / 2 - 1) - 1 - fanCap D V q 1 (q / 2) (setLayer D V T₀) (q / 2 - 1) ≤
        (setBall D V T₀ (q / 2 - 2)).card ∧
      (q + 1) * (q - (q / 2 - 1)) - 1 - fanCap D V q 1 (q / 2) (setLayer D V T₀) (q - (q / 2 - 1)) - 1 ≤
        (setBall D V T₀ (q - (q / 2 - 1) - 1)).card) :
    q * (q + 1) < V.card := by
  refine ballWalk_shifted_allow (fanN := fanN D V q) hq6 (by omega) ne free reg ?_ ?_ ?_
  · intro v hv _
    set c := fanCap D V q 0 (q / 2) (bfs D V v) (q - (q / 2 - 1))
    have hc_le : c ≤ q - (q / 2 - 1) := by
      have h1 : c ≤ (q - (q / 2 - 1) - 0) / 2 := fanCap_le_half
      omega
    have hcap : (q + 1) * c ≤ (puncture D V v (q / 2 - 1) ∩ fanN D V q).card := by
      have hle : c ≤ completeFansIn D V q ((Icc 1 (min (q - (q / 2 - 1)) (q / 2) - 1)).biUnion (bfs D V v)) :=
        fanCap_le_completeFansIn
      have hm : min (q - (q / 2 - 1)) (q / 2) - 1 = q / 2 - 1 := by omega
      rw [hm] at hle
      exact (Nat.mul_le_mul_left (q + 1) hle).trans (fanBudget_counting (by omega) free reg)
    have hcb : fanCap D V q 0 (q / 2) (bfs D V v) (q / 2 - 1) ≤ c := fanCap_mono (by omega)
    obtain ⟨hb1, hb2⟩ := hbfs v hv
    exact ⟨c, hc_le, hcap, by omega, hb2⟩
  · intro w _ hwf
    obtain ⟨_, N₀, T₀, hfan, hwN⟩ := mem_fanN.mp hwf
    set c := fanCap D V q 1 (q / 2) (setLayer D V T₀) (q - (q / 2 - 1))
    have hc_le : c ≤ q - (q / 2 - 1) := by
      have h1 : c ≤ (q - (q / 2 - 1) - 1) / 2 := fanCap_le_half
      omega
    have hle_cf : c ≤ completeFansIn D V q (setBall D V T₀ (q / 2 - 2)) := by
      have h1 : c ≤ completeFansIn D V q ((Icc 1 (min (q - (q / 2 - 1)) (q / 2) - 1)).biUnion (setLayer D V T₀)) :=
        fanCap_le_completeFansIn
      have hm : min (q - (q / 2 - 1)) (q / 2) - 1 = q / 2 - 1 := by omega
      rw [hm, biUnion_setLayer D V T₀ (q / 2 - 1) (by omega),
        show q / 2 - 1 - 1 = q / 2 - 2 by omega] at h1
      exact h1
    have hlow_a := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := q / 2 - 1) (by omega) (by omega)
    have hlow_b := fan_vertex_ball_lower (by omega) free reg hfan hwN (s := q - (q / 2 - 1)) (by omega) (by omega)
    rw [show q / 2 - 1 - 1 = q / 2 - 2 by omega] at hlow_a
    have hcap : (q / 2 - 1) + (q + 1) * c ≤ (puncture D V w (q / 2 - 1) ∩ fanN D V q).card :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left (q + 1) hle_cf) (q / 2 - 1)).trans hlow_a.2.2.2
    have hcb : fanCap D V q 1 (q / 2) (setLayer D V T₀) (q / 2 - 1) ≤ c := fanCap_mono (by omega)
    obtain ⟨hs1, hs2⟩ := hset N₀ T₀ hfan
    have hm1_big : 1 + c ≤ (q + 1) * (q / 2 - 1) := by
      have ha2 : 2 ≤ q / 2 - 1 := by omega
      have hcq : c ≤ q := by omega
      nlinarith only [ha2, hcq]
    have hm2_big : 2 + c ≤ (q + 1) * (q - (q / 2 - 1)) := by
      have hb4 : 4 ≤ q - (q / 2 - 1) := by omega
      have hcq : c ≤ q := by omega
      nlinarith only [hb4, hcq]
    have hpa : (q + 1) * (q / 2 - 1) + (q / 2 - 2) - c ≤ (puncture D V w (q / 2 - 1)).card := by
      have := hlow_a.2.2.1; omega
    have hpb : (q + 1) * (q - (q / 2 - 1)) + (q / 2 - 1) - c ≤ (puncture D V w (q - (q / 2 - 1))).card := by
      have := hlow_b.2.2.1; omega
    exact ⟨c, hc_le, hcap, hpa, hpb⟩
  · -- `hsmall_eq`: `P(v, q / 2 - 1) ∩ fanN = ∅ → (q + 1) * 2 ≤ |P(v, 2)|` via `bfs2_lt_implies_completeFan`!
    intro v hv hemp
    have h2eq : q - 2 * (q / 2 - 1) = 2 := by omega
    rw [h2eq]
    have h1 : (bfs D V v 1).card = q + 1 := by rw [bfs_one_eq_outN free (by omega) hv, reg v hv]
    have h2 : q + 1 ≤ (bfs D V v 2).card := by
      by_contra hlt
      have hcf := (bfs2_lt_implies_completeFan (by omega) free hv reg (by omega)).1
      obtain ⟨u, hu⟩ := card_pos.mp (by rw [reg v hv]; exact Nat.succ_pos q : 0 < (outN D V v).card)
      have hu1 : u ∈ bfs D V v 1 := by rwa [bfs_one_eq_outN free (by omega) hv]
      have huP : u ∈ puncture D V v (q / 2 - 1) :=
        mem_biUnion.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, hu1⟩
      have huInter : u ∈ puncture D V v (q / 2 - 1) ∩ fanN D V q :=
        mem_inter.mpr ⟨huP, mem_fanN_of_fan hcf hu⟩
      rw [hemp] at huInter
      exact notMem_empty u huInter
    have hcard2 : (puncture D V v 2).card = (bfs D V v 1).card + (bfs D V v 2).card := by
      rw [puncture_card, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide : (1 : ℕ) ≠ 2)]
    omega

/-! ### 5. Pointwise `NestedSuperRelV`, Sound `P_boost`, Abel Summation, `low_kill` & Collar Dichotomy -/

private theorem walk_in_layers_fb_full {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 2 →
      y ∈ (Icc 1 j).biUnion L → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) y x m)
  | 0, j, y, _, _, _, hy, .refl _ => ⟨by simpa using hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have ⟨hx, hw⟩ := walk_in_layers_fb_full stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_fb {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j y x}, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V y x m → Walk D ((Icc 1 k).biUnion L ∪ S) y x m
  | 0, _, y, _, _, _, _, _, .refl _ => .refl y
  | 1, _, _, _, _, _, _, hx, .step _ hvy (.refl _) => .step hx hvy (.refl _)
  | m + 2, j, y, x, hj1, hjm, hy, hx, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L ∪ S := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩)
      exact .step hvU hvy (walk_into_US_fb stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_fb {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_fb he harc w)

private theorem proj_walk_fb {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_fb hp harc w)

set_option maxHeartbeats 600000 in
/-- **Pointwise General `NestedSuperRelV` Sum Theorem (`r = q + 1`, `2 ≤ q`):**
Generalizes `NestedSuperRelV.closed_layer_nested_super_relV_sum` to arbitrary per-vertex monotone
puncture floors `Pz z` on `U = (Icc 1 k).biUnion L`, enabling sound `P_boost` on `S(k - 1) ∩ fanN`! -/
theorem closed_layer_nested_super_relV_pointwise {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {Pz : ℕ → ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hPz_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Pz z s ≤ Pz z (s + 1))
    (hPz_low : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → Pz z s ≤ (puncture D V z s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hhW : hW ≤ (L (k + 1)).card)
    (hvalid : hW = 0 ∨ (L (k + 1)).card ≤ q + 1 ∨ ((L (k + 1)).card = q + 2 ∧ 2 ≤ hW))
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNested q (q + 1) k b (L (k + 1)).card hW loss (Pz z) ds j) +
      hW * sNested q (q + 1) b (L (k + 1)).card hW loss ds ≤
    (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  obtain ⟨S₀, hS₀sub, hS₀card, hExt⟩ :=
    peelNested_exists (U := U) (N := N) (T := T) (loss := loss) (hW := hW)
      free hq2 hNV hTV hUN hNT hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      noPairFan nq hhW hvalid short hsafe_or
  let W := U ∪ S₀
  have hdisj_US₀ : Disjoint U S₀ := hUN.mono_right hS₀sub
  have hWcard : W.card = U.card + hW := by rw [card_union_of_disjoint hdisj_US₀, hS₀card]
  have hNS₀_card : (N \ S₀).card = N.card - hW := by
    have := card_sdiff_add_card_eq_card hS₀sub; omega
  have houtW_ell : ∀ R, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellNested (q + 1) k R N.card hW loss (Pz z) j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_fb_full stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellNested ellTrue; dsimp only [t]
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]
      exact (hPz_low z hzU R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : Pz z t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (hPz_low z hzU t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → Pz z (t + 1) - (N.card - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_fb_full stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              have hxN : x ∈ N := show x ∈ L (k + 1) from haeq ▸ hxa
              by_cases hxS : x ∈ S₀
              · exact mem_union_right _ hxS
              · exact (hxNS (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩)).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hPz_low z hzU (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S₀)
        have hc3 := card_le_card hsub; omega
      have hv2 : t + 2 ≤ R → Pz z (t + 2) + loss + 1 - (q + 1) - (N.card - hW) ≤
          (W.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ ((N \ S₀) ∪ T) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_fb_full stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · by_cases hak1 : a = k + 1
              · have hxN : x ∈ N := show x ∈ L (k + 1) from hak1 ▸ hxa
                by_cases hxS : x ∈ S₀
                · exact mem_union_right _ hxS
                · exact (hxNT (mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hPz_low z hzU (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub; dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  have houtW_delta : ∀ R, R < q → ∀ d ∈ ds,
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        deltaNested q (q + 1) k R N.card hW loss d (Pz z) j ≤ (W.filter (fun x => RelV D V R z x)).card) ∧
      (∀ w ∈ S₀,
        dpIter q d R 0 0 false - billNested q (q + 1) loss N.card hW d ≤
          (W.filter (fun x => RelV D V R w x)).card) := by
    intro R hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    set h_d := max hW (max 1 (N.card + d - (q + 1)))
    have hhd_le : h_d ≤ N.card := by dsimp only [h_d, N]; omega
    obtain ⟨S, sn, hS₀S, sc, hpos, hcost⟩ := hExt d (by omega) hhd_le
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    have hWsubUS : W ⊆ U ∪ S := union_subset subset_union_left (hS₀S.trans subset_union_right)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ W.card + billNested q (q + 1) loss N.card hW d := by
      dsimp only [W] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = N.card - h_d := by
      have := card_sdiff_add_card_eq_card sn; omega
    have hproj_W : ∀ z ∈ W, (puncture F Uc (eMap z) R).card - billNested q (q + 1) loss N.card hW d ≤
        (W.filter (fun x => RelV D V R z x)).card := by
      intro z hzW
      have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
      let A := W.filter (fun x => RelV D V R z x)
      have hsub_Uc : puncture F Uc (eMap z) R ⊆ A.image eMap ∪ (Uc \ W.image eMap) := by
        intro w hw
        have hwUc : w ∈ Uc := puncture_sub hez hw
        by_cases hwW : w ∈ W.image eMap
        · obtain ⟨x, hxW, rfl⟩ := mem_image.mp hwW
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hw)
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hmR⟩ := mem_Icc.mp hm
          have hwkD := proj_walk_fb hpV hFarc (bfs_depth m (eMap x) hwm)
          rw [hpe z, hpe x] at hwkD
          exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxW, hne, m, hmR, hwkD⟩, rfl⟩)
        · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwUc, hwW⟩)
      have heW_sub : W.image eMap ⊆ Uc := fun w hw => by
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp hw; exact heMem x (hWsubUS hxW)
      have hc_part := card_sdiff_add_card_eq_card heW_sub
      rw [card_image_of_injective _ heInj] at hc_part
      have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
      rw [card_image_of_injective _ heInj] at hc_sub
      dsimp only [A] at hc_sub ⊢; omega
    constructor
    · intro j hj z hz
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hzW : z ∈ W := mem_union_left _ hzU
      have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
      have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
      set t := k - j
      have hpref : ∀ s ≤ min t R, Pz z s ≤ (puncture F Uc (eMap z) s).card := by
        intro s hs
        have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have ⟨hw_in, hwkU⟩ := walk_in_layers_fb_full stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwF := lift_walk_fb heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
          have hwU : w ∈ U := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
          have hball : eMap w ∈ ball F Uc (eMap z) s :=
            mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hwF⟩
          rw [ball_eq_insert_puncture hez s, mem_insert] at hball
          exact hball.resolve_left hne
        have hc := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc
        exact (hPz_low z hzU s (by omega)).trans hc
      have hjump : t + 1 ≤ R → Pz z (t + 1) - (N.card - h_d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
        intro _
        have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_fb_full stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_fb stepL hj1 (by omega) hz_in hwUS hwk
          have hwF := lift_walk_fb heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
          have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
          rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := hPz_low z hzU (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc3; omega
      have hdp := dpMonoSharp_sound hFfree hez hFdeg (hPz_mono z hzU) hpref hjump hd2 hdq (by omega)
      have hpr := hproj_W z hzW
      unfold deltaNested; dsimp only [h_d, t] at hdp ⊢; omega
    · intro w hwS₀
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have hdp := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq R 0 0 0 (by omega)
        (fun _ => by simp [puncture_zero]) (by simp [puncture_zero]) le_rfl
      rw [Nat.zero_add] at hdp
      exact (Nat.sub_le_sub_right hdp _).trans (hproj_W w hwW)
  set a := q - b
  have haq : a < q := by dsimp only [a]; omega
  have hpt_pair : ∀ z ∈ W,
      (W.filter (fun y => RelV D V b y z)).card + (W.filter (fun x => RelV D V a z x)).card + 1 ≤ W.card := by
    intro z hzW
    let inB := W.filter (fun y => RelV D V b y z)
    let outA := W.filter (fun x => RelV D V a z x)
    have hdisj : Disjoint inB outA := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2a, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by dsimp only [a] at hm2a; omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outA := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outA) ⊆ W :=
      insert_subset hzW (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outA] at hc; omega
  have hsum_in_out : ∑ z ∈ W, (W.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ W, (W.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) ≤ W.card * (W.card - 1) := by
    have h1 : ∑ z ∈ W, ((W.filter (fun y => RelV D V b y z)).card +
          (W.filter (fun x => RelV D V a z x)).card + 1) ≤ ∑ _z ∈ W, W.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
        sum_add_distrib, hsum_in_out] at h1
    rw [sum_add_distrib]
    have hmul : W.card * W.card = W.card * (W.card - 1) + W.card := by
      rcases Nat.eq_zero_or_pos W.card with h0 | hpos
      · simp [h0]
      · conv_lhs => rw [show W.card = (W.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel hpos]
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hU_lower : ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNested q (q + 1) k b N.card hW loss (Pz z) ds j ≤
      ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    refine sum_le_sum fun j hj => sum_le_sum fun z hz => ?_
    unfold gNested
    have ha_ell := houtW_ell a j hj z hz
    have ha_del := deltaMaxNested_le_of_all fun d hd => (houtW_delta a haq d hd).1 j hj z hz
    have hb_ell := houtW_ell b j hj z hz
    have hb_del := deltaMaxNested_le_of_all fun d hd => (houtW_delta b hbq d hd).1 j hj z hz
    dsimp only [a] at ha_ell ha_del
    exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  have hS₀_lower : hW * sNested q (q + 1) b N.card hW loss ds ≤
      ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card) := by
    calc hW * sNested q (q + 1) b N.card hW loss ds
        = ∑ _w ∈ S₀, sNested q (q + 1) b N.card hW loss ds := by rw [sum_const, smul_eq_mul, hS₀card]
      _ ≤ ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
            (W.filter (fun x => RelV D V b w x)).card) :=
          sum_le_sum fun w hw => by
            unfold sNested
            have ha_s := sReachNested_le_of_all fun d hd => (houtW_delta a haq d hd).2 w hw
            have hb_s := sReachNested_le_of_all fun d hd => (houtW_delta b hbq d hd).2 w hw
            dsimp only [a] at ha_s
            exact Nat.add_le_add ha_s hb_s
  have hsum_split : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) =
      (∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card)) +
      (∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card)) :=
    sum_union hdisj_US₀
  rw [← hWcard]
  exact (Nat.add_le_add hU_lower hS₀_lower).trans (hsum_split ▸ hsum_upper)

/-- **Sound `P_boost` Lower-Bound Reduction (ZERO Antitonicity Assumption on `gb j - g0 j`!):**
Given any boosted subset `B ⊆ S(k - 1)` of size `m ≤ B.card` (e.g. `B = (completeFanBasesIn D V q (S(k - 1))).biUnion id`
of size `(q + 1) * completeFansIn D V q (S(k - 1))`) where every `z ∈ B ∩ L j` achieves `gb j ≤ f j z`,
and every `z ∈ L j` achieves `g0 j ≤ f j z`, any uniform lower bound `minGain ≤ gb j - g0 j` on `j ∈ [1, k - 1]`
gives `(∑ j ∈ Icc 1 k, (L j).card * g0 j) + m * minGain ≤ ∑ j ∈ Icc 1 k, ∑ z ∈ L j, f j z`. -/
theorem sum_layer_boost_subset_min_gain {L : ℕ → Finset ℕ} {B : Finset ℕ}
    {k m minGain : ℕ} {f : ℕ → ℕ → ℕ} {g0 gb : ℕ → ℕ}
    (hk1 : 1 ≤ k)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j))
    (hBsub : B ⊆ (Icc 1 (k - 1)).biUnion L)
    (hm : m ≤ B.card)
    (hAll : ∀ j ∈ Icc 1 k, ∀ z ∈ L j, g0 j ≤ f j z)
    (hBoost : ∀ j ∈ Icc 1 (k - 1), ∀ z ∈ L j, z ∈ B → gb j ≤ f j z)
    (hMin : ∀ j ∈ Icc 1 (k - 1), minGain ≤ gb j - g0 j) :
    (∑ j ∈ Icc 1 k, (L j).card * g0 j) + m * minGain ≤
      ∑ j ∈ Icc 1 k, ∑ z ∈ L j, f j z := by
  have hIcc_split : Icc 1 k = insert k (Icc 1 (k - 1)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have hknot : k ∉ Icc 1 (k - 1) := by simp; omega
  have hlayer_prev : ∀ j ∈ Icc 1 (k - 1),
      (L j).card * g0 j + (L j ∩ B).card * minGain ≤ ∑ z ∈ L j, f j z := by
    intro j hj
    have hjk : j ∈ Icc 1 k := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
    have hsub : L j ∩ B ⊆ L j := inter_subset_left
    rw [← sum_sdiff hsub]
    have h1 : (L j \ (L j ∩ B)).card * g0 j ≤ ∑ z ∈ L j \ (L j ∩ B), f j z := by
      calc (L j \ (L j ∩ B)).card * g0 j = ∑ _z ∈ L j \ (L j ∩ B), g0 j := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ L j \ (L j ∩ B), f j z := sum_le_sum fun z hz => hAll j hjk z (Finset.mem_sdiff.mp hz).1
    have h2 : (L j ∩ B).card * (g0 j + minGain) ≤ ∑ z ∈ L j ∩ B, f j z := by
      calc (L j ∩ B).card * (g0 j + minGain) = ∑ _z ∈ L j ∩ B, (g0 j + minGain) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ L j ∩ B, f j z := sum_le_sum fun z hz => by
            have ha := hAll j hjk z (mem_inter.mp hz).1
            have hb := hBoost j hj z (mem_inter.mp hz).1 (mem_inter.mp hz).2
            have hmg := hMin j hj
            omega
    have hpart := card_sdiff_add_card_eq_card hsub
    have hmul : (L j).card * g0 j + (L j ∩ B).card * minGain =
        (L j \ (L j ∩ B)).card * g0 j + (L j ∩ B).card * (g0 j + minGain) := by
      rw [← hpart]; ring
    omega
  have hlayer_k : (L k).card * g0 k ≤ ∑ z ∈ L k, f k z := by
    calc (L k).card * g0 k = ∑ _z ∈ L k, g0 k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ L k, f k z := sum_le_sum fun z hz => hAll k (mem_Icc.mpr ⟨hk1, le_rfl⟩) z hz
  have hBsum : B.card = ∑ j ∈ Icc 1 (k - 1), (L j ∩ B).card := by
    have hBeq : B = (Icc 1 (k - 1)).biUnion (fun j => L j ∩ B) := by
      ext z; simp only [mem_biUnion, mem_inter]
      constructor
      · intro hzB
        obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp (hBsub hzB)
        exact ⟨j, hj, hzj, hzB⟩
      · rintro ⟨_, _, _, hzB⟩; exact hzB
    have hdisjB : Set.PairwiseDisjoint (Icc 1 (k - 1) : Set ℕ) (fun j => L j ∩ B) :=
      fun i hi j hj hne =>
        (hdisj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
          (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne).mono
          inter_subset_left inter_subset_left
    conv_lhs => rw [hBeq]
    exact card_biUnion hdisjB
  have hsum_prev : (∑ j ∈ Icc 1 (k - 1), (L j).card * g0 j) + B.card * minGain ≤
      ∑ j ∈ Icc 1 (k - 1), ∑ z ∈ L j, f j z := by
    have hsum := sum_le_sum hlayer_prev
    rw [sum_add_distrib, ← sum_mul, ← hBsum] at hsum
    exact hsum
  have hm_le : m * minGain ≤ B.card * minGain := Nat.mul_le_mul_right minGain hm
  rw [hIcc_split, sum_insert hknot, sum_insert hknot]
  omega

/-- **Abel Summation Lower Bound on Antitone Layer Weights:**
For ANY antitone weight function `g0` on `Icc 1 k`, pairwise disjoint layers `L 1 .. L k`,
and prefix lower bounds `sMin j ≤ ((Icc 1 j).biUnion L).card` (`1 ≤ j ≤ k - 1`):
`((Icc 1 k).biUnion L).card * g0 k + ∑ j ∈ Icc 1 (k - 1), sMin j * (g0 j - g0 (j + 1)) ≤ ∑ j ∈ Icc 1 k, (L j).card * g0 j`. -/
theorem sum_layer_antitone_lower_of_prefix {L : ℕ → Finset ℕ} {k : ℕ} {g0 sMin : ℕ → ℕ}
    (hk1 : 1 ≤ k)
    (hdisj : ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j → Disjoint (L i) (L j))
    (hanti : ∀ j, 1 ≤ j → j < k → g0 (j + 1) ≤ g0 j)
    (hsMin : ∀ j, 1 ≤ j → j < k → sMin j ≤ ((Icc 1 j).biUnion L).card) :
    ((Icc 1 k).biUnion L).card * g0 k + ∑ j ∈ Icc 1 (k - 1), sMin j * (g0 j - g0 (j + 1)) ≤
      ∑ j ∈ Icc 1 k, (L j).card * g0 j := by
  have hS_eq : ∀ m, 1 ≤ m → m ≤ k → ((Icc 1 m).biUnion L).card = ∑ j ∈ Icc 1 m, (L j).card := by
    intro m _ hmk
    exact card_biUnion fun i hi j hj hne =>
      hdisj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
        (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have habel : ∀ m, 1 ≤ m → m ≤ k →
      (∑ j ∈ Icc 1 m, (L j).card) * g0 m +
        ∑ j ∈ Icc 1 (m - 1), (∑ i ∈ Icc 1 j, (L i).card) * (g0 j - g0 (j + 1)) =
      ∑ j ∈ Icc 1 m, (L j).card * g0 j := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _
      have h0 : Icc 1 (1 - 1) = ∅ := by decide
      rw [h0, sum_empty, add_zero, Icc_self, sum_singleton, sum_singleton]
    | succ m hm1 ih =>
      intro hmk
      have ih' := ih (by omega)
      have hI1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      have hnot1 : m + 1 ∉ Icc 1 m := by simp
      have hI2 : Icc 1 m = insert m (Icc 1 (m - 1)) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      have hnot2 : m ∉ Icc 1 (m - 1) := by simp; omega
      have hsum_m : ∑ j ∈ Icc 1 m, (∑ i ∈ Icc 1 j, (L i).card) * (g0 j - g0 (j + 1)) =
          (∑ i ∈ Icc 1 m, (L i).card) * (g0 m - g0 (m + 1)) +
            ∑ j ∈ Icc 1 (m - 1), (∑ i ∈ Icc 1 j, (L i).card) * (g0 j - g0 (j + 1)) := by
        conv_lhs => rw [hI2, sum_insert hnot2]
      rw [Nat.add_sub_cancel, hI1, sum_insert hnot1, sum_insert hnot1, hsum_m]
      have hgm := hanti m hm1 (by omega)
      have hsplit : (∑ i ∈ Icc 1 m, (L i).card) * g0 m =
          (∑ i ∈ Icc 1 m, (L i).card) * g0 (m + 1) +
            (∑ i ∈ Icc 1 m, (L i).card) * (g0 m - g0 (m + 1)) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hgm]
      rw [Nat.add_mul]
      omega
  rw [hS_eq k hk1 le_rfl, ← habel k hk1 le_rfl]
  refine Nat.add_le_add_left (sum_le_sum fun j hj => ?_) _
  obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
  have hs := hsMin j hj1 (by omega)
  rw [hS_eq j hj1 (by omega)] at hs
  exact Nat.mul_le_mul_right _ hs

/-- Antitonicity of `gSink` in `j` (for plugging into `sum_layer_antitone_lower_of_prefix`). -/
theorem gSink_antitone_j {q r k b nCard hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gSink q r k b nCard hW loss P ds j₂ ≤ gSink q r k b nCard hW loss P ds j₁ := by
  have hdel : ∀ R, deltaMaxSink q r k R nCard hW loss P ds j₂ ≤
      deltaMaxSink q r k R nCard hW loss P ds j₁ := by
    intro R
    unfold deltaMaxSink
    suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
        ds.foldl (fun acc d => max acc (deltaSink q r k R nCard hW loss d P j₂)) a₂ ≤
        ds.foldl (fun acc d => max acc (deltaSink q r k R nCard hW loss d P j₁)) a₁ from
      this 0 0 le_rfl
    induction ds with
    | nil => intro _ _ ha; exact ha
    | cons d rest ih =>
      intro a₁ a₂ ha
      exact ih _ _ (max_le_max ha (Nat.sub_le_sub_right (dpMonoSharp_mono_t _ _ _ _ _ (by omega)) _))
  unfold gSink ellNested
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (hdel (q - b)))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (hdel b))

/-- Antitonicity of `gNoSink` in `j` (for plugging into `sum_layer_antitone_lower_of_prefix`). -/
theorem gNoSink_antitone_j {q k b hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ q + 1)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gNoSink q k b hW loss P ds j₂ ≤ gNoSink q k b hW loss P ds j₁ := by
  have hdel : ∀ R, deltaMaxNoSink q k R hW loss P ds j₂ ≤
      deltaMaxNoSink q k R hW loss P ds j₁ := by
    intro R
    unfold deltaMaxNoSink
    suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
        ds.foldl (fun acc d => max acc (deltaNoSink q k R hW loss d P j₂)) a₂ ≤
        ds.foldl (fun acc d => max acc (deltaNoSink q k R hW loss d P j₁)) a₁ from
      this 0 0 le_rfl
    induction ds with
    | nil => intro _ _ ha; exact ha
    | cons d rest ih =>
      intro a₁ a₂ ha
      refine ih _ _ (max_le_max ha ?_)
      unfold deltaNoSink deltaNested
      exact max_le_max
        (Nat.sub_le_sub_right (dpMonoSharp_mono_t _ _ _ _ _ (by omega)) _)
        (Nat.sub_le_sub_right (dpMonoSharp_mono_t _ _ _ _ _ (by omega)) _)
  unfold gNoSink ellNested
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (hdel (q - b)))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (hdel b))

/-- **`low_kill_nested` (`above_diagonal_all` Collar Deficiency Kill):**
Whenever `U.card + billNested q (q + 1) loss N.card 0 dL ≤ q * dL` for some `1 ≤ dL ≤ q`,
the layer configuration is impossible! -/
theorem low_kill_nested {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss dL : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (short : (L (k + 2)).card + loss < q + 1)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hdL1 : 1 ≤ dL) (hdLq : dL ≤ q)
    (hkill : ((Icc 1 k).biUnion L).card + billNested q (q + 1) loss (L (k + 1)).card 0 dL ≤ q * dL) :
    False := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  obtain ⟨S₀, _, hS₀0, hExt⟩ :=
    peelNested_exists (U := U) (N := N) (T := T) (loss := loss) (hW := 0)
      free hq2 hNV hTV hUN hNT hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      noPairFan nq (Nat.zero_le _) (Or.inl rfl) short hsafe_or
  have hS₀_emp : S₀ = ∅ := card_eq_zero.mp hS₀0
  obtain ⟨S, sn, _, sc, hpos, hcost⟩ := hExt dL hdL1 (by dsimp only [N]; omega)
  rw [hS₀_emp, union_empty] at hcost
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  have hUSne : (U ∪ S).Nonempty := by
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < S.card)
    exact ⟨w, mem_union_right _ hw⟩
  have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := dL) hdLq)
    (free.mono_set hUSV) hpos hUSne
  change U.card + billNested q (q + 1) loss N.card 0 dL ≤ q * dL at hkill
  omega

/-- Any nonempty out-closed subset `U' ⊆ V` with minimum out-degree `≥ q` has strictly more than `q * q` vertices. -/
theorem outClosed_card_gt_q_sq {D : CH.Digraph} {V U' : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (hU'sub : U' ⊆ V) (hU'ne : U'.Nonempty)
    (hclosed : ∀ v ∈ U', outN D V v ⊆ U')
    (deg : ∀ v ∈ U', q ≤ (outN D V v).card) :
    q * q < U'.card := by
  have hdeg' : ∀ v ∈ U', q ≤ (outN D U' v).card := fun v hv => by
    have hsub : outN D V v ⊆ outN D U' v := fun y hy =>
      mem_outN.mpr ⟨hclosed v hv hy, (mem_outN.mp hy).2⟩
    exact (deg v hv).trans (card_le_card hsub)
  exact above_diagonal_all (q := q) (r := q) le_rfl D U' hU'ne hdeg' (free.mono_set hU'sub)

/-- **Collar Extra-Fan Dichotomy (Closes `W4_even` `dc2` Edge Case!):**
Whenever `completeFansIn D V q U < completeFansIn D V q (U ∪ N)`, EITHER:
1. Some `w ∈ N` sends ALL its out-neighbors into `U ∪ N` (`outN D V w ⊆ U ∪ N`, ready for `absorbCollar`), OR
2. Some complete fan `(N₀, T₀)` satisfies `N₀ ⊆ N` — AND if `(1)` fails and `N.card ≤ 2 * q + 1`,
   then `completeFansIn D V q (U ∪ N) = completeFansIn D V q U + 1`! -/
theorem collar_extra_fan_dichotomy {D : CH.Digraph} {V U N : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (hgt : completeFansIn D V q U < completeFansIn D V q (U ∪ N)) :
    (∃ w ∈ N, outN D V w ⊆ U ∪ N) ∨
    ((∃ N₀ T₀, IsCompleteFan D V q N₀ T₀ ∧ N₀ ⊆ N) ∧
      (N.card ≤ 2 * q + 1 → completeFansIn D V q (U ∪ N) = completeFansIn D V q U + 1)) := by
  have hfan_out : ∀ {N₀ T₀ w}, IsCompleteFan D V q N₀ T₀ → w ∈ N₀ →
      outN D V w ⊆ N₀ ∪ T₀ := by
    intro N₀ T₀ w hfan hw
    obtain ⟨w1, hw1_eq⟩ := card_eq_one.mp (hfan.2.2.2.2.2 w hw).1
    have hw1_out : w1 ∈ outN D N₀ w := by rw [hw1_eq]; exact mem_singleton_self w1
    have hw1N : w1 ∈ N₀ := (mem_outN.mp hw1_out).1
    have hw1_notT : w1 ∉ T₀ := disjoint_left.mp hfan.2.2.1 hw1N
    have hsub : insert w1 T₀ ⊆ outN D V w :=
      insert_subset (mem_outN.mpr ⟨hfan.1 hw1N, (mem_outN.mp hw1_out).2⟩) (hfan.2.2.2.2.2 w hw).2
    have hcard : (insert w1 T₀).card = (outN D V w).card := by
      rw [card_insert_of_notMem hw1_notT, hfan.2.2.2.2.1, reg w (hfan.1 hw)]
    have heq : outN D V w = insert w1 T₀ := (eq_of_subset_of_card_le hsub hcard.ge).symm
    rw [heq]
    exact insert_subset (mem_union_left _ hw1N) subset_union_right
  by_cases hzero : ∃ w ∈ N, outN D V w ⊆ U ∪ N
  · exact Or.inl hzero
  · right
    have hno_cross : ∀ N₀ ∈ completeFanBasesIn D V q (U ∪ N) \ completeFanBasesIn D V q U, N₀ ⊆ N := by
      intro N₀ hN₀
      obtain ⟨hUN, hnotU⟩ := Finset.mem_sdiff.mp hN₀
      obtain ⟨hN₀_UN, T₀, hfan⟩ := mem_completeFanBasesIn.mp hUN
      have hnot_subU : ¬ (N₀ ⊆ U) := fun hs => hnotU (mem_completeFanBasesIn.mpr ⟨hs, T₀, hfan⟩)
      obtain ⟨w, hwN₀, hwnotU⟩ := Finset.not_subset.mp hnot_subU
      have hwN : w ∈ N := (mem_union.mp (hN₀_UN hwN₀)).resolve_left hwnotU
      intro x hxN₀
      rcases mem_union.mp (hN₀_UN hxN₀) with hxU | hxN
      · exfalso
        have hT₀_UN : T₀ ⊆ U ∪ N := (hfan.2.2.2.2.2 x hxN₀).2.trans (closedU x hxU)
        have hw_out : outN D V w ⊆ U ∪ N := (hfan_out hfan hwN₀).trans (union_subset hN₀_UN hT₀_UN)
        exact hzero ⟨w, hwN, hw_out⟩
      · exact hxN
    let Dset := completeFanBasesIn D V q (U ∪ N) \ completeFanBasesIn D V q U
    have hsub_in : completeFanBasesIn D V q U ⊆ completeFanBasesIn D V q (U ∪ N) :=
      completeFanBasesIn_mono subset_union_left
    have hDcard : Dset.card + completeFansIn D V q U = completeFansIn D V q (U ∪ N) :=
      card_sdiff_add_card_eq_card hsub_in
    obtain ⟨N₀, hN₀D⟩ := card_pos.mp (by omega : 0 < Dset.card)
    obtain ⟨_, T₀, hfan₀⟩ := mem_completeFanBasesIn.mp (Finset.mem_sdiff.mp hN₀D).1
    refine ⟨⟨N₀, T₀, hfan₀, hno_cross N₀ hN₀D⟩, fun hNle => ?_⟩
    have hDle1 : Dset.card ≤ 1 := by
      by_contra hge2
      have h2 : 2 ≤ Dset.card := by omega
      obtain ⟨P2, hP2sub, hP2card⟩ := exists_subset_card_eq h2
      obtain ⟨A, B, hne, rfl⟩ := card_eq_two.mp hP2card
      have hAD : A ∈ Dset := hP2sub (mem_insert_self _ _)
      have hBD : B ∈ Dset := hP2sub (mem_insert_of_mem (mem_singleton_self _))
      have hAsubN : A ⊆ N := hno_cross A hAD
      have hBsubN : B ⊆ N := hno_cross B hBD
      obtain ⟨_, TA, hfanA⟩ := mem_completeFanBasesIn.mp (Finset.mem_sdiff.mp hAD).1
      obtain ⟨_, TB, hfanB⟩ := mem_completeFanBasesIn.mp (Finset.mem_sdiff.mp hBD).1
      have hdisjAB : Disjoint A B :=
        (completeFan_disjoint_or_eq hq2 free reg hfanA hfanB).resolve_right hne
      have hc := card_le_card (union_subset hAsubN hBsubN)
      rw [card_union_of_disjoint hdisjAB, hfanA.2.2.2.1, hfanB.2.2.2.1] at hc
      omega
    omega

/-- **Complete Fan Equal to Tight Collar (`|N| = q + 1, |T| < q`) Forces `ball(u₀, q - 1) ⊆ U`:**
If `N` itself is the base of a complete fan `(N, T₀)` while `T.card < q`, then some `u₀ ∈ T₀ ∩ U`
satisfies `ball D V u₀ (q - 1) ⊆ U`, hence `(puncture D V u₀ s).card + 1 ≤ U.card` for ALL `s ≤ q - 1`! -/
theorem no_completeFan_in_collar_of_small_U {D : CH.Digraph} {V U N T T₀ : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (hTlt : T.card < q)
    (hfan : IsCompleteFan D V q N T₀) :
    ∃ u₀ ∈ U, ball D V u₀ (q - 1) ⊆ U ∧
      ∀ s ≤ q - 1, (puncture D V u₀ s).card + 1 ≤ U.card := by
  have hnot_sub : ¬ (T₀ ⊆ T) := fun hsub => by
    have := card_le_card hsub; rw [hfan.2.2.2.2.1] at this; omega
  obtain ⟨u₀, hu₀T₀, hu₀notT⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨w, hwN⟩ := card_pos.mp (by rw [hfan.2.2.2.1]; exact Nat.succ_pos q : 0 < N.card)
  have hu₀_notN : u₀ ∉ N := disjoint_right.mp hfan.2.2.1 hu₀T₀
  have hu₀U : u₀ ∈ U := by
    have hmem := closedN w hwN ((hfan.2.2.2.2.2 w hwN).2 hu₀T₀)
    rcases mem_union.mp hmem with hUN | hT
    · exact (mem_union.mp hUN).resolve_right hu₀_notN
    · exact (hu₀notT hT).elim
  have hdisj_ball : Disjoint (ball D V u₀ (q - 1)) N :=
    completeFan_ball_disjoint_N (by omega) free hfan hu₀T₀
  have hwalk_U : ∀ m x, m ≤ q - 1 → Walk D V u₀ x m → x ∈ U := by
    intro m
    induction m with
    | zero =>
      intro x _ wk; cases wk; exact hu₀U
    | succ m ih =>
      intro x hm wk
      have hx_ball : x ∈ ball D V u₀ (q - 1) := by
        have hxV : x ∈ V := by
          cases wk with
          | step hv _ wk' =>
            have hrec : ∀ {a b n}, a ∈ V → Walk D V a b n → b ∈ V := by
              intro a b n ha w
              induction w with
              | refl => exact ha
              | step hv' _ _ ih' => exact ih' hv'
            exact hrec hv wk'
        exact mem_ball.mpr ⟨hxV, m + 1, hm, wk⟩
      have hx_notN : x ∉ N := disjoint_left.mp hdisj_ball hx_ball
      have hlast : ∃ y ∈ V, Walk D V u₀ y m ∧ D y x = true := by
        have hsplit : ∀ {a b n}, Walk D V a b (n + 1) →
            a ∈ V → ∃ y ∈ V, Walk D V a y n ∧ D y b = true := by
          intro a b n w ha
          induction n generalizing a with
          | zero =>
            cases w with
            | step _ hab w0 => cases w0; exact ⟨a, ha, .refl a, hab⟩
          | succ n ihn =>
            cases w with
            | step hc hac w' =>
              obtain ⟨y, hyV, wy, hyb⟩ := ihn w' hc
              exact ⟨y, hyV, .step hc hac wy, hyb⟩
        exact hsplit wk (hfan.2.1 hu₀T₀)
      obtain ⟨y, _, wy, hyx⟩ := hlast
      have hyU : y ∈ U := ih y (by omega) wy
      have hxV : x ∈ V := (mem_ball.mp hx_ball).1
      exact (mem_union.mp (closedU y hyU (mem_outN.mpr ⟨hxV, hyx⟩))).resolve_right hx_notN
  have hball_U : ball D V u₀ (q - 1) ⊆ U := fun x hx => by
    obtain ⟨_, m, hm, wk⟩ := mem_ball.mp hx
    exact hwalk_U m x hm wk
  refine ⟨u₀, hu₀U, hball_U, fun s hs => ?_⟩
  have hsub : ball D V u₀ s ⊆ U := (ball_mono hs).trans hball_U
  have hc := card_le_card hsub
  rw [ball_card_puncture (hfan.2.1 hu₀T₀) s] at hc
  omega

/-- Absorbing a collar subset `N₀ ⊆ L (k + 1)` with zero arcs into `L (k + 2)` into `L k`. -/
def absorbCollar (L : ℕ → Finset ℕ) (k : ℕ) (N₀ : Finset ℕ) : ℕ → Finset ℕ :=
  fun i =>
    if i = k then L k ∪ N₀
    else if i = k + 1 then L (k + 1) \ N₀
    else L i

/-- `absorbCollar` preserves all closed-layer invariants while adding `|N₀|` to `U` and removing `|N₀|` from `N`. -/
theorem absorbCollar_valid {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {N₀ : Finset ℕ}
    {k : ℕ} (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hN₀sub : N₀ ⊆ L (k + 1))
    (hN₀closed : ∀ w ∈ N₀, outN D V w ⊆ (Icc 1 (k + 1)).biUnion L) :
    let L' := absorbCollar L k N₀
    (∀ i, 1 ≤ i → i ≤ k + 2 → L' i ⊆ V) ∧
    (∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L' i) (L' j)) ∧
    (∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L' i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L') ∧
    (∀ j, 1 ≤ j → j ≤ k - 1 → (Icc 1 j).biUnion L' = (Icc 1 j).biUnion L) ∧
    ((Icc 1 k).biUnion L' = (Icc 1 k).biUnion L ∪ N₀) ∧
    ((Icc 1 (k + 1)).biUnion L' = (Icc 1 (k + 1)).biUnion L) ∧
    (((Icc 1 k).biUnion L').card = ((Icc 1 k).biUnion L).card + N₀.card) ∧
    ((L' (k + 1)).card = (L (k + 1)).card - N₀.card) ∧
    (L' (k + 2) = L (k + 2)) := by
  have hL'_eq_k : absorbCollar L k N₀ k = L k ∪ N₀ := by
    dsimp only [absorbCollar]; rw [ite_eq_left rfl]
  have hL'_eq_k1 : absorbCollar L k N₀ (k + 1) = L (k + 1) \ N₀ := by
    dsimp only [absorbCollar]; rw [ite_eq_right (by omega : k + 1 ≠ k), ite_eq_left rfl]
  have hL'_eq_other : ∀ i, i ≠ k → i ≠ k + 1 → absorbCollar L k N₀ i = L i := fun i h1 h2 => by
    dsimp only [absorbCollar]; rw [ite_eq_right h1, ite_eq_right h2]
  have hL'_prev : ∀ j, 1 ≤ j → j ≤ k - 1 →
      (Icc 1 j).biUnion (absorbCollar L k N₀) = (Icc 1 j).biUnion L := by
    intro j _ hjk
    ext x; simp only [mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨i, ⟨hi1, hij⟩, hxi⟩
      rw [hL'_eq_other i (by omega) (by omega)] at hxi
      exact ⟨i, ⟨hi1, hij⟩, hxi⟩
    · rintro ⟨i, ⟨hi1, hij⟩, hxi⟩
      refine ⟨i, ⟨hi1, hij⟩, ?_⟩
      rw [hL'_eq_other i (by omega) (by omega)]; exact hxi
  have hL'_k : (Icc 1 k).biUnion (absorbCollar L k N₀) = (Icc 1 k).biUnion L ∪ N₀ := by
    ext x; simp only [mem_biUnion, mem_Icc, mem_union]
    constructor
    · rintro ⟨i, ⟨hi1, hik⟩, hxi⟩
      by_cases hiek : i = k
      · rw [hiek, hL'_eq_k] at hxi
        rcases mem_union.mp hxi with hxk | hx0
        · exact Or.inl ⟨k, ⟨hk1, le_rfl⟩, hxk⟩
        · exact Or.inr hx0
      · rw [hL'_eq_other i hiek (by omega)] at hxi
        exact Or.inl ⟨i, ⟨hi1, hik⟩, hxi⟩
    · rintro (⟨i, ⟨hi1, hik⟩, hxi⟩ | hx0)
      · refine ⟨i, ⟨hi1, hik⟩, ?_⟩
        by_cases hiek : i = k
        · rw [hiek, hL'_eq_k]; exact mem_union_left _ (hiek ▸ hxi)
        · rw [hL'_eq_other i hiek (by omega)]; exact hxi
      · exact ⟨k, ⟨hk1, le_rfl⟩, by rw [hL'_eq_k]; exact mem_union_right _ hx0⟩
  have hL'_k1 : (Icc 1 (k + 1)).biUnion (absorbCollar L k N₀) = (Icc 1 (k + 1)).biUnion L := by
    ext x; simp only [mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨i, ⟨hi1, hik1⟩, hxi⟩
      by_cases hiek : i = k
      · rw [hiek, hL'_eq_k] at hxi
        rcases mem_union.mp hxi with hxk | hx0
        · exact ⟨k, ⟨hk1, by omega⟩, hxk⟩
        · exact ⟨k + 1, ⟨by omega, le_rfl⟩, hN₀sub hx0⟩
      · by_cases hiek1 : i = k + 1
        · rw [hiek1, hL'_eq_k1] at hxi
          exact ⟨k + 1, ⟨by omega, le_rfl⟩, (Finset.mem_sdiff.mp hxi).1⟩
        · rw [hL'_eq_other i hiek hiek1] at hxi
          exact ⟨i, ⟨hi1, hik1⟩, hxi⟩
    · rintro ⟨i, ⟨hi1, hik1⟩, hxi⟩
      by_cases hiek : i = k
      · exact ⟨k, ⟨hk1, by omega⟩, by rw [hL'_eq_k]; exact mem_union_left _ (hiek ▸ hxi)⟩
      · by_cases hiek1 : i = k + 1
        · by_cases hx0 : x ∈ N₀
          · exact ⟨k, ⟨hk1, by omega⟩, by rw [hL'_eq_k]; exact mem_union_right _ hx0⟩
          · exact ⟨k + 1, ⟨by omega, le_rfl⟩, by rw [hL'_eq_k1]; exact Finset.mem_sdiff.mpr ⟨hiek1 ▸ hxi, hx0⟩⟩
        · exact ⟨i, ⟨hi1, hik1⟩, by rw [hL'_eq_other i hiek hiek1]; exact hxi⟩
  have hL'_k2 : (Icc 1 (k + 2)).biUnion (absorbCollar L k N₀) = (Icc 1 (k + 2)).biUnion L := by
    have hsplit : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, biUnion_insert, biUnion_insert, hL'_k1, hL'_eq_other (k + 2) (by omega) (by omega)]
  have hdisj_UN₀ : Disjoint ((Icc 1 k).biUnion L) N₀ := disjoint_left.mpr fun x hxU hx0 => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi (hN₀sub hx0)
  have hmem_L' : ∀ i x, x ∈ absorbCollar L k N₀ i → x ∈ L i ∨ (i = k ∧ x ∈ N₀) := by
    intro i x hx
    by_cases h1 : i = k
    · rw [h1, hL'_eq_k] at hx
      rcases mem_union.mp hx with hxk | hx0
      · exact Or.inl (h1.symm ▸ hxk)
      · exact Or.inr ⟨h1, hx0⟩
    · by_cases h2 : i = k + 1
      · rw [h2, hL'_eq_k1] at hx
        exact Or.inl (h2.symm ▸ (Finset.mem_sdiff.mp hx).1)
      · rw [hL'_eq_other i h1 h2] at hx
        exact Or.inl hx
  dsimp only
  refine ⟨?_, ?_, ?_, hL'_prev, hL'_k, hL'_k1, ?_, ?_, hL'_eq_other (k + 2) (by omega) (by omega)⟩
  · intro i hi1 hik2
    by_cases h1 : i = k
    · rw [h1, hL'_eq_k]
      exact union_subset (sub k hk1 (by omega)) (hN₀sub.trans (sub (k + 1) (by omega) (by omega)))
    · by_cases h2 : i = k + 1
      · rw [h2, hL'_eq_k1]; exact sdiff_subset.trans (sub (k + 1) (by omega) (by omega))
      · rw [hL'_eq_other i h1 h2]; exact sub i hi1 hik2
  · intro i j hi1 hik2 hj1 hjk2 hne
    refine disjoint_left.mpr fun x hxi hxj => ?_
    have hkill_k : ∀ {r : ℕ}, 1 ≤ r → r ≤ k + 2 → r ≠ k → x ∈ N₀ → x ∈ absorbCollar L k N₀ r → False := by
      intro r hr1 hrk2 hrnek hx0 hxr
      by_cases hrk1 : r = k + 1
      · rw [hrk1, hL'_eq_k1] at hxr; exact (Finset.mem_sdiff.mp hxr).2 hx0
      · rw [hL'_eq_other r hrnek hrk1] at hxr
        exact disjoint_left.mp (disj (k + 1) r (by omega) (by omega) hr1 hrk2 (Ne.symm hrk1))
          (hN₀sub hx0) hxr
    rcases hmem_L' i x hxi with hxiL | ⟨hik, hx0⟩
    · rcases hmem_L' j x hxj with hxjL | ⟨hjk, hx0⟩
      · exact disjoint_left.mp (disj i j hi1 hik2 hj1 hjk2 hne) hxiL hxjL
      · exact hkill_k hi1 hik2 (hjk ▸ hne) hx0 hxi
    · exact hkill_k hj1 hjk2 (hik ▸ hne.symm) hx0 hxj
  · intro i hi1 hik1 v hv
    by_cases hiek : i = k
    · rw [hiek, hL'_eq_k] at hv
      rw [hiek, hL'_k1]
      rcases mem_union.mp hv with hvk | hv0
      · exact stepL k hk1 (by omega) v hvk
      · exact hN₀closed v hv0
    · by_cases hiek1 : i = k + 1
      · rw [hiek1, hL'_eq_k1] at hv
        rw [hiek1, hL'_k2]
        exact stepL (k + 1) (by omega) le_rfl v (Finset.mem_sdiff.mp hv).1
      · rw [hL'_eq_other i hiek hiek1] at hv
        have hstep := stepL i hi1 hik1 v hv
        by_cases hi1k : i + 1 = k
        · rw [hi1k] at hstep ⊢; rw [hL'_k]; exact hstep.trans subset_union_left
        · rw [hL'_prev (i + 1) (by omega) (by omega)]; exact hstep
  · rw [hL'_k, card_union_of_disjoint hdisj_UN₀]
  · rw [hL'_eq_k1]
    have := card_sdiff_add_card_eq_card hN₀sub; omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.fanBudget_counting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.fanBudget_counting
/-- info: 'LeanCH.Subdiagonal.completeFansIn_drop_of_mem_setBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.completeFansIn_drop_of_mem_setBall
/-- info: 'LeanCH.Subdiagonal.fan_vertex_ball_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.fan_vertex_ball_lower
/-- info: 'LeanCH.Subdiagonal.fanCap_jump_over_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.fanCap_jump_over_step
/-- info: 'LeanCH.Subdiagonal.odd_tilted_of_fanCap_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.odd_tilted_of_fanCap_floor
/-- info: 'LeanCH.Subdiagonal.even_shifted_of_fanCap_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.even_shifted_of_fanCap_floor
/-- info: 'LeanCH.Subdiagonal.closed_layer_nested_super_relV_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_layer_nested_super_relV_pointwise
/-- info: 'LeanCH.Subdiagonal.sum_layer_boost_subset_min_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.sum_layer_boost_subset_min_gain
/-- info: 'LeanCH.Subdiagonal.low_kill_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.low_kill_nested
/-- info: 'LeanCH.Subdiagonal.collar_extra_fan_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.collar_extra_fan_dichotomy
/-- info: 'LeanCH.Subdiagonal.no_completeFan_in_collar_of_small_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.no_completeFan_in_collar_of_small_U
/-- info: 'LeanCH.Subdiagonal.absorbCollar_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.absorbCollar_valid
