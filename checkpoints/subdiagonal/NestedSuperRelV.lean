import checkpoints.subdiagonal.SuperRelV

/-!
# Nested Collar Extension `W_{hW} = U ∪ S_{hW}` + Symmetric `SuperRelV`
(`checkpoints/subdiagonal/NestedSuperRelV.lean`)

Extends `SuperRelV.lean` by running symmetric double-counting on `W := U ∪ S₀` (`|S₀| = hW`,
`S₀ ⊆ N`) instead of only `U`:

1. **`peelNested_exists`:** For any `hW ≤ |N|` with `hW = 0 ∨ (|N| ≤ q + 1) ∨ (|N| = q + 2 ∧ 2 ≤ hW)`,
   fixes a single base set `S₀ ⊆ N` (`|S₀| = hW`) that simultaneously extends to `S₀ ⊆ S ⊆ N`
   of size `h_d = max hW (max 1 (|N| + d - (q + 1)))` for EVERY `d`, achieving the exact nested
   retained-budget bill:
   `billNested q (q + 1) loss |N| hW d = (h_d - hW) + h_d * (d - (loss + 1)) + peel`
   (eliminating `+ hW` from the bill!).
2. **`closed_layer_nested_super_relV_sum`:** On `W = U ∪ S₀` (`|W| = |U| + hW`), for ANY `1 ≤ b < q`:
   - `ellNested` subtracts only `|N| - hW` (instead of `|N|`),
   - `deltaNested` subtracts only `billNested` (instead of `billSharp`),
   - Every vertex `w ∈ S₀` contributes `sNested` (`dpIter q d R 0 0 - billNested`) on BOTH `q - b` and `b`!
   Yielding:
   `(∑ j ∈ Icc 1 k, (L j).card * gNested ...) + hW * sNested ... ≤ (U.card + hW) * (U.card + hW - 1)`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Nested `billNested`, `ellNested`, `deltaNested`, `gNested`, `sNested` -/

/-- Nested retained-budget bill `|Uc| - |U ∪ S₀|` (`hW = |S₀|`). -/
def billNested (q r loss nCard hW d : ℕ) : ℕ :=
  let h_d := max hW (max 1 (nCard + d - r))
  let peel := if loss = 0 ∧ nCard = q + 1 then 0 else peelSharp q nCard h_d
  (h_d - hW) + h_d * (d - (loss + 1)) + peel

/-- Nested `ell` lower bound on `|puncture D V z R ∩ (U ∪ S₀)|` (subtracts `nCard - hW`!). -/
def ellNested (r k R nCard hW loss : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  ellTrue r k R (nCard - hW) loss P j

/-- Nested `delta` lower bound on `|puncture D V z R ∩ (U ∪ S₀)|` for `z ∈ L j`. -/
def deltaNested (q r k R nCard hW loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  let h_d := max hW (max 1 (nCard + d - r))
  dpMonoSharp q d R (nCard - h_d) P (k - j) - billNested q r loss nCard hW d

def deltaMaxNested (q r k R nCard hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaNested q r k R nCard hW loss d P j)) 0

/-- Symmetric nested pair-reach bound `gNested` for `z ∈ L j`. -/
def gNested (q r k b nCard hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellNested r k (q - b) nCard hW loss P j) (deltaMaxNested q r k (q - b) nCard hW loss P ds j) +
    max (ellNested r k b nCard hW loss P j) (deltaMaxNested q r k b nCard hW loss P ds j)

/-- Radius-`R` reach lower bound inside `U ∪ S₀` for each collar vertex `w ∈ S₀`. -/
def sReachNested (q r R nCard hW loss : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (dpIter q d R 0 0 false - billNested q r loss nCard hW d)) 0

/-- Symmetric pair-reach lower bound for each collar vertex `w ∈ S₀`. -/
def sNested (q r b nCard hW loss : ℕ) (ds : List ℕ) : ℕ :=
  sReachNested q r (q - b) nCard hW loss ds + sReachNested q r b nCard hW loss ds

theorem deltaMaxNested_le_of_all {q r k R nCard hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ} {j m : ℕ}
    (h : ∀ d ∈ ds, deltaNested q r k R nCard hW loss d P j ≤ m) :
    deltaMaxNested q r k R nCard hW loss P ds j ≤ m := by
  unfold deltaMaxNested
  suffices ∀ (acc : ℕ), acc ≤ m →
      ds.foldl (fun a d => max a (deltaNested q r k R nCard hW loss d P j)) acc ≤ m from
    this 0 (Nat.zero_le m)
  induction ds with
  | nil => intro acc ha; exact ha
  | cons d rest ih =>
    intro acc ha
    exact ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd')) _ (max_le ha (h d List.mem_cons_self))

theorem sReachNested_le_of_all {q r R nCard hW loss : ℕ} {ds : List ℕ} {m : ℕ}
    (h : ∀ d ∈ ds, dpIter q d R 0 0 false - billNested q r loss nCard hW d ≤ m) :
    sReachNested q r R nCard hW loss ds ≤ m := by
  unfold sReachNested
  suffices ∀ (acc : ℕ), acc ≤ m →
      ds.foldl (fun a d => max a (dpIter q d R 0 0 false - billNested q r loss nCard hW d)) acc ≤ m from
    this 0 (Nat.zero_le m)
  induction ds with
  | nil => intro acc ha; exact ha
  | cons d rest ih =>
    intro acc ha
    exact ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd')) _ (max_le ha (h d List.mem_cons_self))

theorem deltaMaxNested_antitone_j {q r k R nCard hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxNested q r k R nCard hW loss P ds j₂ ≤ deltaMaxNested q r k R nCard hW loss P ds j₁ := by
  unfold deltaMaxNested
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaNested q r k R nCard hW loss d P j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaNested q r k R nCard hW loss d P j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    apply ih
    apply max_le_max ha
    unfold deltaNested
    exact Nat.sub_le_sub_right (dpMonoSharp_mono_t _ _ _ _ _ (by omega)) _

theorem gNested_antitone_j {q r k b nCard hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gNested q r k b nCard hW loss P ds j₂ ≤ gNested q r k b nCard hW loss P ds j₁ := by
  unfold gNested ellNested
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxNested_antitone_j hle))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxNested_antitone_j hle))

/-! ### 2. Nested Peeling Lemma (`peelNested_exists`) -/

/-- Helper: extract distinct `s₁, s₂ ∈ N` (`|N| = q + 2`, `q`-free) sending `≤ 1` total arc
into `N \ {s₁, s₂}`. -/
private theorem exists_cheap_pair_q_plus_2 {D : CH.Digraph} {N : Finset ℕ} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D N q) (hN : N.card = q + 2) :
    ∃ s₁ ∈ N, ∃ s₂ ∈ N, s₁ ≠ s₂ ∧
      (outN D (N \ {s₁, s₂}) s₁).card + (outN D (N \ {s₁, s₂}) s₂).card ≤ 1 := by
  classical
  have hs1_ex : ∃ s₁ ∈ N, (outN D N s₁).card ≤ 1 := by
    by_contra! hall
    have hch2 := above_diagonal_all (q := q) (r := 2) hq2 D N (card_pos.mp (by omega)) hall free
    omega
  obtain ⟨s₁, hs₁N, hs₁_le1⟩ := hs1_ex
  let N₁ := N.erase s₁
  have hN₁_card : N₁.card = q + 1 := by rw [card_erase_of_mem hs₁N, hN]; omega
  by_cases hsink : ∃ s₂ ∈ N₁, (outN D N₁ s₂).card = 0
  · obtain ⟨s₂, hs₂N₁, hs₂0⟩ := hsink
    have hne : s₁ ≠ s₂ := (mem_erase.mp hs₂N₁).1.symm
    refine ⟨s₁, hs₁N, s₂, mem_of_mem_erase hs₂N₁, hne, ?_⟩
    have hsub1 : outN D (N \ {s₁, s₂}) s₁ ⊆ outN D N s₁ := fun y hy =>
      mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
    have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
      obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp (mem_outN.mp hy).1
      exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
    have hc1 := (card_le_card hsub1).trans hs₁_le1
    have hc2 := (card_le_card hsub2).trans hs₂0.le
    omega
  · push Not at hsink
    have hmin1 : ∀ x ∈ N₁, 1 ≤ (outN D N₁ x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
    have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q)
      (free.mono_set (erase_subset s₁ N)) hN₁_card hmin1
    by_cases hs1_zero : (outN D N s₁).card = 0
    · obtain ⟨s₂, hs₂N₁⟩ := card_pos.mp (by omega : 0 < N₁.card)
      refine ⟨s₁, hs₁N, s₂, mem_of_mem_erase hs₂N₁, (mem_erase.mp hs₂N₁).1.symm, ?_⟩
      have hsub1 : outN D (N \ {s₁, s₂}) s₁ ⊆ outN D N s₁ := fun y hy =>
        mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
      have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
        obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp (mem_outN.mp hy).1
        exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
      have hc1 := (card_le_card hsub1).trans hs1_zero.le
      have hc2 := (card_le_card hsub2).trans (hdeg1 s₂ hs₂N₁).le
      omega
    · obtain ⟨s₂, hs₂_eq⟩ := card_eq_one.mp (by omega : (outN D N s₁).card = 1)
      have hs₂_out : s₂ ∈ outN D N s₁ := by rw [hs₂_eq]; exact mem_singleton_self s₂
      have hs₂_ne : s₂ ≠ s₁ := fun he =>
        loopfree free (by omega : 1 ≤ q) hs₁N (he ▸ (mem_outN.mp hs₂_out).2)
      have hs₂N₁ : s₂ ∈ N₁ := mem_erase.mpr ⟨hs₂_ne, (mem_outN.mp hs₂_out).1⟩
      refine ⟨s₁, hs₁N, s₂, (mem_outN.mp hs₂_out).1, hs₂_ne.symm, ?_⟩
      have h1_emp : outN D (N \ {s₁, s₂}) s₁ = ∅ := by
        ext y; simp only [mem_outN, notMem_empty, iff_false, not_and]
        intro hy hs1y
        obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp hy
        have hy_in : y ∈ outN D N s₁ := mem_outN.mpr ⟨hyN, hs1y⟩
        rw [hs₂_eq, mem_singleton] at hy_in
        exact hynot (by simp [hy_in])
      have hsub2 : outN D (N \ {s₁, s₂}) s₂ ⊆ outN D N₁ s₂ := fun y hy => by
        obtain ⟨hyN, hynot⟩ := Finset.mem_sdiff.mp (mem_outN.mp hy).1
        exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun he => hynot (by simp [he]), hyN⟩, (mem_outN.mp hy).2⟩
      have hc2 := (card_le_card hsub2).trans (hdeg1 s₂ hs₂N₁).le
      rw [h1_emp, card_empty]; omega

/-- Helper: turn a peeled set `S ⊆ N` with pointwise/total cross-arc bounds into a closed-shell
retained-budget certificate for any `d`. -/
private theorem budget_of_peel_set {D : CH.Digraph} {V U N S : Finset ℕ} {q d loss pCost : ℕ}
    (un : Disjoint U N) (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (degU : ∀ v ∈ U, q + 1 ≤ (outN D V v).card)
    (hSsub : S ⊆ N) (width : N.card + d ≤ (q + 1) + S.card) (d1 : 1 ≤ d)
    (hSpos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card)
    (hSsum : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ S.card * (d - (loss + 1)) + pCost) :
    (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + S.card + S.card * (d - (loss + 1)) + pCost := by
  classical
  have ds : Disjoint U S := un.mono_right hSsub
  have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨xa, xmiss⟩ := Finset.mem_sdiff.mp hx
      refine mem_outN.mpr ⟨?_, (mem_outN.mp xa).2⟩
      rcases mem_union.mp (closedU v vu xa) with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (Finset.mem_sdiff.mpr ⟨a, xs⟩)).elim
    have hcap := card_le_card hsub
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card hSsub
    have := degU v vu; omega
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases mem_union.mp hv with vu | vs
    · exact d1.trans (core v vu)
    · exact hSpos v vs
  · rw [card_union_of_disjoint ds, sum_union ds]
    have zeroU : ∑ v ∈ U, (d - (outN D (U ∪ S) v).card) = 0 :=
      sum_eq_zero fun v vu => Nat.sub_eq_zero_of_le (core v vu)
    rw [zeroU, zero_add]; omega

set_option maxHeartbeats 600000 in
/-- **Nested Peeling Theorem (`peelNested_exists`):**
Fixes a single base set `S₀ ⊆ N` (`|S₀| = hW`) that simultaneously extends to `S₀ ⊆ S ⊆ N`
of size `h_d = max hW (max 1 (N.card + d - (q + 1)))` for EVERY `d` with `h_d ≤ N.card`! -/
theorem peelNested_exists {D : CH.Digraph} {V U N T : Finset ℕ} {q loss hW : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q)
    (nv : N ⊆ V) (tv : T ⊆ V) (un : Disjoint U N) (nt : Disjoint N T)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 1 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 1 ≤ (outN D V z).card)
    (noPairFan : ¬ IsCompleteFan D V q N T)
    (nq : N.card ≤ q * q) (hhW : hW ≤ N.card)
    (hvalid : hW = 0 ∨ N.card ≤ q + 1 ∨ (N.card = q + 2 ∧ 2 ≤ hW))
    (short : T.card + loss < q + 1)
    (hsafe_or : (N.card - 1) / q ≤ loss ∨ (loss = 0 ∧ N.card = q + 1)) :
    ∃ S₀ ⊆ N, S₀.card = hW ∧
      ∀ d : ℕ, 1 ≤ d → max hW (max 1 (N.card + d - (q + 1))) ≤ N.card →
        ∃ S ⊆ N, S₀ ⊆ S ∧ S.card = max hW (max 1 (N.card + d - (q + 1))) ∧
          (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
          (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
            (U ∪ S₀).card + billNested q (q + 1) loss N.card hW d := by
  classical
  have keep_all : ∀ (S : Finset ℕ), S ⊆ N → ∀ z ∈ S,
      loss + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro S hSsub z zs
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (closedN z (hSsub zs) hx) with a | xt
      · refine mem_union_left _ ?_
        rcases mem_union.mp a with xu | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ xu, (mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨Finset.mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have hc := (degN z (hSsub zs)).trans
      ((card_le_card splitHeads).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    omega
  by_cases hh0 : hW = 0
  · subst hh0
    refine ⟨∅, empty_subset N, card_empty, fun d hd1 hhd => ?_⟩
    set h_d := max 0 (max 1 (N.card + d - (q + 1)))
    have hh_eq : h_d = max 1 (N.card + d - (q + 1)) := by dsimp only [h_d]; omega
    obtain ⟨S, hSsub, hScard, hpos, hcost⟩ :=
      closed_shell_retained_budget_sharp free hq2 nv tv un nt closedU closedN degU degN
        noPairFan nq (by omega : 1 ≤ h_d) hhd (by dsimp only [h_d]; omega) hd1 short hsafe_or
    refine ⟨S, hSsub, empty_subset S, hScard, hpos, ?_⟩
    rw [union_empty]
    unfold billNested; dsimp only [h_d] at hcost ⊢; omega
  · -- `1 ≤ hW`: split on `N.card ≤ q`, `N.card = q + 1`, or `N.card = q + 2` (`2 ≤ hW`)!
    by_cases hNq : N.card ≤ q
    · -- Case 1: `N` acyclic (`|N| ≤ q`): peel `S₀` with 0 cross-arcs, extend inside `N \ S₀` with 0 cross-arcs!
      obtain ⟨S₀, hS₀sub, hS₀card, hS₀pt, _⟩ :=
        cheap_segment_le_sq (by omega : 1 ≤ q) (free.mono_set nv) nq hW hhW
      have hS₀_zero : ∀ z ∈ S₀, (outN D (N \ S₀) z).card = 0 := fun z hz => by
        have := hS₀pt z hz; rw [Nat.div_eq_of_lt (by omega : N.card - 1 < q)] at this; omega
      refine ⟨S₀, hS₀sub, hS₀card, fun d hd1 hhd => ?_⟩
      set h_d := max hW (max 1 (N.card + d - (q + 1)))
      let Nrem := N \ S₀
      have hNrem_card : Nrem.card = N.card - hW := by
        have := card_sdiff_add_card_eq_card hS₀sub; dsimp only [Nrem]; omega
      obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
        cheap_segment_le_sq (N := Nrem) (by omega : 1 ≤ q)
          (free.mono_set (sdiff_subset.trans nv)) (by omega) (h_d - hW) (by dsimp only [h_d]; omega)
      have hdisj : Disjoint S₀ S' := disjoint_left.mpr fun x hx0 hx' =>
        (Finset.mem_sdiff.mp (hS'sub hx')).2 hx0
      let S := S₀ ∪ S'
      have hSsub : S ⊆ N := union_subset hS₀sub (hS'sub.trans sdiff_subset)
      have hScard : S.card = h_d := by rw [card_union_of_disjoint hdisj, hS₀card, hS'card]; dsimp only [h_d]; omega
      have hrem : N \ S = Nrem \ S' := by ext y; simp only [S, Nrem, Finset.mem_sdiff, mem_union]; tauto
      have hS_zero : ∀ z ∈ S, (outN D (N \ S) z).card = 0 := by
        intro z hz
        rcases mem_union.mp hz with hz0 | hz'
        · have hsub : outN D (N \ S) z ⊆ outN D (N \ S₀) z := fun y hy =>
            mem_outN.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1,
              fun hy0 => (Finset.mem_sdiff.mp (mem_outN.mp hy).1).2 (mem_union_left _ hy0)⟩, (mem_outN.mp hy).2⟩
          have := (card_le_card hsub).trans (hS₀_zero z hz0).le; omega
        · rw [hrem]; have := hS'pt z hz'
          rw [Nat.div_eq_of_lt (by omega : Nrem.card - 1 < q)] at this; omega
      have hSpos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
        have := keep_all S hSsub z hz; have := hS_zero z hz; omega
      have hSsum : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ S.card * (d - (loss + 1)) + 0 := by
        calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
            ≤ ∑ _z ∈ S, (d - (loss + 1)) := sum_le_sum fun z hz => by
              have := keep_all S hSsub z hz; have := hS_zero z hz; omega
          _ = S.card * (d - (loss + 1)) + 0 := by rw [sum_const, smul_eq_mul, add_zero]
      obtain ⟨hpos, hcost⟩ := budget_of_peel_set un closedU degU hSsub
        (by dsimp only [h_d] at hScard ⊢; omega) hd1 hSpos hSsum
      refine ⟨S, hSsub, subset_union_left, hScard, hpos, ?_⟩
      have hWcard : (U ∪ S₀).card = U.card + hW := by
        rw [card_union_of_disjoint (un.mono_right hS₀sub), hS₀card]
      rw [hScard] at hcost
      unfold billNested; dsimp only [h_d] at hcost ⊢
      have hle_h : hW ≤ max hW (max 1 (N.card + d - (q + 1))) := le_max_left _ _
      omega
    · by_cases hNq1 : N.card = q + 1
      · -- Case 2: `|N| = q + 1`: pick pivot `w₀ ∈ N`, peel inside acyclic `N.erase w₀`!
        by_cases hloss0 : loss = 0
        · -- Subcase 2a (`loss = 0`): `e0`-save (`peel = 0` for EVERY `h_d ≥ hW`)!
          subst hloss0
          have hpivot : ∃ w0 ∈ N, (outN D N w0).card ≤ 1 ∧
              ((outN D N w0).card = 0 ∨ 1 ≤ (outN D U w0).card) := by
            by_cases hsink : ∃ w0 ∈ N, (outN D N w0).card = 0
            · obtain ⟨w0, hw0, hz⟩ := hsink; exact ⟨w0, hw0, by omega, Or.inl hz⟩
            · push Not at hsink
              have hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card := fun x hx => Nat.pos_of_ne_zero (hsink x hx)
              have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set nv) hNq1 hmin1
              by_cases htoU : ∃ w0 ∈ N, 1 ≤ (outN D U w0).card
              · obtain ⟨w0, hw0, hUpos⟩ := htoU; exact ⟨w0, hw0, by rw [hdeg1 w0 hw0], Or.inr hUpos⟩
              · push Not at htoU; exfalso
                have hTfull : T.card = q ∧ ∀ x ∈ N, T ⊆ outN D V x := by
                  have hall : ∀ x ∈ N, T.card = q ∧ T ⊆ outN D V x := by
                    intro x hx
                    have hU0 : outN D U x = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp (htoU x hx))
                    have hsplit : outN D V x ⊆ outN D N x ∪ outN D T x := fun y hy => by
                      rcases mem_union.mp (closedN x hx hy) with hun | hyT
                      · rcases mem_union.mp hun with hyU | hyN
                        · have : y ∈ outN D U x := mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩
                          rw [hU0] at this; exact absurd this (notMem_empty y)
                        · exact mem_union_left _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
                      · exact mem_union_right _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
                    have hc1 := (degN x hx).trans ((card_le_card hsplit).trans (card_union_le _ _))
                    rw [hdeg1 x hx] at hc1
                    have hTsub_out : outN D T x ⊆ T := fun y hy => (mem_outN.mp hy).1
                    have hTle : T.card ≤ q := by omega
                    have hTge : (outN D T x).card ≤ T.card := card_le_card hTsub_out
                    have hTeq : outN D T x = T := eq_of_subset_of_card_le hTsub_out (by omega)
                    refine ⟨by omega, fun y hy => ?_⟩
                    rw [← hTeq] at hy; exact mem_outN.mpr ⟨tv (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
                  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < N.card)
                  exact ⟨(hall x0 hx0).1, fun x hx => (hall x hx).2⟩
                exact noPairFan ⟨nv, tv, nt, hNq1, hTfull.1, fun x hx => ⟨hdeg1 x hx, hTfull.2 x hx⟩⟩
          obtain ⟨w0, hw0N, _, hw0_ok⟩ := hpivot
          let N' := N.erase w0
          have hN'card : N'.card = q := by rw [card_erase_of_mem hw0N, hNq1]; omega
          obtain ⟨S₀', hS₀'sub, hS₀'card, hS₀'pt, _⟩ :=
            cheap_segment_le_sq (N := N') (by omega : 1 ≤ q)
              (free.mono_set ((erase_subset w0 N).trans nv)) (by omega) (hW - 1) (by omega)
          have hw0_notS₀' : w0 ∉ S₀' := fun hm => (mem_erase.mp (hS₀'sub hm)).1 rfl
          let S₀ := insert w0 S₀'
          have hS₀sub : S₀ ⊆ N := insert_subset hw0N (hS₀'sub.trans (erase_subset w0 N))
          have hS₀card : S₀.card = hW := by rw [card_insert_of_notMem hw0_notS₀', hS₀'card]; omega
          refine ⟨S₀, hS₀sub, hS₀card, fun d hd1 hhd => ?_⟩
          set h_d := max hW (max 1 (N.card + d - (q + 1)))
          let Nrem := N' \ S₀'
          have hNrem_card : Nrem.card = N.card - hW := by
            have := card_sdiff_add_card_eq_card hS₀'sub; dsimp only [Nrem]; omega
          obtain ⟨S'', hS''sub, hS''card, hS''pt, _⟩ :=
            cheap_segment_le_sq (N := Nrem) (by omega : 1 ≤ q)
              (free.mono_set ((sdiff_subset.trans (erase_subset w0 N)).trans nv))
              (by omega) (h_d - hW) (by dsimp only [h_d]; omega)
          have hdisj : Disjoint S₀ S'' := disjoint_left.mpr fun x hx0 hx'' => by
            have hxNrem := hS''sub hx''
            rcases mem_insert.mp hx0 with rfl | hx'
            · exact (mem_erase.mp (Finset.mem_sdiff.mp hxNrem).1).1 rfl
            · exact (Finset.mem_sdiff.mp hxNrem).2 hx'
          let S := S₀ ∪ S''
          have hSsub : S ⊆ N := union_subset hS₀sub ((hS''sub.trans sdiff_subset).trans (erase_subset w0 N))
          have hScard : S.card = h_d := by rw [card_union_of_disjoint hdisj, hS₀card, hS''card]; dsimp only [h_d]; omega
          have hrem : N \ S = Nrem \ S'' := by
            ext y; simp only [S, S₀, Nrem, N', Finset.mem_sdiff, mem_union, mem_insert, mem_erase]; tauto
          have hrem_sub : N \ S ⊆ N' \ S₀' := fun y hy => by
            rw [hrem] at hy; exact (Finset.mem_sdiff.mp hy).1
          have hSpos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := by
            intro z hz
            rcases mem_union.mp hz with hz0 | hz''
            · rcases mem_insert.mp hz0 with hzw | hz'
              · rw [hzw]
                rcases hw0_ok with hw0z | hw0U
                · have h0 : (outN D (N \ S) w0).card = 0 := by
                    have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
                      mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
                    have := (card_le_card hsub).trans hw0z.le; omega
                  have := keep_all S hSsub w0 (hzw ▸ hz); omega
                · have hsub : outN D U w0 ⊆ outN D (U ∪ S) w0 := fun y hy =>
                    mem_outN.mpr ⟨mem_union_left _ (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
                  exact hw0U.trans (card_le_card hsub)
              · have h0 : (outN D (N \ S) z).card = 0 := by
                  have hsub : outN D (N \ S) z ⊆ outN D (N' \ S₀') z := fun y hy =>
                    mem_outN.mpr ⟨hrem_sub (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
                  have h1 := (card_le_card hsub).trans (hS₀'pt z hz')
                  rw [hN'card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1; omega
                have := keep_all S hSsub z hz; omega
            · have h0 : (outN D (N \ S) z).card = 0 := by
                rw [hrem]; have h1 := hS''pt z hz''
                rw [Nat.div_eq_of_lt (by omega : Nrem.card - 1 < q)] at h1; omega
              have := keep_all S hSsub z hz; omega
          have hSsum : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ S.card * (d - (0 + 1)) + 0 := by
            calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
                ≤ ∑ _z ∈ S, (d - 1) := sum_le_sum fun z hz => Nat.sub_le_sub_left (hSpos z hz) d
              _ = S.card * (d - (0 + 1)) + 0 := by rw [sum_const, smul_eq_mul, Nat.zero_add, add_zero]
          obtain ⟨hpos, hcost⟩ := budget_of_peel_set un closedU degU hSsub
            (by dsimp only [h_d] at hScard ⊢; omega) hd1 hSpos hSsum
          refine ⟨S, hSsub, subset_union_left, hScard, hpos, ?_⟩
          have hWcard : (U ∪ S₀).card = U.card + hW := by
            rw [card_union_of_disjoint (un.mono_right hS₀sub), hS₀card]
          rw [hScard] at hcost
          unfold billNested; dsimp only [h_d] at hcost ⊢; rw [ite_eq_left ⟨rfl, hNq1⟩]
          have hle_h : hW ≤ max hW (max 1 (N.card + d - (q + 1))) := le_max_left _ _
          omega
        · -- Subcase 2b (`1 ≤ loss`, `|N| = q + 1`): pick any `w0 ∈ N` with `d^+_N(w0) ≤ 1`, peel `peel ≤ 1`!
          have hw0_ex : ∃ w0 ∈ N, (outN D N w0).card ≤ 1 := by
            by_contra! hall
            have hch2 := above_diagonal_all (q := q) (r := 2) hq2 D N (card_pos.mp (by omega)) hall (free.mono_set nv)
            omega
          obtain ⟨w0, hw0N, hw0_le1⟩ := hw0_ex
          let N' := N.erase w0
          have hN'card : N'.card = q := by rw [card_erase_of_mem hw0N, hNq1]; omega
          obtain ⟨S₀', hS₀'sub, hS₀'card, hS₀'pt, _⟩ :=
            cheap_segment_le_sq (N := N') (by omega : 1 ≤ q)
              (free.mono_set ((erase_subset w0 N).trans nv)) (by omega) (hW - 1) (by omega)
          have hw0_notS₀' : w0 ∉ S₀' := fun hm => (mem_erase.mp (hS₀'sub hm)).1 rfl
          let S₀ := insert w0 S₀'
          have hS₀sub : S₀ ⊆ N := insert_subset hw0N (hS₀'sub.trans (erase_subset w0 N))
          have hS₀card : S₀.card = hW := by rw [card_insert_of_notMem hw0_notS₀', hS₀'card]; omega
          refine ⟨S₀, hS₀sub, hS₀card, fun d hd1 hhd => ?_⟩
          set h_d := max hW (max 1 (N.card + d - (q + 1)))
          let Nrem := N' \ S₀'
          have hNrem_card : Nrem.card = N.card - hW := by
            have := card_sdiff_add_card_eq_card hS₀'sub; dsimp only [Nrem]; omega
          obtain ⟨S'', hS''sub, hS''card, hS''pt, _⟩ :=
            cheap_segment_le_sq (N := Nrem) (by omega : 1 ≤ q)
              (free.mono_set ((sdiff_subset.trans (erase_subset w0 N)).trans nv))
              (by omega) (h_d - hW) (by dsimp only [h_d]; omega)
          have hdisj : Disjoint S₀ S'' := disjoint_left.mpr fun x hx0 hx'' => by
            have hxNrem := hS''sub hx''
            rcases mem_insert.mp hx0 with rfl | hx'
            · exact (mem_erase.mp (Finset.mem_sdiff.mp hxNrem).1).1 rfl
            · exact (Finset.mem_sdiff.mp hxNrem).2 hx'
          let S := S₀ ∪ S''
          have hSsub : S ⊆ N := union_subset hS₀sub ((hS''sub.trans sdiff_subset).trans (erase_subset w0 N))
          have hScard : S.card = h_d := by rw [card_union_of_disjoint hdisj, hS₀card, hS''card]; dsimp only [h_d]; omega
          have hrem : N \ S = Nrem \ S'' := by
            ext y; simp only [S, S₀, Nrem, N', Finset.mem_sdiff, mem_union, mem_insert, mem_erase]; tauto
          have hrem_sub : N \ S ⊆ N' \ S₀' := fun y hy => by
            rw [hrem] at hy; exact (Finset.mem_sdiff.mp hy).1
          have hnonw0_zero : ∀ z ∈ S, z ≠ w0 → (outN D (N \ S) z).card = 0 := by
            intro z hz hne
            rcases mem_union.mp hz with hz0 | hz''
            · have hz' : z ∈ S₀' := (mem_insert.mp hz0).resolve_left hne
              have hsub : outN D (N \ S) z ⊆ outN D (N' \ S₀') z := fun y hy =>
                mem_outN.mpr ⟨hrem_sub (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
              have h1 := (card_le_card hsub).trans (hS₀'pt z hz')
              rw [hN'card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1; omega
            · rw [hrem]; have h1 := hS''pt z hz''
              rw [Nat.div_eq_of_lt (by omega : Nrem.card - 1 < q)] at h1; omega
          have hw0_rem : (outN D (N \ S) w0).card ≤ 1 := by
            have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
              mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
            exact (card_le_card hsub).trans hw0_le1
          have hSpt : ∀ z ∈ S, (outN D (N \ S) z).card ≤ 1 := fun z hz => by
            by_cases hzw : z = w0
            · exact hzw ▸ hw0_rem
            · have := hnonw0_zero z hz hzw; omega
          have hSpos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
            have := keep_all S hSsub z hz; have := hSpt z hz; omega
          have hsum_peel : ∑ z ∈ S, (outN D (N \ S) z).card ≤ 1 := by
            have hw0S : w0 ∈ S := mem_union_left _ (mem_insert_self w0 S₀')
            rw [← add_sum_erase _ _ hw0S]
            have h0 : ∑ z ∈ S.erase w0, (outN D (N \ S) z).card = 0 :=
              sum_eq_zero fun z hz => hnonw0_zero z (mem_of_mem_erase hz) (mem_erase.mp hz).1
            rw [h0, add_zero]; exact hw0_rem
          have hSsum : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ S.card * (d - (loss + 1)) + 1 := by
            calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
                ≤ ∑ z ∈ S, ((d - (loss + 1)) + (outN D (N \ S) z).card) := sum_le_sum fun z hz => by
                  have := keep_all S hSsub z hz; omega
              _ = S.card * (d - (loss + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
                    rw [sum_add_distrib, sum_const, smul_eq_mul]
              _ ≤ S.card * (d - (loss + 1)) + 1 := Nat.add_le_add_left hsum_peel _
          obtain ⟨hpos, hcost⟩ := budget_of_peel_set un closedU degU hSsub
            (by dsimp only [h_d] at hScard ⊢; omega) hd1 hSpos hSsum
          refine ⟨S, hSsub, subset_union_left, hScard, hpos, ?_⟩
          have hWcard : (U ∪ S₀).card = U.card + hW := by
            rw [card_union_of_disjoint (un.mono_right hS₀sub), hS₀card]
          have hps1 : peelSharp q N.card h_d = 1 := by
            have hhd1 : 1 ≤ h_d := by dsimp only [h_d]; omega
            obtain ⟨m, hm⟩ : ∃ m, h_d = m + 1 := ⟨h_d - 1, by omega⟩
            rw [hm]; unfold peelSharp
            rw [ite_eq_right (by omega : ¬ N.card ≤ q), ite_eq_right (by omega : ¬ 2 * q < N.card)]
            dsimp only; rw [ite_eq_left (by omega : N.card - q = 1)]
          rw [hScard] at hcost
          unfold billNested; dsimp only [h_d] at hcost hps1 ⊢; rw [ite_eq_right (by omega : ¬(loss = 0 ∧ N.card = q + 1)), hps1]
          have hle_h : hW ≤ max hW (max 1 (N.card + d - (q + 1))) := le_max_left _ _
          omega
      · -- Case 3: `|N| = q + 2` and `2 ≤ hW`: peel cheap pair `{s₁, s₂}` + acyclic `N \ {s₁, s₂}`!
        have hNq2 : N.card = q + 2 ∧ 2 ≤ hW := by rcases hvalid with h0 | hle | h2 <;> [omega; omega; exact h2]
        obtain ⟨hN2, hhW2⟩ := hNq2
        have hloss1 : 1 ≤ loss := by
          rcases hsafe_or with hsafe | ⟨_, hbad⟩
          · have : (N.card - 1) / q = 1 := by
              have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by omega : 1 * q ≤ N.card - 1)
              have h2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by omega : N.card - 1 < 2 * q)
              omega
            omega
          · omega
        obtain ⟨s₁, hs₁N, s₂, hs₂N, hne12, h12_sum⟩ := exists_cheap_pair_q_plus_2 hq2 (free.mono_set nv) hN2
        have hpair_sub : ({s₁, s₂} : Finset ℕ) ⊆ N := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'
          · exact hs₁N
          · rw [mem_singleton.mp hx']; exact hs₂N
        let N₂ := N \ {s₁, s₂}
        have hN₂card : N₂.card = q := by
          have := card_sdiff_add_card_eq_card hpair_sub
          rw [card_pair hne12, hN2] at this; dsimp only [N₂]; omega
        obtain ⟨S₀', hS₀'sub, hS₀'card, hS₀'pt, _⟩ :=
          cheap_segment_le_sq (N := N₂) (by omega : 1 ≤ q)
            (free.mono_set (sdiff_subset.trans nv)) (by omega) (hW - 2) (by omega)
        have hdisj_p0 : Disjoint ({s₁, s₂} : Finset ℕ) S₀' := disjoint_left.mpr fun x hxp hx' =>
          (Finset.mem_sdiff.mp (hS₀'sub hx')).2 hxp
        let S₀ := {s₁, s₂} ∪ S₀'
        have hS₀sub : S₀ ⊆ N := union_subset hpair_sub (hS₀'sub.trans sdiff_subset)
        have hS₀card : S₀.card = hW := by
          rw [card_union_of_disjoint hdisj_p0, card_pair hne12, hS₀'card]; omega
        refine ⟨S₀, hS₀sub, hS₀card, fun d hd1 hhd => ?_⟩
        set h_d := max hW (max 1 (N.card + d - (q + 1)))
        let Nrem := N₂ \ S₀'
        have hNrem_card : Nrem.card = N.card - hW := by
          have := card_sdiff_add_card_eq_card hS₀'sub; dsimp only [Nrem]; omega
        obtain ⟨S'', hS''sub, hS''card, hS''pt, _⟩ :=
          cheap_segment_le_sq (N := Nrem) (by omega : 1 ≤ q)
            (free.mono_set ((sdiff_subset.trans sdiff_subset).trans nv))
            (by omega) (h_d - hW) (by dsimp only [h_d]; omega)
        have hdisj : Disjoint S₀ S'' := disjoint_left.mpr fun x hx0 hx'' => by
          have hxNrem := hS''sub hx''
          rcases mem_union.mp hx0 with hxp | hx'
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxNrem).1).2 hxp
          · exact (Finset.mem_sdiff.mp hxNrem).2 hx'
        let S := S₀ ∪ S''
        have hSsub : S ⊆ N := union_subset hS₀sub ((hS''sub.trans sdiff_subset).trans sdiff_subset)
        have hScard : S.card = h_d := by rw [card_union_of_disjoint hdisj, hS₀card, hS''card]; dsimp only [h_d]; omega
        have hrem : N \ S = Nrem \ S'' := by
          ext y; simp only [S, S₀, Nrem, N₂, Finset.mem_sdiff, mem_union]; tauto
        have hrem_sub_N₂ : N \ S ⊆ N₂ := fun y hy => by
          rw [hrem] at hy; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
        have hrem_sub_Nrem : N \ S ⊆ N₂ \ S₀' := fun y hy => by
          rw [hrem] at hy; exact (Finset.mem_sdiff.mp hy).1
        have hrest_zero : ∀ z ∈ S₀' ∪ S'', (outN D (N \ S) z).card = 0 := by
          intro z hz
          rcases mem_union.mp hz with hz' | hz''
          · have hsub : outN D (N \ S) z ⊆ outN D (N₂ \ S₀') z := fun y hy =>
              mem_outN.mpr ⟨hrem_sub_Nrem (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
            have h1 := (card_le_card hsub).trans (hS₀'pt z hz')
            rw [hN₂card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1; omega
          · rw [hrem]; have h1 := hS''pt z hz''
            rw [Nat.div_eq_of_lt (by omega : Nrem.card - 1 < q)] at h1; omega
        have h12_rem : (outN D (N \ S) s₁).card + (outN D (N \ S) s₂).card ≤ 1 := by
          have hs1 : outN D (N \ S) s₁ ⊆ outN D N₂ s₁ := fun y hy =>
            mem_outN.mpr ⟨hrem_sub_N₂ (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
          have hs2 : outN D (N \ S) s₂ ⊆ outN D N₂ s₂ := fun y hy =>
            mem_outN.mpr ⟨hrem_sub_N₂ (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
          have c1 := card_le_card hs1; have c2 := card_le_card hs2
          dsimp only [N₂] at c1 c2; omega
        have hSsplit : S = {s₁, s₂} ∪ (S₀' ∪ S'') := by
          ext y; simp only [S, S₀, mem_union]; tauto
        have hdisj_pRest : Disjoint ({s₁, s₂} : Finset ℕ) (S₀' ∪ S'') :=
          disjoint_union_right.mpr ⟨hdisj_p0, hdisj.mono_left subset_union_left⟩
        have hSpt : ∀ z ∈ S, (outN D (N \ S) z).card ≤ 1 := by
          intro z hz; rw [hSsplit] at hz
          rcases mem_union.mp hz with hxp | hzr
          · rcases mem_insert.mp hxp with rfl | hx2
            · omega
            · rw [mem_singleton.mp hx2]; omega
          · have := hrest_zero z hzr; omega
        have hSpos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
          have := keep_all S hSsub z hz; have := hSpt z hz; omega
        have hsum_peel : ∑ z ∈ S, (outN D (N \ S) z).card ≤ 1 := by
          have h1 : ∑ z ∈ S, (outN D (N \ S) z).card =
              ∑ z ∈ ({s₁, s₂} : Finset ℕ) ∪ (S₀' ∪ S''), (outN D (N \ S) z).card := by
            congr 1
          rw [h1, sum_union hdisj_pRest, sum_pair hne12, sum_eq_zero hrest_zero, add_zero]
          exact h12_rem
        have hSsum : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ S.card * (d - (loss + 1)) + 1 := by
          calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
              ≤ ∑ z ∈ S, ((d - (loss + 1)) + (outN D (N \ S) z).card) := sum_le_sum fun z hz => by
                have := keep_all S hSsub z hz; omega
            _ = S.card * (d - (loss + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
                  rw [sum_add_distrib, sum_const, smul_eq_mul]
            _ ≤ S.card * (d - (loss + 1)) + 1 := Nat.add_le_add_left hsum_peel _
        obtain ⟨hpos, hcost⟩ := budget_of_peel_set un closedU degU hSsub
          (by dsimp only [h_d] at hScard ⊢; omega) hd1 hSpos hSsum
        refine ⟨S, hSsub, subset_union_left, hScard, hpos, ?_⟩
        have hWcard : (U ∪ S₀).card = U.card + hW := by
          rw [card_union_of_disjoint (un.mono_right hS₀sub), hS₀card]
        have hps1 : peelSharp q N.card h_d = 1 := by
          have hhd2 : 2 ≤ h_d := by dsimp only [h_d]; omega
          obtain ⟨m, hm⟩ : ∃ m, h_d = m + 1 := ⟨h_d - 1, by omega⟩
          rw [hm]; unfold peelSharp
          rw [ite_eq_right (by omega : ¬ N.card ≤ q), ite_eq_right (by omega : ¬ 2 * q < N.card)]
          dsimp only; rw [ite_eq_right (by omega : ¬ N.card - q = 1), ite_eq_left (by omega : N.card - q = 2 ∧ 2 ≤ m + 1)]
        rw [hScard] at hcost
        unfold billNested; dsimp only [h_d] at hcost hps1 ⊢; rw [ite_eq_right (by omega : ¬(loss = 0 ∧ N.card = q + 1)), hps1]
        have hle_h : hW ≤ max hW (max 1 (N.card + d - (q + 1))) := le_max_left _ _
        omega

/-! ### 3. Master Nested `SuperRelV` Sum Theorem (`closed_layer_nested_super_relV_sum`) -/

private theorem walk_in_layers_ns {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      have ⟨hx, hw⟩ := walk_in_layers_ns stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_ns {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      exact .step hvU hvy (walk_into_US_ns stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_ns {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_ns he harc w)

private theorem proj_walk_ns {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_ns hp harc w)

/-- **Master Nested Symmetric `SuperRelV` Sum Theorem (`r = q + 1`, `2 ≤ q`):**
Runs double-counting on `W := U ∪ S₀` (`|S₀| = hW`, `|W| = |U| + hW`) for ANY `1 ≤ b < q`! -/
theorem closed_layer_nested_super_relV_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hhW : hW ≤ (L (k + 1)).card)
    (hvalid : hW = 0 ∨ (L (k + 1)).card ≤ q + 1 ∨ ((L (k + 1)).card = q + 2 ∧ 2 ≤ hW))
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    (∑ j ∈ Icc 1 k, (L j).card * gNested q (q + 1) k b (L (k + 1)).card hW loss P ds j) +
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
  -- Obtain the fixed nested collar base `S₀ ⊆ N` (`|S₀| = hW`)!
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
  -- 1. Universal `ellNested` bound inside `W` for `z ∈ L j` and ANY `1 ≤ R < q`!
  have houtW_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellNested (q + 1) k R N.card hW loss P j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_ns stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellNested ellTrue; dsimp only
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]
      exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - (N.card - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_ns stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S₀)
        have hc3 := card_le_card hsub
        omega
      have hv2 : t + 2 ≤ R → P (t + 2) + loss + 1 - (q + 1) - (N.card - hW) ≤
          (W.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ ((N \ S₀) ∪ T) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_ns stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub
        dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  -- 2. Universal `deltaNested` AND `sReachNested` bounds inside `W` via projected deficiency completion!
  have houtW_delta : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds,
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        deltaNested q (q + 1) k R N.card hW loss d P j ≤ (W.filter (fun x => RelV D V R z x)).card) ∧
      (∀ w ∈ S₀,
        dpIter q d R 0 0 false - billNested q (q + 1) loss N.card hW d ≤
          (W.filter (fun x => RelV D V R w x)).card) := by
    intro R hR1 hRq d hd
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
          have hwkD := proj_walk_ns hpV hFarc (bfs_depth m (eMap x) hwm)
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
      have hpref : ∀ s ≤ min t R, P s ≤ (puncture F Uc (eMap z) s).card := by
        intro s hs
        have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have ⟨hw_in, hwkU⟩ := walk_in_layers_ns stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwF := lift_walk_ns heMem hFarc_e hwkUS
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
        exact (low z (hUV hzU) s (by omega)).trans hc
      have hjump : t + 1 ≤ R → P (t + 1) - (N.card - h_d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
        intro _
        have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_ns stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_ns stepL hj1 (by omega) hz_in hwUS hwk
          have hwF := lift_walk_ns heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
          have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
          rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := low z (hUV hzU) (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc3
        omega
      have hdp := dpMonoSharp_sound hFfree hez hFdeg hPmono hpref hjump hd2 hdq (by omega)
      have hpr := hproj_W z hzW
      unfold deltaNested; dsimp only [h_d, t] at hdp ⊢; omega
    · intro w hwS₀
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have hdp := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq R 0 0 0 (by omega)
        (fun h0 => by omega) (by simp [puncture_zero]) le_rfl
      rw [Nat.zero_add] at hdp
      exact (Nat.sub_le_sub_right hdp _).trans (hproj_W w hwW)
  -- 3. Symmetric double counting on `W` for `(b, q - b)`!
  set a := q - b
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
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
    have hsum_le : ∑ z ∈ W, ((W.filter (fun y => RelV D V b y z)).card +
          (W.filter (fun x => RelV D V a z x)).card) + W.card ≤ W.card * W.card := by
      have h1 : ∑ z ∈ W, ((W.filter (fun y => RelV D V b y z)).card +
            (W.filter (fun x => RelV D V a z x)).card + 1) ≤ ∑ _z ∈ W, W.card :=
        sum_le_sum fun z hz => hpt_pair z hz
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul] at h1
      exact h1
    rw [sum_add_distrib, hsum_in_out] at hsum_le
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
  have hsum_split : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) =
      (∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card)) +
      (∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card)) :=
    sum_union hdisj_US₀
  have hU_lower : ∑ j ∈ Icc 1 k, (L j).card * gNested q (q + 1) k b N.card hW loss P ds j ≤
      ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    refine sum_le_sum fun j hj => ?_
    calc (L j).card * gNested q (q + 1) k b N.card hW loss P ds j
        = ∑ _z ∈ L j, gNested q (q + 1) k b N.card hW loss P ds j := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ L j, ((W.filter (fun x => RelV D V a z x)).card +
            (W.filter (fun x => RelV D V b z x)).card) := by
          refine sum_le_sum fun z hz => ?_
          unfold gNested
          have ha_ell := houtW_ell a ha1 haq j hj z hz
          have ha_del := deltaMaxNested_le_of_all fun d hd => (houtW_delta a ha1 haq d hd).1 j hj z hz
          have hb_ell := houtW_ell b hb1 hbq j hj z hz
          have hb_del := deltaMaxNested_le_of_all fun d hd => (houtW_delta b hb1 hbq d hd).1 j hj z hz
          dsimp only [a] at ha_ell ha_del
          exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  have hS₀_lower : hW * sNested q (q + 1) b N.card hW loss ds ≤
      ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card) := by
    calc hW * sNested q (q + 1) b N.card hW loss ds
        = ∑ _w ∈ S₀, sNested q (q + 1) b N.card hW loss ds := by rw [sum_const, smul_eq_mul, hS₀card]
      _ ≤ ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
            (W.filter (fun x => RelV D V b w x)).card) := by
          refine sum_le_sum fun w hw => ?_
          unfold sNested
          have ha_s := sReachNested_le_of_all fun d hd => (houtW_delta a ha1 haq d hd).2 w hw
          have hb_s := sReachNested_le_of_all fun d hd => (houtW_delta b hb1 hbq d hd).2 w hw
          dsimp only [a] at ha_s
          exact Nat.add_le_add ha_s hb_s
  rw [← hWcard]
  exact (Nat.add_le_add hU_lower hS₀_lower).trans (hsum_split ▸ hsum_upper)

end LeanCH.Subdiagonal
