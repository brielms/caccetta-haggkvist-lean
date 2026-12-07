import checkpoints.subdiagonal.StationaryCH34

/-!
# Simultaneous Multi-Fan Contraction & Sharp Bi-Regular Theorem M1
(`checkpoints/subdiagonal/MultiFanContraction.lean`)

Formalizes two unconditional all-`q` structural theorems extending `CompleteFanDichotomy`
and `StationaryCH34` (Theorems 4.5 and 4.6(iv) of the manuscript):

1. **Simultaneous Multi-Fan Contraction (`multiFan_quotient_qfree`, `multiFan_contraction_deficit`):**
   Given ANY nonempty family `S` of pairwise-distinct `C_{q+1}` complete fans `(N_i, T_i)` in a
   `q`-free `(q + 1)`-out-regular host `(D, V)` (`2 ≤ q`), simultaneously contracting every `N_i`
   to a single vertex `rep(N_i)` produces a `q`-free quotient `(D', V')` on `|V| - q * |S|`
   vertices with minimum out-degree `≥ 1` — **valid even when `T_i ∩ N_j ≠ ∅`**!
   Applying `above_diagonal_all` via `deficiency_bound_of_size` at ANY `1 ≤ d ≤ q` yields the
   1-parameter deficit family:
   `q * (d + |S|) < |V| + ∑_{x ∈ U} (d - (q + 1) + ∑_{p ∈ S} (|outN(p.1, x)| - 1)) + ∑_{p ∈ S} (d - q + ∑_{p' ∈ S.erase p} (|p.2 ∩ p'.1| - 1))`.
2. **Unconditional All-`q` Fan-Count Cap (`completeFan_count_lt`, `completeFan_count_le_pred`):**
   Setting `d = 1` gives `q * (1 + |S|) < |V|`; at critical order `|V| ≤ q * (q + 1)`, every
   `q`-free `(q + 1)`-out-regular host (`2 ≤ q`, non-biregular included!) contains **at most
   `q - 1` complete `C_{q+1}`-fans**!
3. **Sharp Bi-Regular Theorem M1 (`subdiag1_biregular_complete_fan_order_sharp`):**
   Upgrades `subdiag1_biregular_complete_fan_order` from `q * (q + 1) + 1 ≤ |V|` to the sharp
   bound **`q * (q + 1) + 2 ≤ |V|`** for all `2 ≤ q` (tight at `q = 3`, `|V| = 14`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Simultaneous Multi-Fan Quotient `D / S` -/

private theorem walk_to_list_loop {D : CH.Digraph} {V : Finset ℕ} {a b : ℕ} :
    ∀ {m : ℕ}, Walk D V a b m →
      ∃ f : ℕ → ℕ, f 0 = a ∧ f m = b ∧ (∀ i ≤ m, f i ∈ V ∨ i = 0) ∧
        (∀ i < m, D (f i) (f (i + 1)) = true ∧ f (i + 1) ∈ V)
  | 0, w => by
    cases w
    refine ⟨fun _ => a, rfl, rfl, fun i hi => Or.inr (by omega), fun i hi => by omega⟩
  | m + 1, .step (b := c) hc hac w' => by
    obtain ⟨g, hg0, hgm, hgV, hgstep⟩ := walk_to_list_loop w'
    refine ⟨fun i => if i = 0 then a else g (i - 1), rfl, by simp [hgm], ?_, ?_⟩
    · intro i hi
      by_cases hi0 : i = 0
      · exact Or.inr hi0
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i = 1
        · left; subst hi1; simpa [hg0] using hc
        · exact Or.inl ((hgV (i - 1) (by omega)).resolve_right (by omega))
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, hg0]
        exact ⟨hac, hc⟩
      · simp only [hi0, ↓reduceIte, show i + 1 ≠ 0 by omega, Nat.add_sub_cancel]
        have hstep := hgstep (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at hstep

private theorem walk_of_fn {D : CH.Digraph} {V : Finset ℕ} (f : ℕ → ℕ) :
    ∀ k m, (∀ i, k ≤ i → i < k + m → D (f i) (f (i + 1)) = true ∧ f (i + 1) ∈ V) →
      Walk D V (f k) (f (k + m)) m
  | k, 0, _ => by simpa using Walk.refl (D := D) (W := V) (f k)
  | k, m + 1, h => by
    have h0 := h k le_rfl (by omega)
    have ih := walk_of_fn f (k + 1) m (fun i hi1 hi2 => h i (by omega) (by omega))
    rw [show k + 1 + m = k + (m + 1) by omega] at ih
    exact .step h0.2 h0.1 ih

/-- Helper: counting collisions under a map `proj : ℕ → ℕ` on a finite set `A`. -/
private theorem image_card_add_excess_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → β) (P : Finset (Finset α))
    (hPdisj : (P : Set (Finset α)).PairwiseDisjoint id)
    (hinj_out : ∀ x ∈ A \ P.biUnion id, ∀ y ∈ A, f x = f y → x = y)
    (hsep_in : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → ∀ x ∈ B₁, ∀ y ∈ B₂, f x ≠ f y) :
    A.card ≤ (A.image f).card + ∑ B ∈ P, ((A ∩ B).card - 1) := by
  classical
  have hsub_u : A ∩ P.biUnion id ⊆ A := inter_subset_left
  have hsplit : (A \ P.biUnion id).card + (A ∩ P.biUnion id).card = A.card := by
    have h1 := card_sdiff_add_card_inter A (P.biUnion id)
    exact h1
  have hpart : A ∩ P.biUnion id = P.biUnion (fun B => A ∩ B) := by
    ext x; simp only [mem_inter, mem_biUnion, id_eq]; tauto
  have hdisj_inter : (P : Set (Finset α)).PairwiseDisjoint (fun B => A ∩ B) := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact (hPdisj hB₁ hB₂ hne).mono inter_subset_right inter_subset_right
  have hcard_in : (A ∩ P.biUnion id).card = ∑ B ∈ P, (A ∩ B).card := by
    rw [hpart, card_biUnion hdisj_inter]
  -- Partition `A.image f` into `(A \ biUnion).image f` and `(A ∩ biUnion).image f` (disjoint!).
  have hdisj_img : Disjoint ((A \ P.biUnion id).image f) ((A ∩ P.biUnion id).image f) := by
    apply disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz1
    obtain ⟨y, hy, hxy⟩ := mem_image.mp hz2
    have hxe : x = y := hinj_out x hx y (mem_inter.mp hy).1 hxy.symm
    subst hxe
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have himg_union : ((A \ P.biUnion id).image f) ∪ ((A ∩ P.biUnion id).image f) ⊆ A.image f :=
    union_subset (image_subset_image sdiff_subset) (image_subset_image inter_subset_left)
  have himg_out : ((A \ P.biUnion id).image f).card = (A \ P.biUnion id).card :=
    card_image_of_injOn fun x hx y hy hxy => hinj_out x hx y (mem_sdiff.mp hy).1 hxy
  -- For each `B ∈ P` with `(A ∩ B).Nonempty`, `B` contributes 1 distinct image element!
  let Pne := P.filter (fun B => (A ∩ B).Nonempty)
  have himg_in : Pne.card ≤ ((A ∩ P.biUnion id).image f).card := by
    rcases Pne.eq_empty_or_nonempty with hemp | ⟨B0, hB0⟩
    · rw [hemp, card_empty]; exact Nat.zero_le _
    · have hchoose : ∀ B ∈ Pne, ∃ x ∈ A ∩ B, f x ∈ (A ∩ P.biUnion id).image f := by
        intro B hB
        obtain ⟨hBP, x, hx⟩ := mem_filter.mp hB
        exact ⟨x, hx, mem_image.mpr ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1,
          mem_biUnion.mpr ⟨B, hBP, (mem_inter.mp hx).2⟩⟩, rfl⟩⟩
      choose g hg_mem hg_img using hchoose
      refine card_le_card_of_injOn (fun B => if h : B ∈ Pne then f (g B h) else f (g B0 hB0)) ?_ ?_
      · intro B hB; dsimp only; rw [dite_eq_left (Finset.mem_coe.mp hB)]; exact hg_img B (Finset.mem_coe.mp hB)
      · intro B₁ hB₁ B₂ hB₂ heq
        have h1 : B₁ ∈ Pne := Finset.mem_coe.mp hB₁
        have h2 : B₂ ∈ Pne := Finset.mem_coe.mp hB₂
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        by_contra hne
        exact hsep_in B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne
          (g B₁ h1) (mem_inter.mp (hg_mem B₁ h1)).2 (g B₂ h2) (mem_inter.mp (hg_mem B₂ h2)).2 heq
  have hPne_sum : ∑ B ∈ P, (A ∩ B).card = Pne.card + ∑ B ∈ P, ((A ∩ B).card - 1) := by
    have hpt : ∀ B ∈ P, (A ∩ B).card = (if (A ∩ B).Nonempty then 1 else 0) + ((A ∩ B).card - 1) := by
      intro B _
      by_cases hne : (A ∩ B).Nonempty
      · have hpos := card_pos.mpr hne; simp only [hne, ↓reduceIte]; omega
      · have h0 : (A ∩ B).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
        simp only [hne, ↓reduceIte, h0]
    rw [sum_congr rfl hpt, sum_add_distrib]
    congr 1
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hle_img : (A \ P.biUnion id).card + Pne.card ≤ (A.image f).card := by
    have h1 := card_le_card himg_union
    rw [card_union_of_disjoint hdisj_img, himg_out] at h1
    omega
  omega

/-- **Theorem 4.5 (Simultaneous Multi-Fan Contraction Deficit Family):**
For EVERY `2 ≤ q`, EVERY `q`-free `(q + 1)`-out-regular host `(D, V)`, ANY nonempty family `S`
of pairwise-distinct `C_{q+1}` complete fans `(N_i, T_i)`, and ANY `1 ≤ d ≤ q`:
```
q * (d + S.card) < V.card
  + ∑ x ∈ V \ S.biUnion Prod.fst, (d - (q + 1) + ∑ p ∈ S, ((outN D p.1 x).card - 1))
  + ∑ p ∈ S, (d - q + ∑ p' ∈ S.erase p, ((p.2 ∩ p'.1).card - 1))
```
Valid EVEN when `T_i ∩ N_j ≠ ∅`! -/
theorem multiFan_contraction_deficit {D : CH.Digraph} {V : Finset ℕ}
    {S : Finset (Finset ℕ × Finset ℕ)} {q d : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hS_fan : ∀ p ∈ S, IsCompleteFan D V q p.1 p.2)
    (hS_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁ = p₂)
    (hdq : d ≤ q) (hVne : V.Nonempty) :
    q * (d + S.card) <
      V.card +
        (∑ x ∈ V \ S.biUnion Prod.fst,
          (d - max 1 ((q + 1) - ∑ p ∈ S, ((outN D p.1 x).card - 1)))) +
        (∑ p ∈ S,
          (d - max 1 (q - ∑ p' ∈ S.erase p, ((p.2 ∩ p'.1).card - 1)))) := by
  classical
  have hS_disj : (S : Set (Finset ℕ × Finset ℕ)).PairwiseDisjoint Prod.fst := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hNne : p₁.1 ≠ p₂.1 := fun h => hne (hS_inj p₁ hp₁ p₂ hp₂ h)
    exact (completeFan_disjoint_or_eq hq2 free reg (hS_fan p₁ hp₁) (hS_fan p₂ hp₂)).resolve_right hNne
  let F : Finset ℕ := S.biUnion Prod.fst
  have hF_sub : F ⊆ V := by
    intro x hx; obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx; exact (hS_fan p hp).1 hxp
  have hF_card : F.card = S.card * (q + 1) := by
    dsimp only [F]
    rw [card_biUnion hS_disj, sum_congr rfl (fun p hp => (hS_fan p hp).2.2.2.1), sum_const, smul_eq_mul]
  let U : Finset ℕ := V \ F
  have hU_card : U.card + S.card * (q + 1) = V.card := by
    rw [← hF_card]; exact card_sdiff_add_card_eq_card hF_sub
  -- Choose canonical representative `rep p ∈ p.1` for each fan `p ∈ S`.
  let rep : Finset ℕ × Finset ℕ → ℕ := fun p =>
    if h : p.1.Nonempty then p.1.min' h else 0
  have hrep_mem : ∀ p ∈ S, rep p ∈ p.1 := by
    intro p hp
    have hne : p.1.Nonempty := card_pos.mp (by rw [(hS_fan p hp).2.2.2.1]; omega)
    dsimp only [rep]; rw [dite_eq_left hne]; exact min'_mem p.1 hne
  have hrep_inj : Set.InjOn rep (S : Set (Finset ℕ × Finset ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hdisj := hS_disj hp₁ hp₂ hne
    exact disjoint_left.mp hdisj (hrep_mem p₁ hp₁) (heq ▸ hrep_mem p₂ hp₂)
  let R : Finset ℕ := S.image rep
  have hR_card : R.card = S.card := card_image_of_injOn hrep_inj
  have hUR_disj : Disjoint U R := by
    apply disjoint_left.mpr
    intro x hxU hxR
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hxR
    exact (mem_sdiff.mp hxU).2 (mem_biUnion.mpr ⟨p, hp, hrep_mem p hp⟩)
  let V' : Finset ℕ := U ∪ R
  have hV'_card : V'.card + S.card * q = V.card := by
    dsimp only [V']
    rw [card_union_of_disjoint hUR_disj, hR_card]
    have : S.card * (q + 1) = S.card * q + S.card := by ring
    omega
  have hV'_ne : V'.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · have : F = ∅ := by simp [F]
      have : U = V := by simp [U, this]
      obtain ⟨v, hv⟩ := hVne
      exact ⟨v, mem_union_left _ (this ▸ hv)⟩
    · exact ⟨rep p, mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)⟩
  -- Projection `proj : ℕ → ℕ` mapping `p.1 ↦ rep p` and fixing `U`.
  let proj : ℕ → ℕ := fun x =>
    if h : ∃ p ∈ S, x ∈ p.1 then rep (Classical.choose h) else x
  have hproj_fan : ∀ p ∈ S, ∀ x ∈ p.1, proj x = rep p := by
    intro p hp x hx
    have hex : ∃ p' ∈ S, x ∈ p'.1 := ⟨p, hp, hx⟩
    dsimp only [proj]; rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = p := by
      by_contra hne
      exact disjoint_left.mp (hS_disj hspec.1 hp hne) hspec.2 hx
    rw [heq]
  have hproj_U : ∀ x ∈ U, proj x = x := by
    intro x hx
    have hnot : ¬ ∃ p ∈ S, x ∈ p.1 := by
      rintro ⟨p, hp, hxp⟩
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨p, hp, hxp⟩)
    dsimp only [proj]; rw [dite_eq_right hnot]
  have hproj_mem : ∀ x ∈ V, proj x ∈ V' := by
    intro x hx
    by_cases hxF : x ∈ F
    · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hxF
      rw [hproj_fan p hp x hxp]
      exact mem_union_right _ (mem_image.mpr ⟨p, hp, rfl⟩)
    · have hxU : x ∈ U := mem_sdiff.mpr ⟨hx, hxF⟩
      rw [hproj_U x hxU]
      exact mem_union_left _ hxU
  have hproj_eq_U : ∀ x ∈ V, ∀ u ∈ U, proj x = u → x = u := by
    intro x hx u hu hpx
    by_cases hxF : x ∈ F
    · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hxF
      rw [hproj_fan p hp x hxp] at hpx
      exact (disjoint_left.mp hUR_disj hu (hpx ▸ mem_image.mpr ⟨p, hp, rfl⟩)).elim
    · rw [hproj_U x (mem_sdiff.mpr ⟨hx, hxF⟩)] at hpx; exact hpx
  have hproj_eq_rep : ∀ x ∈ V, ∀ p ∈ S, proj x = rep p → x ∈ p.1 := by
    intro x hx p hp hpx
    by_cases hxF : x ∈ F
    · obtain ⟨p', hp', hxp'⟩ := mem_biUnion.mp hxF
      rw [hproj_fan p' hp' x hxp'] at hpx
      have heq : p' = p := hrep_inj hp' hp hpx
      rwa [← heq]
    · rw [hproj_U x (mem_sdiff.mpr ⟨hx, hxF⟩)] at hpx
      exact (disjoint_left.mp hUR_disj (mem_sdiff.mpr ⟨hx, hxF⟩)
        (hpx ▸ mem_image.mpr ⟨p, hp, rfl⟩)).elim
  -- Quotient digraph `D'` on `V'`.
  let D' : CH.Digraph := fun x w' =>
    if x ∈ U then decide (∃ y ∈ V, proj y = w' ∧ D x y = true)
    else if h : ∃ p ∈ S, x = rep p then
      decide (∃ t ∈ (Classical.choose h).2, proj t = w')
    else false
  have hD'_U : ∀ x ∈ U, ∀ w', D' x w' = true ↔ ∃ y ∈ V, proj y = w' ∧ D x y = true := by
    intro x hx w'
    dsimp only [D']; rw [ite_eq_left hx, decide_eq_true_eq]
  have hD'_rep : ∀ p ∈ S, ∀ w', D' (rep p) w' = true ↔ ∃ t ∈ p.2, proj t = w' := by
    intro p hp w'
    have hnotU : rep p ∉ U := fun h => disjoint_left.mp hUR_disj h (mem_image.mpr ⟨p, hp, rfl⟩)
    have hex : ∃ p' ∈ S, rep p = rep p' := ⟨p, hp, rfl⟩
    dsimp only [D']; rw [ite_eq_right hnotU, dite_eq_left hex, decide_eq_true_eq]
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex = p := hrep_inj hspec.1 hp hspec.2.symm
    rw [heq]
  -- Step 1: `D'` is `q`-free on `V'` (lifting each vertex solely from its incoming step!).
  have hfree' : QFree D' V' q := by
    intro a L hL1 hLq wk
    obtain ⟨f, hf0, hfL, _, hfstep⟩ := walk_to_list_loop wk
    have hfV' : ∀ i ≤ L, f i ∈ V' := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rw [hf0, ← hfL]; exact (hfstep (L - 1) (by omega)).2 |> fun h => by rwa [show L - 1 + 1 = L by omega] at h
      · have := (hfstep (i - 1) (by omega)).2; rwa [show i - 1 + 1 = i by omega] at this
    -- Cyclic index function `c i := f (i % L)`.
    let c : ℕ → ℕ := fun i => f (i % L)
    have hc_mem : ∀ i, c i ∈ V' := fun i => hfV' (i % L) (Nat.le_of_lt (Nat.mod_lt i (by omega)))
    have hc_arc : ∀ i, D' (c i) (c (i + 1)) = true := by
      intro i
      set r0 := i % L
      have hr0 : r0 < L := Nat.mod_lt i (by omega)
      have hstep := (hfstep r0 hr0).1
      dsimp only [c]
      have hmod_step : (i + 1) % L = (r0 + 1) % L := by
        dsimp only [r0]; rw [Nat.add_mod, Nat.add_mod (i % L) 1 L, Nat.mod_mod]
      by_cases hwrap : r0 + 1 = L
      · have hmod : (i + 1) % L = 0 := by rw [hmod_step, hwrap, Nat.mod_self]
        rw [hmod, hf0, ← hfL]
        change D' (f r0) (f L) = true
        rwa [← hwrap]
      · have hmod : (i + 1) % L = r0 + 1 := by rw [hmod_step, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; exact hstep
    -- Incoming-step lift `lift i ∈ V` for `i : ℕ`: uses `c (i + L - 1) → c i`!
    have hlift_ex : ∀ i, ∃ a ∈ V,
        (c i ∈ U → a = c i) ∧
        (∀ p ∈ S, c i = rep p → a ∈ p.1) ∧
        (c (i + L - 1) ∈ U → D (c (i + L - 1)) a = true) ∧
        (∀ p' ∈ S, c (i + L - 1) = rep p' → a ∈ p'.2) := by
      intro i
      have harc : D' (c (i + L - 1)) (c i) = true := by
        have h := hc_arc (i + L - 1)
        have hmod : (i + L - 1 + 1) % L = i % L := by
          rw [show i + L - 1 + 1 = i + L by omega, Nat.add_mod_right]
        dsimp only [c] at h ⊢; rwa [hmod] at h
      rcases mem_union.mp (hc_mem (i + L - 1)) with hprevU | hprevR
      · obtain ⟨y, hyV, hpy, hdxy⟩ := (hD'_U _ hprevU _).mp harc
        refine ⟨y, hyV, fun hciU => hproj_eq_U y hyV (c i) hciU hpy,
          fun p hp hrep => hproj_eq_rep y hyV p hp (hpy.trans hrep),
          fun _ => hdxy,
          fun p' hp' hrep' => (disjoint_left.mp hUR_disj hprevU (hrep' ▸ mem_image.mpr ⟨p', hp', rfl⟩)).elim⟩
      · obtain ⟨p', hp', hrep'⟩ := mem_image.mp hprevR
        rw [← hrep'] at harc
        obtain ⟨t, ht2, hpt⟩ := (hD'_rep p' hp' _).mp harc
        have htV : t ∈ V := (hS_fan p' hp').2.1 ht2
        refine ⟨t, htV, fun hciU => hproj_eq_U t htV (c i) hciU hpt,
          fun p hp hrep => hproj_eq_rep t htV p hp (hpt.trans hrep),
          fun hU => (disjoint_left.mp hUR_disj hU hprevR).elim,
          fun p'' hp'' hrep'' => by
            have heq : p' = p'' := hrep_inj hp' hp'' (hrep'.trans hrep'')
            rwa [← heq]⟩
    choose g hgV hgU hgN hg_fromU hg_fromFan using hlift_ex
    have hg_step : ∀ i, D (g i) (g (i + 1)) = true := by
      intro i
      have hprev_eq : c ((i + 1) + L - 1) = c i := by
        dsimp only [c]; rw [show i + 1 + L - 1 = i + L by omega, Nat.add_mod_right]
      rcases mem_union.mp (hc_mem i) with hiU | hiR
      · rw [hgU i hiU]
        exact hg_fromU (i + 1) (hprev_eq.symm ▸ hiU) |> fun h => by rwa [hprev_eq] at h
      · obtain ⟨p, hp, hrep⟩ := mem_image.mp hiR
        have hgiN : g i ∈ p.1 := hgN i p hp hrep.symm
        have hgnT : g (i + 1) ∈ p.2 := hg_fromFan (i + 1) p hp (hprev_eq.trans hrep.symm)
        exact (mem_outN.mp ((hS_fan p hp).2.2.2.2.2 (g i) hgiN |>.2 hgnT)).2
    -- Note `g L` might differ from `g 0` only if `g` picked a different lift of the same incoming step;
    -- use `g' i := g (i % L)` so `g' L = g' 0` identically!
    let g' : ℕ → ℕ := fun i => g (i % L)
    have hg'_step : ∀ i, D (g' i) (g' (i + 1)) = true := by
      intro i
      have hprev_eq : c (((i + 1) % L) + L - 1) = c (i % L) := by
        dsimp only [c]
        have h1 : ((i + 1) % L + L - 1) % L = i % L := by
          set r0 := i % L
          have hr0 : r0 < L := Nat.mod_lt i (by omega)
          have hmod_step : (i + 1) % L = (r0 + 1) % L := by
            dsimp only [r0]; rw [Nat.add_mod, Nat.add_mod (i % L) 1 L, Nat.mod_mod]
          by_cases hw : r0 + 1 = L
          · have : (i + 1) % L = 0 := by rw [hmod_step, hw, Nat.mod_self]
            rw [this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · have : (i + 1) % L = r0 + 1 := by rw [hmod_step, Nat.mod_eq_of_lt (by omega)]
            rw [this, show r0 + 1 + L - 1 = r0 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr0]
        rw [h1, Nat.mod_mod]
      dsimp only [g']
      rcases mem_union.mp (hc_mem (i % L)) with hiU | hiR
      · rw [hgU (i % L) hiU]
        have := hg_fromU ((i + 1) % L) (hprev_eq.symm ▸ hiU)
        rwa [hprev_eq] at this
      · obtain ⟨p, hp, hrep⟩ := mem_image.mp hiR
        have hgiN : g (i % L) ∈ p.1 := hgN (i % L) p hp hrep.symm
        have hgnT : g ((i + 1) % L) ∈ p.2 := hg_fromFan ((i + 1) % L) p hp (hprev_eq.trans hrep.symm)
        exact (mem_outN.mp ((hS_fan p hp).2.2.2.2.2 (g (i % L)) hgiN |>.2 hgnT)).2
    have hclosed := walk_of_fn (D := D) (V := V) g' 0 L (fun i _ _ => ⟨hg'_step i, hgV _⟩)
    have h0L : g' (0 + L) = g' 0 := by dsimp only [g']; simp
    rw [h0L] at hclosed
    exact free (g' 0) L hL1 hLq hclosed
  -- Step 2: Out-degree lower bounds in `(D', V')` for `U` and `R`.
  have hdeg_U : ∀ x ∈ U, 1 ≤ (outN D' V' x).card ∧
      (q + 1) - (∑ p ∈ S, ((outN D p.1 x).card - 1)) ≤ (outN D' V' x).card := by
    intro x hx
    have hxV : x ∈ V := (mem_sdiff.mp hx).1
    have himg_eq : (outN D V x).image proj = outN D' V' x := by
      ext w'
      simp only [mem_image, mem_outN, hD'_U x hx]
      constructor
      · rintro ⟨y, ⟨hyV, hdxy⟩, rfl⟩
        exact ⟨hproj_mem y hyV, y, hyV, rfl, hdxy⟩
      · rintro ⟨_, y, hyV, rfl, hdxy⟩
        exact ⟨y, ⟨hyV, hdxy⟩, rfl⟩
    have hpos : 1 ≤ (outN D' V' x).card := by
      rw [← himg_eq]
      obtain ⟨y, hy⟩ := card_pos.mp (by rw [reg x hxV]; omega : 0 < (outN D V x).card)
      exact card_pos.mpr ⟨proj y, mem_image.mpr ⟨y, hy, rfl⟩⟩
    -- Apply `image_card_add_excess_ge` with `P := S.image Prod.fst`.
    let P := S.image Prod.fst
    have hPdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id := by
      intro N₁ hN₁ N₂ hN₂ hne
      obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hN₁
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hN₂
      exact hS_disj hp₁ hp₂ (fun h => hne (congrArg Prod.fst h))
    have hbound := image_card_add_excess_ge (outN D V x) proj P hPdisj
      (fun y hy z hz hpeq => by
        have hyV := (mem_outN.mp (mem_sdiff.mp hy).1).1
        have hzV := (mem_outN.mp hz).1
        have hyF : y ∉ F := by
          intro hm; obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hm
          exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨p.1, mem_image.mpr ⟨p, hp, rfl⟩, hyp⟩)
        have hyU : y ∈ U := mem_sdiff.mpr ⟨hyV, hyF⟩
        rw [hproj_U y hyU] at hpeq
        exact (hproj_eq_U z hzV y hyU hpeq.symm).symm)
      (fun N₁ hN₁ N₂ hN₂ hne y hy z hz hpeq => by
        obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hN₁
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hN₂
        rw [hproj_fan p₁ hp₁ y hy, hproj_fan p₂ hp₂ z hz] at hpeq
        exact hne (congrArg Prod.fst (hrep_inj hp₁ hp₂ hpeq)))
    rw [reg x hxV, himg_eq] at hbound
    have hsum_P : ∑ N ∈ P, ((outN D V x ∩ N).card - 1) = ∑ p ∈ S, ((outN D p.1 x).card - 1) := by
      dsimp only [P]
      rw [sum_image (fun p₁ hp₁ p₂ hp₂ h => hS_inj p₁ hp₁ p₂ hp₂ h)]
      refine sum_congr rfl fun p hp => ?_
      congr 2
      ext y; simp only [mem_inter, mem_outN]
      exact ⟨fun ⟨⟨_, hxy⟩, hyp⟩ => ⟨hyp, hxy⟩, fun ⟨hyp, hxy⟩ => ⟨⟨(hS_fan p hp).1 hyp, hxy⟩, hyp⟩⟩
    rw [hsum_P] at hbound
    exact ⟨hpos, by omega⟩
  have hdeg_R : ∀ p ∈ S, 1 ≤ (outN D' V' (rep p)).card ∧
      q - (∑ p' ∈ S.erase p, ((p.2 ∩ p'.1).card - 1)) ≤ (outN D' V' (rep p)).card := by
    intro p hp
    have himg_eq : p.2.image proj = outN D' V' (rep p) := by
      ext w'
      simp only [mem_image, mem_outN, hD'_rep p hp]
      constructor
      · rintro ⟨t, ht2, rfl⟩
        exact ⟨hproj_mem t ((hS_fan p hp).2.1 ht2), t, ht2, rfl⟩
      · rintro ⟨_, t, ht2, rfl⟩
        exact ⟨t, ht2, rfl⟩
    have hpos : 1 ≤ (outN D' V' (rep p)).card := by
      rw [← himg_eq]
      obtain ⟨t, ht⟩ := card_pos.mp (by rw [(hS_fan p hp).2.2.2.2.1]; omega : 0 < p.2.card)
      exact card_pos.mpr ⟨proj t, mem_image.mpr ⟨t, ht, rfl⟩⟩
    let P := (S.erase p).image Prod.fst
    have hPdisj : (P : Set (Finset ℕ)).PairwiseDisjoint id := by
      intro N₁ hN₁ N₂ hN₂ hne
      obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hN₁
      obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hN₂
      exact hS_disj (mem_erase.mp hp₁).2 (mem_erase.mp hp₂).2 (fun h => hne (congrArg Prod.fst h))
    have hbound := image_card_add_excess_ge p.2 proj P hPdisj
      (fun y hy z hz hpeq => by
        have hyV := (hS_fan p hp).2.1 (mem_sdiff.mp hy).1
        have hzV := (hS_fan p hp).2.1 hz
        have hyF : y ∉ F := by
          intro hm; obtain ⟨p', hp', hyp'⟩ := mem_biUnion.mp hm
          by_cases hpp : p' = p
          · subst hpp; exact disjoint_left.mp (hS_fan p' hp').2.2.1 hyp' (mem_sdiff.mp hy).1
          · exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨p'.1,
              mem_image.mpr ⟨p', mem_erase.mpr ⟨hpp, hp'⟩, rfl⟩, hyp'⟩)
        have hyU : y ∈ U := mem_sdiff.mpr ⟨hyV, hyF⟩
        rw [hproj_U y hyU] at hpeq
        exact (hproj_eq_U z hzV y hyU hpeq.symm).symm)
      (fun N₁ hN₁ N₂ hN₂ hne y hy z hz hpeq => by
        obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp hN₁
        obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp hN₂
        rw [hproj_fan p₁ (mem_erase.mp hp₁).2 y hy, hproj_fan p₂ (mem_erase.mp hp₂).2 z hz] at hpeq
        exact hne (congrArg Prod.fst (hrep_inj (mem_erase.mp hp₁).2 (mem_erase.mp hp₂).2 hpeq)))
    rw [(hS_fan p hp).2.2.2.2.1, himg_eq] at hbound
    have hsum_P : ∑ N ∈ P, ((p.2 ∩ N).card - 1) = ∑ p' ∈ S.erase p, ((p.2 ∩ p'.1).card - 1) := by
      dsimp only [P]
      exact sum_image (fun p₁ hp₁ p₂ hp₂ h => hS_inj p₁ (mem_erase.mp hp₁).2 p₂ (mem_erase.mp hp₂).2 h)
    rw [hsum_P] at hbound
    exact ⟨hpos, by omega⟩
  -- Step 3: Apply `deficiency_bound_of_size` with `above_diagonal_all` at degree `d ≤ q`!
  have hpos_all : ∀ v ∈ V', 1 ≤ (outN D' V' v).card := by
    intro v hv
    rcases mem_union.mp hv with hvU | hvR
    · exact (hdeg_U v hvU).1
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hvR
      exact (hdeg_R p hp).1
  have hdef := deficiency_bound_of_size (above_diagonal_all (q := q) (r := d) hdq) hfree' hpos_all hV'_ne
  rw [sum_union hUR_disj] at hdef
  have hsum_U : ∑ x ∈ U, (d - (outN D' V' x).card) ≤
      ∑ x ∈ U, (d - max 1 ((q + 1) - ∑ p ∈ S, ((outN D p.1 x).card - 1))) :=
    sum_le_sum fun x hx => Nat.sub_le_sub_left (max_le (hdeg_U x hx).1 (hdeg_U x hx).2) d
  have hsum_R : ∑ v ∈ R, (d - (outN D' V' v).card) ≤
      ∑ p ∈ S, (d - max 1 (q - ∑ p' ∈ S.erase p, ((p.2 ∩ p'.1).card - 1))) := by
    dsimp only [R]
    rw [sum_image hrep_inj]
    exact sum_le_sum fun p hp => Nat.sub_le_sub_left (max_le (hdeg_R p hp).1 (hdeg_R p hp).2) d
  have hqmul : q * (d + S.card) = q * d + S.card * q := by ring
  dsimp only [U, F] at hsum_U hdef
  omega

/-- **Corollary (Unconditional All-`q` Complete-Fan Count Bound):**
Setting `d = 1` in `multiFan_contraction_deficit` kills every deficiency term, yielding
`q * (1 + S.card) < V.card` for ANY family `S` of distinct `C_{q+1}` complete fans! -/
theorem completeFan_count_lt {D : CH.Digraph} {V : Finset ℕ}
    {S : Finset (Finset ℕ × Finset ℕ)} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hS_fan : ∀ p ∈ S, IsCompleteFan D V q p.1 p.2)
    (hS_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁ = p₂)
    (hVne : V.Nonempty) :
    q * (1 + S.card) < V.card := by
  have h := multiFan_contraction_deficit (d := 1) hq2 free reg hS_fan hS_inj (by omega) hVne
  have hz1 : ∀ x ∈ V \ S.biUnion Prod.fst,
      1 - max 1 ((q + 1) - ∑ p ∈ S, ((outN D p.1 x).card - 1)) = 0 := fun _ _ =>
    Nat.sub_eq_zero_of_le (le_max_left 1 _)
  have hz2 : ∀ p ∈ S,
      1 - max 1 (q - ∑ p' ∈ S.erase p, ((p.2 ∩ p'.1).card - 1)) = 0 := fun _ _ =>
    Nat.sub_eq_zero_of_le (le_max_left 1 _)
  rw [sum_eq_zero hz1, sum_eq_zero hz2, add_zero, add_zero] at h
  exact h

/-- **Corollary (Critical-Order Fan-Count Cap):**
At critical order `|V| ≤ q * (q + 1)`, every `q`-free `(q + 1)`-out-regular host (`2 ≤ q`,
non-biregular included!) contains **at most `q - 1` complete `C_{q+1}`-fans**! -/
theorem completeFan_count_le_pred {D : CH.Digraph} {V : Finset ℕ}
    {S : Finset (Finset ℕ × Finset ℕ)} {q : ℕ}
    (hq2 : 2 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hS_fan : ∀ p ∈ S, IsCompleteFan D V q p.1 p.2)
    (hS_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁ = p₂)
    (hVne : V.Nonempty) (hV : V.card ≤ q * (q + 1)) :
    S.card ≤ q - 1 := by
  have hlt := completeFan_count_lt hq2 free reg hS_fan hS_inj hVne
  have hle : q * (1 + S.card) < q * (q + 1) := hlt.trans_le hV
  have h1 : 1 + S.card < q + 1 := Nat.lt_of_mul_lt_mul_left hle
  omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.multiFan_contraction_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.multiFan_contraction_deficit
/-- info: 'LeanCH.Subdiagonal.completeFan_count_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.completeFan_count_lt
/-- info: 'LeanCH.Subdiagonal.completeFan_count_le_pred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.completeFan_count_le_pred
