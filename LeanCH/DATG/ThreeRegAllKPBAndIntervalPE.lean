/-
  LeanCH/DATG/ThreeRegAllKPBAndIntervalPE.lean
  Stage `§5.21` Modular Leaf Module #2 (from Astra Closure Strike 2):
  - **Part 1 — ALL-`k` 3-Regular `QFree(k)` Unweighted `PB(k)` (`Astra #2 §5`):**
    Pure submodularity + shortest cycle in exterior (zero linear algebra!).
    `threeRegular_qfreeK_exterior_bound`,
    `threeRegular_qfreeK_exists_kOutBall_ge_threeK`, and
    `threeRegular_qfreeK_unweighted_pbK`.
  - **Part 2 — Strong-Quadratic Sion `PE` (`StrongQuadSionPE`) on ALL Finite
    Interval Orders (incl. ALL Ferrers `F_m`) & ALL Weighted Crowns (`Astra #2 §2.2–2.4`):**
    `strongQuadSionPE_of_incomp_row_criterion`,
    `IsIntervalOrder`, `strongQuadSionPE_intervalOrder`,
    `ferrersPoset`, `ferrersPoset_isIntervalOrder`, `strongQuadSionPE_ferrers`,
    `ferrersPoset_full_PE`,
    `crownPoset`, `strongQuadSionPE_crown`, and `crownPoset_full_PE`.
  - **Part 3 — Two-Ball-Preserving Arc-Deletion `PE` Transfer (`Astra #2 §3.1`) &
    Cycle-Power Tight-Vertex `PKER` Isolation (`Astra #2 §1.1`):**
    `twoBall_preserving_arcDeletion_pe`,
    `twoBall_preserving_strict_arcDeletion_no_nonneg_row`, and
    `cyclePower_tightVertex_pker_regular`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.IrregularPKERAndStrongPE

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.21B. All-`k` 3-Regular `QFree(k)` `PB(k)`, Strong-Quadratic Sion `PE`
            on All Interval Orders / Ferrers / Weighted Crowns, Two-Ball-
            Preserving Arc-Deletion `PE`, and Cycle-Power `PKER` Isolation
    ========================================================================== -/

/-! ### Part 1 — All-`k` 3-Regular `QFree(k)` Unweighted `PB(k)` (`Astra #2 §5`) -/

private def s23_outClos {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.biUnion D.outNbrs

private def s23_outBdry {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion D.outNbrs \ S

private lemma s23_outClos_eq {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    S ∪ s23_outBdry D S = s23_outClos D S := by
  ext w; simp only [s23_outBdry, s23_outClos, Finset.mem_union, Finset.mem_sdiff]; tauto

private lemma s23_outClos_mono {n : ℕ} (D : OrientedDigraph n) {X Y : Finset (Fin n)} (hXY : X ⊆ Y) :
    s23_outClos D X ⊆ s23_outClos D Y := fun w hw => by
  rcases Finset.mem_union.mp hw with h1 | h2
  · exact Finset.mem_union_left _ (hXY h1)
  · obtain ⟨u, hu, huw⟩ := Finset.mem_biUnion.mp h2
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hXY hu, huw⟩)

private lemma s23_outBdry_submod {n : ℕ} (D : OrientedDigraph n) (X Y : Finset (Fin n)) :
    (s23_outBdry D (X ∪ Y)).card + (s23_outBdry D (X ∩ Y)).card ≤
      (s23_outBdry D X).card + (s23_outBdry D Y).card := by
  have hb : ∀ S : Finset (Fin n), (s23_outBdry D S).card + S.card = (s23_outClos D S).card := fun S => by
    rw [← s23_outClos_eq, add_comm]
    exact (Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Subset.rfl)).symm
  have hU : s23_outClos D (X ∪ Y) = s23_outClos D X ∪ s23_outClos D Y := by
    ext w; simp only [s23_outClos, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ((hx | hy) | ⟨a, hx | hy, haw⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl hy)
      · exact Or.inl (Or.inr ⟨a, hx, haw⟩)
      · exact Or.inr (Or.inr ⟨a, hy, haw⟩)
    · rintro ((hx | ⟨a, hx, haw⟩) | (hy | ⟨a, hy, haw⟩))
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨a, Or.inl hx, haw⟩
      · exact Or.inl (Or.inr hy)
      · exact Or.inr ⟨a, Or.inr hy, haw⟩
  have hI : s23_outClos D (X ∩ Y) ⊆ s23_outClos D X ∩ s23_outClos D Y := fun w hw => by
    simp only [s23_outClos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hw ⊢
    rcases hw with ⟨hx, hy⟩ | ⟨u, ⟨hx, hy⟩, huw⟩
    · exact ⟨Or.inl hx, Or.inl hy⟩
    · exact ⟨Or.inr ⟨u, hx, huw⟩, Or.inr ⟨u, hy, huw⟩⟩
  have hG1 := Finset.card_union_add_card_inter (s23_outClos D X) (s23_outClos D Y)
  have hG2 := Finset.card_le_card hI
  have hGU := congrArg Finset.card hU
  have hS := Finset.card_union_add_card_inter X Y
  have h1 := hb (X ∪ Y); have h2 := hb (X ∩ Y); have h3 := hb X; have h4 := hb Y
  omega

private lemma s23_bdry_pos_of_sc {n : ℕ} (D : OrientedDigraph n)
    (hsc : ∀ u v : Fin n, u ≠ v → ∃ t : ℕ, 1 ≤ t ∧ D.hasWalk t u v)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    1 ≤ (s23_outBdry D S).card := by
  obtain ⟨u, hu⟩ := hSne
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
    by_contra hall; push Not at hall; exact hSnu (Finset.eq_univ_iff_forall.mpr hall)
  have hne : u ≠ v := fun h => hv (h ▸ hu)
  obtain ⟨t, ht1, hw⟩ := hsc u v hne
  have hex : ∀ (s : ℕ) (a b : Fin n), a ∈ S → b ∉ S → D.hasWalk s a b →
      ∃ x ∈ S, ∃ y ∉ S, D.adj x y = true := fun s => by
    induction s with
    | zero => intro a b ha hb h; change a = b at h; exact absurd (h ▸ ha) hb
    | succ s ih =>
        intro a b ha hb ⟨z, haz, hzb⟩
        by_cases hzS : z ∈ S
        · exact ih z b hzS hb hzb
        · exact ⟨a, ha, z, hzS, haz⟩
  obtain ⟨x, hxS, y, hynS, hxy⟩ := hex t u v hu hv hw
  exact Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩, hynS⟩⟩

private lemma s23_walk_len_eq_card_mod {n k : ℕ} (hk : 0 < k) (D : OrientedDigraph n)
    (f : Fin k → Fin n)
    (hcyc : ∀ i : Fin k, D.adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩) = true) :
    ∀ (t : ℕ) (a : Fin k), D.hasWalk t (f a) (f ⟨(a.val + t) % k, Nat.mod_lt _ hk⟩) := by
  intro t; induction t with
  | zero => intro a; simp only [add_zero, Nat.mod_eq_of_lt a.isLt, Fin.eta]; rfl
  | succ t ih =>
      intro a
      have h1 : D.hasWalk 1 (f a) (f ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩) :=
        ⟨f ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩, hcyc a, rfl⟩
      have h3 := D.hasWalk_trans h1 (ih ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩)
      have hmod : ((a.val + 1) % k + t) % k = (a.val + (t + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_comm 1 t]
      rw [show 1 + t = t + 1 by omega] at h3
      convert h3 using 2; exact Fin.ext hmod.symm

private lemma s23_walk_in_set_len_mod {n k : ℕ} (hk : 0 < k) (D : OrientedDigraph n) (S : Finset (Fin n))
    (f : Fin k → Fin n) (hfS : ∀ i, f i ∈ S)
    (hcyc : ∀ i : Fin k, D.adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩) = true) :
    ∀ (t : ℕ) (a : Fin k), ∃ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ S) ∧ p 0 = f a ∧ p (Fin.last t) = f ⟨(a.val + t) % k, Nat.mod_lt _ hk⟩ ∧
      ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := fun t a => by
  refine ⟨fun r => f ⟨(a.val + r.val) % k, Nat.mod_lt _ hk⟩,
    fun r => hfS _,
    by simp [Nat.mod_eq_of_lt a.isLt],
    rfl,
    fun i => ?_⟩
  have h := hcyc ⟨(a.val + i.val) % k, Nat.mod_lt _ hk⟩
  have heq : (((a.val + i.val) % k + 1) % k) = (a.val + (i.val + 1)) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hf_eq : f ⟨((a.val + i.val) % k + 1) % k, Nat.mod_lt _ hk⟩ = f ⟨(a.val + (i.val + 1)) % k, Nat.mod_lt _ hk⟩ :=
    congrArg f (Fin.ext heq)
  simpa only [Fin.val_castSucc, Fin.val_succ] using hf_eq ▸ h

private lemma s23_mod_diff_zero_iff (k a b : ℕ) (hk : 0 < k) (ha : a < k) (hb : b < k) :
    (b + k - a) % k = 0 ↔ a = b := by
  constructor
  · intro hz; by_cases hle : a ≤ b
    · rw [show b + k - a = (b - a) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hz; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
  · rintro rfl; rw [show a + k - a = k by omega, Nat.mod_self]

private lemma s23_mod_step_eq (k a b : ℕ) (hk : 0 < k) (ha : a < k) (hb : b < k) :
    (b + (a + k - b) % k) % k = a := by
  by_cases hle : b ≤ a
  · rw [show a + k - b = (a - b) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a - b < k by omega), show b + (a - b) = a by omega, Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (show a + k - b < k by omega),
      show b + (a + k - b) = a + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma s23_mod_diff_eq_iff (k a b r : ℕ) (hk : 0 < k) (ha : a < k) (hb : b < k) (hr : r < k) :
    (b + k - a) % k = r ↔ b = (a + r) % k := by
  constructor
  · intro h; have hs := s23_mod_step_eq k b a hk hb ha; rw [h] at hs; exact hs.symm
  · rintro rfl
    by_cases hlt : a + r < k
    · rw [Nat.mod_eq_of_lt hlt, show a + r + k - a = r + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hr]
    · rw [show a + r = (a + r - k) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show a + r - k < k by omega),
        show a + r - k + k - a = r by omega, Nat.mod_eq_of_lt hr]

private lemma s23_shortest_cycle_in_set {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (hS : S.Nonempty) (hdeg : ∀ v ∈ S, ∃ w ∈ S, D.adj v w = true) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (_ : k ≤ S.card) (f : Fin k → Fin n),
      Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      (∀ i : Fin k, D.adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = true) ∧
      (∀ t : ℕ, 1 ≤ t → t < k → ¬∃ p : Fin (t + 1) → Fin n,
        (∀ i, p i ∈ S) ∧ p 0 = p (Fin.last t) ∧
        ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) := by
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ p : Fin (k + 1) → Fin n,
    (∀ i, p i ∈ S) ∧ p 0 = p (Fin.last k) ∧ ∀ i : Fin k, D.adj (p i.castSucc) (p i.succ) = true
  have hex : ∃ k, P k := by
    obtain ⟨v0, hv0⟩ := hS
    have hwalk : ∀ t : ℕ, ∃ p : Fin (t + 1) → Fin n,
        (∀ i, p i ∈ S) ∧ ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := fun t => by
      induction t with
      | zero => exact ⟨fun _ => v0, fun _ => hv0, fun i => Fin.elim0 i⟩
      | succ t ih =>
          obtain ⟨p, hpS, hpA⟩ := ih
          obtain ⟨w, hwS, hpw⟩ := hdeg (p (Fin.last t)) (hpS _)
          exact ⟨Fin.snoc p w,
            fun i => Fin.lastCases (by simpa using hwS) (fun j => by simpa using hpS j) i,
            fun i => Fin.lastCases (by
              rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last, Fin.snoc_castSucc]; exact hpw)
              (fun j => by rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hpA j) i⟩
    obtain ⟨p, hpS, hpA⟩ := hwalk S.card
    have hni : ¬Function.Injective p := fun hi => by
      have hc := Fintype.card_le_of_injective (fun i : Fin (S.card + 1) => (⟨p i, hpS i⟩ : S))
        (fun a b h => hi (congrArg Subtype.val h))
      simp [Fintype.card_fin] at hc
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨i, j, hpij, hij⟩ := hni
    have hsub : ∀ (a b : ℕ) (hba : a < b) (hb : b ≤ S.card), p ⟨a, by omega⟩ = p ⟨b, by omega⟩ → P (b - a) :=
      fun a b hba hb heq => ⟨by omega, fun r => p ⟨a + r.val, by omega⟩, fun r => hpS _,
        heq.trans (congrArg p (Fin.ext (by dsimp; omega))), fun r => hpA ⟨a + r.val, by omega⟩⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.val - i.val, hsub i.val j.val hlt (by omega) hpij⟩
    · exact ⟨i.val - j.val, hsub j.val i.val hgt (by omega) hpij.symm⟩
  let k := Nat.find hex
  obtain ⟨hk1, p, hpS, hp_end, hpA⟩ := Nat.find_spec hex
  have hmin : ∀ t : ℕ, 1 ≤ t → t < k → ¬∃ q : Fin (t + 1) → Fin n,
      (∀ i, q i ∈ S) ∧ q 0 = q (Fin.last t) ∧ ∀ i : Fin t, D.adj (q i.castSucc) (q i.succ) = true :=
    fun t ht1 htk ⟨q, hqS, hqend, hqA⟩ => Nat.find_min hex htk ⟨ht1, q, hqS, hqend, hqA⟩
  have hfinj : Function.Injective (fun i : Fin k => p i.castSucc) := fun i j heq => by
    by_contra hne
    have hcut : ∀ (a b : ℕ) (hba : a < b) (hb : b < k), p ⟨a, by omega⟩ ≠ p ⟨b, by omega⟩ :=
      fun a b hba hb he => hmin (b - a) (by omega) (by omega)
        ⟨fun r => p ⟨a + r.val, by omega⟩, fun r => hpS _,
         he.trans (congrArg p (Fin.ext (by dsimp; omega))), fun r => hpA ⟨a + r.val, by omega⟩⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hcut i.val j.val hlt j.isLt heq
    · exact hcut j.val i.val hgt i.isLt heq.symm
  have hk_le : k ≤ S.card := by
    have hc := Fintype.card_le_of_injective (fun i : Fin k => (⟨p i.castSucc, hpS i.castSucc⟩ : S))
      (fun a b h => hfinj (congrArg Subtype.val h))
    simpa [Fintype.card_fin] using hc
  refine ⟨k, hk1, hk_le, fun i => p i.castSucc, hfinj, fun i => hpS i.castSucc, fun i => ?_, hmin⟩
  by_cases hlast : i.val + 1 = k
  · have hm : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
    have h1 := hpA i
    rw [show i.succ = Fin.last k from Fin.ext (by simp [hlast]), ← hp_end] at h1
    have h0 : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc = 0 := Fin.ext (by simp [hm])
    dsimp only; rwa [h0]
  · have hm : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 := hpA i
    have hs : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc = i.succ := Fin.ext (by simp [hm])
    dsimp only; rwa [hs]

private lemma s23_terminal_scc {n : ℕ} (D : OrientedDigraph n) (M : Finset (Fin n)) (hM : M.Nonempty) :
    ∃ C ⊆ M, C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ M, D.adj u v = true → v ∈ C) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∃ p : List (Fin n),
        p.head? = some u ∧ p.getLast? = some v ∧ (∀ x ∈ p, x ∈ C) ∧
        ∀ i : Fin (p.length - 1), D.adj (p[i.val]) (p[i.val + 1]) = true) := by
  let reachM : Fin n → Fin n → Prop := fun u v =>
    u ∈ M ∧ v ∈ M ∧ ∃ t : ℕ, ∃ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ M) ∧ p 0 = u ∧ p (Fin.last t) = v ∧
      ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true
  have hr_refl : ∀ u ∈ M, reachM u u := fun u hu =>
    ⟨hu, hu, 0, fun _ => u, fun _ => hu, rfl, rfl, fun i => Fin.elim0 i⟩
  have hr_trans : ∀ {u v w}, reachM u v → reachM v w → reachM u w := by
    rintro u v w ⟨hu, _, t1, p1, hp1M, hp10, hp1e, hp1A⟩ ⟨_, hw, t2, p2, hp2M, hp20, hp2e, hp2A⟩
    let p : Fin (t1 + t2 + 1) → Fin n := fun i =>
      if h : i.val ≤ t1 then p1 ⟨i.val, by omega⟩ else p2 ⟨i.val - t1, by omega⟩
    refine ⟨hu, hw, t1 + t2, p, fun i => by dsimp only [p]; split_ifs <;> [exact hp1M _; exact hp2M _],
      by simp [p, hp10],
      by dsimp only [p]; by_cases h0 : t2 = 0
         · subst h0; rw [dite_eq_left (by simp only [Fin.val_last]; omega)]
           exact (congrArg p1 (Fin.ext (by simp only [Fin.val_last]; omega) : (⟨(Fin.last (t1 + 0)).val, _⟩ : Fin (t1 + 1)) = Fin.last t1)).trans
             (hp1e.trans (hp20.symm.trans ((congrArg p2 (Fin.ext rfl : (0 : Fin 1) = Fin.last 0)).trans hp2e)))
         · rw [dite_eq_right (by dsimp; omega)]; convert hp2e using 2; exact Fin.ext (by dsimp; omega),
      fun i => by
        dsimp only [p]
        have hi_lt : i.val < t1 + t2 := i.isLt
        by_cases h1 : i.val < t1
        · rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
              dite_eq_left (by simp only [Fin.val_succ]; omega)]
          exact hp1A ⟨i.val, h1⟩
        · by_cases he : i.val = t1
          · rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
                dite_eq_right (by simp only [Fin.val_succ]; omega)]
            have ha : p1 ⟨i.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ = v :=
              (congrArg p1 (Fin.ext (by simp only [Fin.val_castSucc]; exact he))).trans hp1e
            have hb : p2 ⟨i.succ.val - t1, by simp only [Fin.val_succ]; omega⟩ = p2 ⟨1, by omega⟩ :=
              congrArg p2 (Fin.ext (by simp only [Fin.val_succ]; omega))
            rw [ha, hb, ← hp20]; exact hp2A ⟨0, by omega⟩
          · rw [dite_eq_right (by simp only [Fin.val_castSucc]; omega),
                dite_eq_right (by simp only [Fin.val_succ]; omega)]
            have ha : p2 ⟨i.castSucc.val - t1, by simp only [Fin.val_castSucc]; omega⟩ = p2 (⟨i.val - t1, by omega⟩ : Fin t2).castSucc :=
              congrArg p2 (Fin.ext (by simp only [Fin.val_castSucc]))
            have hb : p2 ⟨i.succ.val - t1, by simp only [Fin.val_succ]; omega⟩ = p2 (⟨i.val - t1, by omega⟩ : Fin t2).succ :=
              congrArg p2 (Fin.ext (by simp only [Fin.val_succ]; omega))
            rw [ha, hb]; exact hp2A ⟨i.val - t1, by omega⟩⟩
  let R : Fin n → Finset (Fin n) := fun u => M.filter fun v => reachM u v
  obtain ⟨u0, hu0M, hu0min⟩ := Finset.exists_min_image M (fun u => (R u).card) hM
  let C := R u0
  have hC_sub : C ⊆ M := Finset.filter_subset _ M
  have hC_ne : C.Nonempty := ⟨u0, Finset.mem_filter.mpr ⟨hu0M, hr_refl u0 hu0M⟩⟩
  have hC_out : ∀ u ∈ C, ∀ v ∈ M, D.adj u v = true → v ∈ C := fun u hu v hv huv => by
    have hstep : reachM u v := ⟨hC_sub hu, hv, 1, ![u, v],
      fun i => by fin_cases i <;> [exact hC_sub hu; exact hv], rfl, rfl,
      fun i => by fin_cases i; exact huv⟩
    exact Finset.mem_filter.mpr ⟨hv, hr_trans (Finset.mem_filter.mp hu).2 hstep⟩
  have hR_eq : ∀ u ∈ C, R u = C := fun u hu => by
    have hsub : R u ⊆ C := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.filter_subset _ M hv,
        hr_trans (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2⟩
    exact Finset.eq_of_subset_of_card_le hsub (hu0min u (hC_sub hu))
  refine ⟨C, hC_sub, hC_ne, hC_out, fun u hu v hv _ => ?_⟩
  have huv : reachM u v := (Finset.mem_filter.mp ((hR_eq u hu).symm ▸ hv)).2
  obtain ⟨_, _, t, p, hpM, hp0, hpe, hpA⟩ := huv
  have hpC : ∀ i : Fin (t + 1), p i ∈ C := fun i =>
    Finset.mem_filter.mpr ⟨hpM i, hr_trans (Finset.mem_filter.mp hu).2
      ⟨hC_sub hu, hpM i, i.val, fun r => p ⟨r.val, by omega⟩, fun r => hpM _,
       hp0, rfl, fun r => hpA ⟨r.val, by omega⟩⟩⟩
  let L : List (Fin n) := List.ofFn p
  have hlen : L.length = t + 1 := List.length_ofFn
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head (by rw [List.ne_nil_iff_length_pos]; omega), List.head_eq_getElem]
    simpa [L] using hp0
  · rw [List.getLast?_eq_some_getLast (by rw [List.ne_nil_iff_length_pos]; omega), List.getLast_eq_getElem]
    simp only [L, hlen, List.getElem_ofFn]
    exact congrArg some ((congrArg p (Fin.ext (by simp [Fin.last]))).trans hpe)
  · intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hpC i
  · intro i; simp only [L, List.getElem_ofFn]; exact hpA ⟨i.val, by rw [hlen] at i; omega⟩

/-- **Astra #2 `(18)` (Exterior Size Bound on Strongly Connected Doubly `3`-Regular `QFree(k)` Digraphs):**
    If `b(S) = a ∈ {1, 2}` and `T = V \ (S ∪ ∂S)` is nonempty, then `2 * k - a < T.card`
    (proved via `3 * |T| ≥ 7 * g - 6 * a` with `g ≥ k + 1`!). -/
theorem threeRegular_qfreeK_exterior_bound {n k a : ℕ} (hk : 2 ≤ k) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular 3)
    (S : Finset (Fin n)) (ha : a = 1 ∨ a = 2)
    (hb : (S.biUnion D.outNbrs \ S).card = a)
    (hTne : (Finset.univ \ (S ∪ (S.biUnion D.outNbrs \ S))).Nonempty) :
    2 * k - a < (Finset.univ \ (S ∪ (S.biUnion D.outNbrs \ S))).card := by
  let B := S.biUnion D.outNbrs \ S
  let T := Finset.univ \ (S ∪ B)
  have hB_card : B.card = a := hb
  -- Every incoming arc to `T` from outside `T` comes from `B`.
  have hin_from_B : ∀ v ∈ T, ∀ u : Fin n, u ∉ T → D.adj u v = true → u ∈ B := fun v hv u hu huv => by
    have hu_in : u ∈ S ∪ B := by
      by_contra hnot; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    rcases Finset.mem_union.mp hu_in with huS | huB
    · exfalso
      have hv_cl : v ∈ S ∪ B := by
        rw [show S ∪ B = s23_outClos D S from s23_outClos_eq D S]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩)
      exact (Finset.mem_sdiff.mp hv).2 hv_cl
    · exact huB
  have hT_in_pos : ∀ v ∈ T, ∃ u ∈ T, D.adj u v = true := fun v hv => by
    have hsub : D.inNbrs v \ B ⊆ D.inNbrs v ∩ T := fun u hu => by
      obtain ⟨huI, hunB⟩ := Finset.mem_sdiff.mp hu
      refine Finset.mem_inter.mpr ⟨huI, ?_⟩
      by_contra hunT; exact hunB (hin_from_B v hv u hunT (Finset.mem_filter.mp huI).2)
    have h1 := Finset.card_sdiff_add_card_inter (D.inNbrs v) B
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.inNbrs v) (s₂ := T))
    have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.inNbrs v) (s₂ := B))
    have h4 := Finset.card_le_card hsub
    have hdeg : (D.inNbrs v).card = 3 := hreg.2 v
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (D.inNbrs v ∩ T).card)
    exact ⟨u, (Finset.mem_inter.mp hu).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2⟩
  -- Find a shortest cycle `f : Fin g → Fin n` in `D[T]` (by finding one in `D.rev[T]` and reversing!).
  obtain ⟨g, hg1, hg_le, fr, hfr_inj, hfr_T, hfr_cyc, hfr_min⟩ :=
    s23_shortest_cycle_in_set D.rev T hTne hT_in_pos
  have hg_ge : k + 1 ≤ g := by
    by_contra hlt
    exact hfree ⟨g, hg1, by omega, fr ⟨0, by omega⟩, by
      have hwalk := s23_walk_len_eq_card_mod (by omega) D.rev fr hfr_cyc g ⟨0, by omega⟩
      have h0 : (⟨(0 + g) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext (by simp)
      rw [h0] at hwalk
      have hrev : ∀ t x y, D.rev.hasWalk t x y → D.hasWalk t y x := fun t => by
        induction t with
        | zero => intro x y h; exact h.symm
        | succ t ih => intro x y ⟨z, hxz, hzy⟩; exact D.hasWalk_trans (ih z y hzy) ⟨x, hxz, rfl⟩
      exact hrev g _ _ hwalk⟩
  let f : Fin g → Fin n := fun i => fr ⟨(g - 1 - i.val), by omega⟩
  have hf_inj : Function.Injective f := fun i j heq => by
    have := congrArg Fin.val (hfr_inj heq); exact Fin.ext (by dsimp at this; omega)
  have hf_T : ∀ i, f i ∈ T := fun i => hfr_T _
  have hf_cyc : ∀ i : Fin g, D.adj (f i) (f ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩) = true := fun i => by
    have hi := i.isLt
    let j : Fin g := ⟨(g - 1 - (i.val + 1) % g), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < g); omega⟩
    have hc := hfr_cyc j
    have hidx : (⟨(j.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨g - 1 - i.val, by omega⟩ := by
      apply Fin.ext; dsimp only [j]
      by_cases hlast : i.val + 1 = g
      · rw [hlast, Nat.mod_self, show g - 1 - 0 + 1 = g by omega, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < g),
          show g - 1 - (i.val + 1) + 1 = g - 1 - i.val by omega,
          Nat.mod_eq_of_lt (by omega)]
    rw [hidx] at hc; exact hc
  -- Shortest closed walk in `D[T]` has length ≥ g.
  have hno_short : ∀ t : ℕ, 1 ≤ t → t < g → ¬∃ p : Fin (t + 1) → Fin n,
      (∀ i, p i ∈ T) ∧ p 0 = p (Fin.last t) ∧ ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := by
    intro t ht1 htg ⟨p, hpT, hp0, hpA⟩
    refine hfr_min t ht1 htg ⟨fun r => p ⟨t - r.val, by omega⟩, fun r => hpT _, ?_, ?_⟩
    · simpa [Fin.last] using hp0.symm
    · intro i
      have h := hpA ⟨t - 1 - i.val, by omega⟩
      have h1 : (⟨t - 1 - i.val, by omega⟩ : Fin t).succ = ⟨t - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨t - 1 - i.val, by omega⟩ : Fin t).castSucc = ⟨t - (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2] at h; exact h
  let idx : ℕ → Fin g := fun t => ⟨t % g, Nat.mod_lt _ (by omega)⟩
  let C : Finset (Fin n) := Finset.univ.image f
  have hC_card : C.card = g := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hC_sub_T : C ⊆ T := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_T i
  -- `C` is chordless!
  have hchordless : ∀ i j : Fin g, D.adj (f i) (f j) = true → j = idx (i.val + 1) := fun i j hij => by
    have hi := i.isLt; have hj := j.isLt
    set r := (j.val + g - i.val) % g
    have hr_lt : r < g := Nat.mod_lt _ (by omega)
    have hr_pos : 0 < r := by
      by_contra h0
      have := (s23_mod_diff_zero_iff g i.val j.val (by omega) hi hj).mp (by omega)
      have : i = j := Fin.ext this; subst this; rw [D.irrefl] at hij; cases hij
    have hr_eq1 : r = 1 := by
      by_contra hne1
      have hrem : 1 ≤ g - r ∧ g - r < g - 1 := ⟨by omega, by omega⟩
      obtain ⟨p, hpT, hp0, hpe, hpA⟩ := s23_walk_in_set_len_mod (by omega) D T f hf_T hf_cyc (g - r) j
      have hj_eq : j.val = (i.val + r) % g :=
        (s23_mod_diff_eq_iff g i.val j.val r (by omega) hi hj hr_lt).mp rfl
      have hpe' : p (Fin.last (g - r)) = f i := hpe.trans (congrArg f (Fin.ext (by
        dsimp only; rw [hj_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + r + (g - r) = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])))
      let q : Fin (g - r + 1 + 1) → Fin n := Fin.cons (f i) p
      exact hno_short (g - r + 1) (by omega) (by omega)
        ⟨q, fun s => Fin.cases (hf_T i) hpT s,
         by simp [q, hpe'],
         fun s => Fin.cases (by simpa [q, hp0] using hij) (fun m => by simpa [q] using hpA m) s⟩
    exact Fin.ext ((s23_mod_diff_eq_iff g i.val j.val 1 (by omega) hi hj (by omega)).mp hr_eq1)
  -- Per-vertex bound for `x ∈ R := T \ C`: `|I_x ∩ C| + |O_x ∩ C| ≤ 3`.
  let R : Finset (Fin n) := T \ C
  have hR_bound : ∀ x ∈ R, (D.inNbrs x ∩ C).card + (D.outNbrs x ∩ C).card ≤ 3 := fun x hx => by
    have hxT : x ∈ T := (Finset.mem_sdiff.mp hx).1
    have hPI : (D.inNbrs x ∩ C).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (hreg.2 x)
    have hQO : (D.outNbrs x ∩ C).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (hreg.1 x)
    by_cases hPe : (D.inNbrs x ∩ C).card = 0; · omega
    by_cases hQe : (D.outNbrs x ∩ C).card = 0; · omega
    have hstep_pair : ∀ i j : Fin g, D.adj (f i) x = true → D.adj x (f j) = true →
        j = idx (i.val + 1) ∨ j = idx (i.val + 2) := fun i j hix hxj => by
      have hi := i.isLt; have hj := j.isLt
      set r := (j.val + g - i.val) % g
      have hr_lt : r < g := Nat.mod_lt _ (by omega)
      have hr_pos : 0 < r := by
        by_contra h0
        have := (s23_mod_diff_zero_iff g i.val j.val (by omega) hi hj).mp (by omega)
        have : i = j := Fin.ext this; subst this; rw [D.antisymm (f i) x hix] at hxj; cases hxj
      have hr_le2 : r ≤ 2 := by
        by_contra hgt; push Not at hgt
        obtain ⟨p, hpT, hp0, hpe, hpA⟩ := s23_walk_in_set_len_mod (by omega) D T f hf_T hf_cyc (g - r) j
        have hj_eq : j.val = (i.val + r) % g :=
          (s23_mod_diff_eq_iff g i.val j.val r (by omega) hi hj hr_lt).mp rfl
        have hpe' : p (Fin.last (g - r)) = f i := hpe.trans (congrArg f (Fin.ext (by
          dsimp only; rw [hj_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + r + (g - r) = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])))
        let q : Fin (g - r + 2 + 1) → Fin n := fun idx =>
          if h0 : idx.val = 0 then f i
          else if h1 : idx.val = 1 then x
          else p ⟨idx.val - 2, by have := idx.isLt; omega⟩
        exact hno_short (g - r + 2) (by omega) (by omega)
          ⟨q, fun s => by
             dsimp only [q]
             split_ifs
             · exact hf_T i
             · exact hxT
             · exact hpT _,
           by
             have hlast : q (Fin.last (g - r + 2)) = p (Fin.last (g - r)) := by
               dsimp only [q, Fin.last]
               rw [dite_eq_right (by omega), dite_eq_right (by omega)]
               exact congrArg p (Fin.ext (by dsimp; omega))
             rw [hlast, hpe']; simp only [q, Fin.val_zero, ↓reduceDIte],
           fun s => by
             dsimp only [q, Fin.val_castSucc, Fin.val_succ]
             by_cases hs0 : s.val = 0
             · rw [dite_eq_left hs0, dite_eq_right (by omega), dite_eq_left (by omega)]
               exact hix
             · by_cases hs1 : s.val = 1
               · rw [dite_eq_right hs0, dite_eq_left hs1, dite_eq_right (by omega), dite_eq_right (by omega)]
                 have h0eq : (⟨s.val + 1 - 2, by have := s.isLt; omega⟩ : Fin (g - r + 1)) = 0 :=
                   Fin.ext (by dsimp; omega)
                 rw [h0eq, hp0]; exact hxj
               · rw [dite_eq_right hs0, dite_eq_right hs1, dite_eq_right (by omega), dite_eq_right (by omega)]
                 have h := hpA ⟨s.val - 2, by have := s.isLt; omega⟩
                 have h1 : (⟨s.val - 2, by have := s.isLt; omega⟩ : Fin (g - r)).castSucc = ⟨s.val - 2, by have := s.isLt; omega⟩ := rfl
                 have h2 : (⟨s.val - 2, by have := s.isLt; omega⟩ : Fin (g - r)).succ = ⟨s.val + 1 - 2, by have := s.isLt; omega⟩ := Fin.ext (by dsimp; omega)
                 rw [h1, h2] at h; exact h⟩
      rcases (show r = 1 ∨ r = 2 by omega) with h1 | h2
      · exact Or.inl (Fin.ext ((s23_mod_diff_eq_iff g i.val j.val 1 (by omega) hi hj (by omega)).mp h1))
      · exact Or.inr (Fin.ext ((s23_mod_diff_eq_iff g i.val j.val 2 (by omega) hi hj (by omega)).mp h2))
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hPe)
    obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hQe)
    obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu0).2
    obtain ⟨j0, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv0).2
    have hQ_sub : D.outNbrs x ∩ C ⊆ {f (idx (i0.val + 1)), f (idx (i0.val + 2))} := fun w hw => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      rcases hstep_pair i0 j (Finset.mem_filter.mp (Finset.mem_inter.mp hu0).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2 with rfl | rfl <;> simp
    have hP_sub : D.inNbrs x ∩ C ⊆ {f (idx (j0.val + g - 1)), f (idx (j0.val + g - 2))} := fun w hw => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      rcases hstep_pair i j0 (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hv0).1).2 with h1 | h2
      · have hi_eq : i = idx (j0.val + g - 1) := Fin.ext (by
          have hv := congrArg Fin.val h1; dsimp [idx] at hv ⊢
          have : (i.val + 1 + g - 1) % g = (j0.val + g - 1) % g := by
            rw [show i.val + 1 + g - 1 = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] at *
            have h1' : (i.val + 1) % g = j0.val := hv.symm
            rw [← h1', show (i.val + 1) % g + g - 1 = (i.val + 1) % g + (g - 1) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + 1 + (g - 1) = i.val + g by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          rw [show i.val + 1 + g - 1 = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] at this
          exact this)
        rw [hi_eq]; simp
      · have hi_eq : i = idx (j0.val + g - 2) := Fin.ext (by
          have hv := congrArg Fin.val h2; dsimp [idx] at hv ⊢
          have h2' : (i.val + 2) % g = j0.val := hv.symm
          rw [← h2', show (i.val + 2) % g + g - 2 = (i.val + 2) % g + (g - 2) by omega,
            Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + 2 + (g - 2) = i.val + g by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
        rw [hi_eq]; simp
    have hQ2 : (D.outNbrs x ∩ C).card ≤ 2 := (Finset.card_le_card hQ_sub).trans Finset.card_le_two
    have hP2 : (D.inNbrs x ∩ C).card ≤ 2 := (Finset.card_le_card hP_sub).trans Finset.card_le_two
    by_contra h4; push Not at h4
    have hQeq2 : (D.outNbrs x ∩ C).card = 2 := by omega
    have hPeq2 : (D.inNbrs x ∩ C).card = 2 := by omega
    obtain ⟨u1, u2, hu12, hPset⟩ := Finset.card_eq_two.mp hPeq2
    have hu1m : u1 ∈ D.inNbrs x ∩ C := by rw [hPset]; simp
    have hu2m : u2 ∈ D.inNbrs x ∩ C := by rw [hPset]; simp
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu1m).2
    obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu2m).2
    have hi12 : i1 ≠ i2 := fun h => hu12 (congrArg f h)
    have hidx_pair : ∀ i : Fin g, idx (i.val + 1) ≠ idx (i.val + 2) := fun i heq => by
      have hv := congrArg Fin.val heq; dsimp [idx] at hv
      have := congrArg (fun z => (z + g - i.val) % g) hv
      have h1 := (s23_mod_diff_eq_iff g i.val ((i.val + 1) % g) 1 (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
      have h2 := (s23_mod_diff_eq_iff g i.val ((i.val + 2) % g) 2 (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
      rw [h1, h2] at this; omega
    have hpair1 : D.outNbrs x ∩ C = {f (idx (i1.val + 1)), f (idx (i1.val + 2))} :=
      Finset.eq_of_subset_of_card_le (fun w hw => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        rcases hstep_pair i1 j (Finset.mem_filter.mp (Finset.mem_inter.mp hu1m).1).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2 with rfl | rfl <;> simp)
        (by rw [Finset.card_pair (fun h => hidx_pair i1 (hf_inj h)), hQeq2])
    have hpair2 : D.outNbrs x ∩ C = {f (idx (i2.val + 1)), f (idx (i2.val + 2))} :=
      Finset.eq_of_subset_of_card_le (fun w hw => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        rcases hstep_pair i2 j (Finset.mem_filter.mp (Finset.mem_inter.mp hu2m).1).2
            (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2 with rfl | rfl <;> simp)
        (by rw [Finset.card_pair (fun h => hidx_pair i2 (hf_inj h)), hQeq2])
    have hset_eq : ({idx (i1.val + 1), idx (i1.val + 2)} : Finset (Fin g)) =
        {idx (i2.val + 1), idx (i2.val + 2)} := by
      ext z; have hm := Finset.ext_iff.mp (hpair1.symm.trans hpair2) (f z)
      simp only [Finset.mem_insert, Finset.mem_singleton, hf_inj.eq_iff] at hm ⊢; exact hm
    have hmem1 : idx (i1.val + 1) = idx (i2.val + 1) ∨ idx (i1.val + 1) = idx (i2.val + 2) := by
      have h : idx (i1.val + 1) ∈ ({idx (i2.val + 1), idx (i2.val + 2)} : Finset (Fin g)) :=
        hset_eq ▸ by simp
      simpa using h
    have hmem2 : idx (i1.val + 2) = idx (i2.val + 1) ∨ idx (i1.val + 2) = idx (i2.val + 2) := by
      have h : idx (i1.val + 2) ∈ ({idx (i2.val + 1), idx (i2.val + 2)} : Finset (Fin g)) :=
        hset_eq ▸ by simp
      simpa using h
    have hsh1 : ∀ x y : Fin g, idx (x.val + 1) = idx (y.val + 1) → x = y := fun x y heq => by
      have hv := congrArg Fin.val heq; dsimp [idx] at hv
      exact Fin.ext (by
        have h1 : (x.val + 1 + g - 1) % g = x.val := by
          rw [show x.val + 1 + g - 1 = x.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        have h2 : (y.val + 1 + g - 1) % g = y.val := by
          rw [show y.val + 1 + g - 1 = y.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        rw [← h1, ← h2]
        have hx : (x.val + 1) % g + (g - 1) ≡ x.val + 1 + (g - 1) [MOD g] := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        have hy : (y.val + 1) % g + (g - 1) ≡ y.val + 1 + (g - 1) [MOD g] := Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        have : (x.val + 1 + (g - 1)) % g = (y.val + 1 + (g - 1)) % g := by
          rw [← Nat.mod_add_mod, hv, Nat.mod_add_mod]
        simpa [show x.val + 1 + (g - 1) = x.val + 1 + g - 1 by omega,
               show y.val + 1 + (g - 1) = y.val + 1 + g - 1 by omega] using this)
    rcases hmem1 with h11 | h12
    · exact hi12 (hsh1 i1 i2 h11)
    · rcases hmem2 with h21 | h22
      · have h12v := congrArg Fin.val h12; have h21v := congrArg Fin.val h21
        dsimp [idx] at h12v h21v
        have hmod : (i1.val + 3) % g = (i1.val + 1) % g := by
          calc (i1.val + 3) % g = ((i1.val + 2) % g + 1) % g := by rw [Nat.mod_add_mod, add_assoc]
            _ = ((i2.val + 1) % g + 1) % g := by rw [h21v]
            _ = (i2.val + 2) % g := by rw [Nat.mod_add_mod, add_assoc]
            _ = (i1.val + 1) % g := h12v.symm
        by_cases hg3 : g = 3
        · subst hg3
          fin_cases i1 <;> omega
        · have hd := congrArg (fun z => (z + g - i1.val) % g) hmod
          have ha1 := (s23_mod_diff_eq_iff g i1.val ((i1.val + 3) % g) 3 (by omega) i1.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
          rw [ha1, (s23_mod_diff_eq_iff g i1.val ((i1.val + 1) % g) 1 (by omega) i1.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl] at hd
          omega
      · have h22v := congrArg Fin.val h22; dsimp [idx] at h22v
        have : idx (i1.val + 1) = idx (i2.val + 1) := by
          apply Fin.ext; dsimp [idx]
          calc (i1.val + 1) % g = ((i1.val + 2) % g + (g - 1)) % g := by
                  rw [Nat.mod_add_mod, show i1.val + 2 + (g - 1) = (i1.val + 1) + g by omega, Nat.add_mod_right]
            _ = ((i2.val + 2) % g + (g - 1)) % g := by rw [h22v]
            _ = (i2.val + 1) % g := by
                  rw [Nat.mod_add_mod, show i2.val + 2 + (g - 1) = (i2.val + 1) + g by omega, Nat.add_mod_right]
        exact hi12 (hsh1 i1 i2 this)
  -- Double count arcs between `C` and `R = T \ C`!
  let ed : Finset (Fin n) → Finset (Fin n) → ℕ :=
    fun X Y => ∑ x ∈ X, ∑ y ∈ Y, if D.adj x y = true then 1 else 0
  have he_CR : 2 * g = ed C R + ed C Tᶜ := by
    have hsplit : ∀ c ∈ C, (D.outNbrs c).card =
        (D.outNbrs c ∩ C).card + (D.outNbrs c ∩ R).card + (D.outNbrs c ∩ Tᶜ).card := fun c _ => by
      have h1 : (D.outNbrs c ∩ C).card + (D.outNbrs c ∩ R).card = (D.outNbrs c ∩ T).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right)]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun ⟨hw, hC⟩ => ⟨hw, hC_sub_T hC⟩) (fun ⟨hw, hT, _⟩ => ⟨hw, hT⟩),
               fun ⟨hw, hT⟩ => if hC : w ∈ C then Or.inl ⟨hw, hC⟩ else Or.inr ⟨hw, hT, hC⟩⟩
      have h2 : (D.outNbrs c ∩ T).card + (D.outNbrs c ∩ Tᶜ).card = (D.outNbrs c).card := by
        rw [← Finset.card_union_of_disjoint (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right)]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      omega
    have hC_int : ∀ c ∈ C, (D.outNbrs c ∩ C).card = 1 := fun c hc => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
      have heq : D.outNbrs (f i) ∩ C = {f (idx (i.val + 1))} := by
        ext w; simp only [Finset.mem_inter, OrientedDigraph.outNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hiw, hwC⟩; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwC
          exact congrArg f (hchordless i j hiw)
        · rintro rfl; exact ⟨hf_cyc i, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
      rw [heq, Finset.card_singleton]
    have hsum : ∑ c ∈ C, 3 = ∑ c ∈ C, (1 + (D.outNbrs c ∩ R).card + (D.outNbrs c ∩ Tᶜ).card) :=
      Finset.sum_congr rfl fun c hc => by
        have := hsplit c hc; rw [show (D.outNbrs c).card = 3 from hreg.1 c, hC_int c hc] at this; exact this
    simp only [Finset.sum_const, smul_eq_mul, hC_card, Finset.sum_add_distrib, mul_one] at hsum
    have h1 : ∑ c ∈ C, (D.outNbrs c ∩ R).card = ed C R := Finset.sum_congr rfl fun c _ => by
      rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext w; simp [OrientedDigraph.outNbrs, and_comm]
    have h2 : ∑ c ∈ C, (D.outNbrs c ∩ Tᶜ).card = ed C Tᶜ := Finset.sum_congr rfl fun c _ => by
      rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext w; simp [OrientedDigraph.outNbrs, and_comm]
    rw [h1, h2] at hsum; omega
  have he_RC : 2 * g = ed R C + ed Tᶜ C := by
    have hsplit : ∀ c ∈ C, (D.inNbrs c).card =
        (D.inNbrs c ∩ C).card + (D.inNbrs c ∩ R).card + (D.inNbrs c ∩ Tᶜ).card := fun c _ => by
      have h1 : (D.inNbrs c ∩ C).card + (D.inNbrs c ∩ R).card = (D.inNbrs c ∩ T).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right)]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun ⟨hw, hC⟩ => ⟨hw, hC_sub_T hC⟩) (fun ⟨hw, hT, _⟩ => ⟨hw, hT⟩),
               fun ⟨hw, hT⟩ => if hC : w ∈ C then Or.inl ⟨hw, hC⟩ else Or.inr ⟨hw, hT, hC⟩⟩
      have h2 : (D.inNbrs c ∩ T).card + (D.inNbrs c ∩ Tᶜ).card = (D.inNbrs c).card := by
        rw [← Finset.card_union_of_disjoint (disjoint_compl_right.mono Finset.inter_subset_right Finset.inter_subset_right)]
        congr 1; ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      omega
    have hC_int : ∀ c ∈ C, (D.inNbrs c ∩ C).card = 1 := fun c hc => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
      let i0 : Fin g := idx (j.val + g - 1)
      have heq : D.inNbrs (f j) ∩ C = {f i0} := by
        ext w; simp only [Finset.mem_inter, OrientedDigraph.inNbrs, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hwj, hwC⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
          have hj_eq := congrArg Fin.val (hchordless i j hwj); dsimp [idx] at hj_eq
          refine congrArg f (Fin.ext (by
            dsimp [i0, idx]
            rw [hj_eq, show (i.val + 1) % g + g - 1 = (i.val + 1) % g + (g - 1) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + 1 + (g - 1) = i.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]))
        · rintro rfl
          have h := hf_cyc i0
          have hj_eq : idx (i0.val + 1) = j := Fin.ext (by
            dsimp [i0, idx]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show j.val + g - 1 + 1 = j.val + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
          have hf_eq : f (idx (i0.val + 1)) = f j := congrArg f hj_eq
          exact ⟨hf_eq ▸ h, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
      rw [heq, Finset.card_singleton]
    have hsum : ∑ c ∈ C, 3 = ∑ c ∈ C, (1 + (D.inNbrs c ∩ R).card + (D.inNbrs c ∩ Tᶜ).card) :=
      Finset.sum_congr rfl fun c hc => by
        have := hsplit c hc; rw [show (D.inNbrs c).card = 3 from hreg.2 c, hC_int c hc] at this; exact this
    simp only [Finset.sum_const, smul_eq_mul, hC_card, Finset.sum_add_distrib, mul_one] at hsum
    have h1 : ∑ c ∈ C, (D.inNbrs c ∩ R).card = ed R C :=
      (Finset.sum_congr rfl fun c _ => by
        rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext w; simp [OrientedDigraph.inNbrs, and_comm]).trans Finset.sum_comm
    have h2 : ∑ c ∈ C, (D.inNbrs c ∩ Tᶜ).card = ed Tᶜ C :=
      (Finset.sum_congr rfl fun c _ => by
        rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext w; simp [OrientedDigraph.inNbrs, and_comm]).trans Finset.sum_comm
    rw [h1, h2] at hsum; omega
  have he_in_le : ed Tᶜ C ≤ 3 * a := by
    have h1 : ed Tᶜ C ≤ ed Tᶜ T := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset hC_sub_T
    have h2 : ed Tᶜ T = ed B T := by
      symm; refine Finset.sum_subset (fun u hu => Finset.mem_compl.mpr fun hm =>
        (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ hu)) fun u hu hnot =>
        Finset.sum_eq_zero fun v hv => by
          have hf : D.adj u v = false := Bool.eq_false_iff.mpr fun huv =>
            hnot (hin_from_B v hv u (Finset.mem_compl.mp hu) huv)
          simp [hf]
    have h3 : ed B T ≤ 3 * a :=
      calc ed B T ≤ ∑ u ∈ B, (D.outNbrs u).card := Finset.sum_le_sum fun u _ => by
              rw [OrientedDigraph.outNbrs, Finset.card_filter]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)
        _ = ∑ _u ∈ B, 3 := Finset.sum_congr rfl fun u _ => hreg.1 u
        _ = 3 * a := by rw [Finset.sum_const, smul_eq_mul, hB_card, mul_comm]
    omega
  have he_out_le : ed C Tᶜ ≤ 3 * a := by
    have h1 : ed C Tᶜ ≤ ed T Tᶜ := Finset.sum_le_sum_of_subset hC_sub_T
    have hbal : ed T Tᶜ = ed Tᶜ T := by
      have ho : ed T T + ed T Tᶜ = 3 * T.card := by
        rw [← Finset.sum_add_distrib]
        calc ∑ v ∈ T, ((∑ w ∈ T, if D.adj v w = true then 1 else 0) + ∑ w ∈ Tᶜ, if D.adj v w = true then 1 else 0)
            = ∑ v ∈ T, (D.outNbrs v).card := Finset.sum_congr rfl fun v _ => by
                rw [OrientedDigraph.outNbrs, Finset.card_filter, Finset.sum_add_sum_compl]
          _ = 3 * T.card := by rw [Finset.sum_congr rfl fun v _ => show (D.outNbrs v).card = 3 from hreg.1 v, Finset.sum_const, smul_eq_mul, mul_comm]
      have hi : ed T T + ed Tᶜ T = 3 * T.card := by
        rw [show ed T T = ∑ v ∈ T, ∑ u ∈ T, if D.adj u v = true then 1 else 0 from Finset.sum_comm,
            show ed Tᶜ T = ∑ v ∈ T, ∑ u ∈ Tᶜ, if D.adj u v = true then 1 else 0 from Finset.sum_comm,
            ← Finset.sum_add_distrib]
        calc ∑ v ∈ T, ((∑ u ∈ T, if D.adj u v = true then 1 else 0) + ∑ u ∈ Tᶜ, if D.adj u v = true then 1 else 0)
            = ∑ v ∈ T, (D.inNbrs v).card := Finset.sum_congr rfl fun v _ => by
                rw [OrientedDigraph.inNbrs, Finset.card_filter, Finset.sum_add_sum_compl]
          _ = 3 * T.card := by rw [Finset.sum_congr rfl fun v _ => show (D.inNbrs v).card = 3 from hreg.2 v, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have h2 : ed Tᶜ T = ed B T := by
      symm; refine Finset.sum_subset (fun u hu => Finset.mem_compl.mpr fun hm =>
        (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ hu)) fun u hu hnot =>
        Finset.sum_eq_zero fun v hv => by
          have hf : D.adj u v = false := Bool.eq_false_iff.mpr fun huv =>
            hnot (hin_from_B v hv u (Finset.mem_compl.mp hu) huv)
          simp [hf]
    have h3 : ed B T ≤ 3 * a :=
      calc ed B T ≤ ∑ u ∈ B, (D.outNbrs u).card := Finset.sum_le_sum fun u _ => by
              rw [OrientedDigraph.outNbrs, Finset.card_filter]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)
        _ = ∑ _u ∈ B, 3 := Finset.sum_congr rfl fun u _ => hreg.1 u
        _ = 3 * a := by rw [Finset.sum_const, smul_eq_mul, hB_card, mul_comm]
    omega
  have hsum_R : ed C R + ed R C ≤ 3 * R.card := by
    have h1 : ed C R = ∑ x ∈ R, (D.inNbrs x ∩ C).card := by
      dsimp only [ed]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext c; simp [OrientedDigraph.inNbrs, and_comm]
    have h2 : ed R C = ∑ x ∈ R, (D.outNbrs x ∩ C).card :=
      Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext c; simp [OrientedDigraph.outNbrs, and_comm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum hR_bound).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hR_card : R.card + g = T.card := by
    have h := Finset.card_sdiff_add_card_eq_card hC_sub_T; rw [hC_card] at h; exact h
  change 2 * k - a < T.card
  omega

/-- **Astra #2 `(16)` (Unconditional All-`k` 3-Regular `QFree(k)` Power-Ball Theorem!):**
    For ALL `k ≥ 2` and EVERY nonempty doubly `3`-regular `QFree(k)` `OrientedDigraph n`,
    there exists `u` with `3 * k ≤ (D.kOutBall k u).card`! -/
theorem threeRegular_qfreeK_exists_kOutBall_ge_threeK {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular 3) :
    ∃ u : Fin n, 3 * k ≤ (D.kOutBall k u).card := by
  -- Step 1: Reduce to a terminal strongly connected component!
  suffices hsc_thm : ∀ (m : ℕ) (G : OrientedDigraph m), 0 < m → ¬G.hasDirectedCycleLe k →
      G.DoublyRegular 3 → (∀ u v : Fin m, u ≠ v → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t u v) →
      ∃ u : Fin m, 3 * k ≤ (G.kOutBall k u).card by
    obtain ⟨C, _, hCne, hCout, hCsc⟩ := s23_terminal_scc D Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let eC : Fin C.card ≃ ↥C := (Fintype.equivFinOfCardEq (by simp)).symm
    let emb : Fin C.card → Fin n := fun i => (eC i).val
    let G : OrientedDigraph C.card := inducedDigraph D emb
    have hG_out : ∀ i : Fin C.card, (G.outNbrs i).card = 3 := fun i => by
      rw [← hreg.1 (emb i)]
      exact Finset.card_bij (fun j _ => emb j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        (fun w hw => by
          have hwC := hCout (emb i) (eC i).property w (Finset.mem_univ w) (Finset.mem_filter.mp hw).2
          exact ⟨eC.symm ⟨w, hwC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj (emb i) (emb (eC.symm ⟨w, hwC⟩)) = true
            simpa [emb] using (Finset.mem_filter.mp hw).2⟩, by simp [emb]⟩)
    have hG_in : ∀ i : Fin C.card, (G.inNbrs i).card = 3 := fun i => by
      have hle : ∀ j : Fin C.card, (G.inNbrs j).card ≤ 3 := fun j => by
        rw [← hreg.2 (emb j)]
        exact Finset.card_le_card_of_injOn emb
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => eC.injective (Subtype.ext h))
      have hsum : ∑ j : Fin C.card, (G.inNbrs j).card = ∑ j : Fin C.card, 3 := by
        calc ∑ j, (G.inNbrs j).card = ∑ j, (G.outNbrs j).card := by
                simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
          _ = ∑ _j, 3 := Finset.sum_congr rfl fun j _ => hG_out j
      exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)
    have hG_sc : ∀ i j : Fin C.card, i ≠ j → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t i j := fun i j hij => by
      obtain ⟨p, hhd, hlt, hpC, hpA⟩ := hCsc (emb i) (eC i).property (emb j) (eC j).property
        (fun h => hij (eC.injective (Subtype.ext h)))
      have hp_pos : 0 < p.length := by cases p with | nil => simp at hhd | cons _ _ => simp
      have hlen_ge2 : 2 ≤ p.length := by
        by_contra h1; have hlen1 : p.length = 1 := by omega
        have heq1 : p.head? = some (p[0]) := by cases p with | nil => simp at hlen1 | cons _ _ => simp
        have heq2 : p.getLast? = some (p[0]) := by
          cases p with | nil => simp at hlen1 | cons x xs => cases xs with | nil => simp | cons _ _ => simp at hlen1
        have h1 := Option.some.inj (hhd.symm.trans heq1)
        have h2 := Option.some.inj (hlt.symm.trans heq2)
        exact hij (eC.injective (Subtype.ext (h1.trans h2.symm)))
      let q : Fin p.length → Fin C.card := fun r => eC.symm ⟨p[r.val], hpC _ (List.getElem_mem _)⟩
      have hwalk : ∀ (s : ℕ) (hs : s < p.length), G.hasWalk s (q ⟨0, hp_pos⟩) (q ⟨s, hs⟩) := fun s => by
        induction s with
        | zero => intro _; rfl
        | succ s ih =>
            intro hs
            have hstep : G.adj (q ⟨s, by omega⟩) (q ⟨s + 1, hs⟩) = true := by
              change D.adj (emb (q ⟨s, by omega⟩)) (emb (q ⟨s + 1, hs⟩)) = true
              simpa [emb, q] using hpA ⟨s, by omega⟩
            have h1 : G.hasWalk 1 (q ⟨s, by omega⟩) (q ⟨s + 1, hs⟩) := ⟨q ⟨s + 1, hs⟩, hstep, rfl⟩
            exact G.hasWalk_trans (ih (by omega)) h1
      have hw := hwalk (p.length - 1) (by omega)
      have hq0 : q ⟨0, hp_pos⟩ = i := eC.injective (Subtype.ext (by
        have heq1 : p.head? = some (p[0]) := by rw [List.head?_eq_some_head (by rw [List.ne_nil_iff_length_pos]; omega), List.head_eq_getElem]
        exact (Option.some.inj (heq1.symm.trans hhd)).trans rfl |> fun h => by simpa [q, emb] using h))
      have hqe : q ⟨p.length - 1, by omega⟩ = j := eC.injective (Subtype.ext (by
        have heq2 : p.getLast? = some (p[p.length - 1]) := by rw [List.getLast?_eq_some_getLast (by rw [List.ne_nil_iff_length_pos]; omega), List.getLast_eq_getElem]
        exact (Option.some.inj (heq2.symm.trans hlt)).trans rfl |> fun h => by simpa [q, emb] using h))
      rw [hq0, hqe] at hw
      exact ⟨p.length - 1, by omega, hw⟩
    obtain ⟨i, hi⟩ := hsc_thm C.card G hCne.card_pos (inducedDigraph_not_hasDirectedCycleLe D emb hfree)
      ⟨hG_out, hG_in⟩ hG_sc
    refine ⟨emb i, hi.trans (Finset.card_le_card_of_injOn emb
      (fun j hj => by
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff k i j).mp (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff k (emb i) (emb j)).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D emb t i j hw⟩⟩)
      (fun _ _ _ _ h => eC.injective (Subtype.ext h)))⟩
  -- Step 2: Strongly connected case by contradiction!
  intro m G hm hfree hreg hsc
  by_contra hall; push Not at hall
  have hbpos : ∀ S : Finset (Fin m), S.Nonempty → S ≠ Finset.univ → 1 ≤ (s23_outBdry G S).card :=
    s23_bdry_pos_of_sc G hsc
  -- Sub-claim `(19)`: last small layer `j ∈ {2, ..., k}` from any root `u`.
  have hlast_small : ∀ u : Fin m, ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧
      let F := G.kOutBall (j - 1) u
      F.Nonempty ∧ u ∉ F ∧ Disjoint F (G.inNbrs u) ∧
      1 ≤ (s23_outBdry G F).card ∧ (s23_outBdry G F).card ≤ 2 ∧
      F.card + (s23_outBdry G F).card ≤ 3 * j - 1 := by
    intro u
    let L : ℕ → Finset (Fin m) := fun r =>
      G.kOutBall r u \ G.kOutBall (r - 1) u
    have hball_mono : ∀ {a b : ℕ}, a ≤ b → G.kOutBall a u ⊆ G.kOutBall b u := fun {a b} hab w hw => by
      obtain ⟨t, h1, h2, hwk⟩ := (G.cumBall_eq_true_iff a u w).mp (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff b u w).mpr ⟨t, h1, h2.trans hab, hwk⟩⟩
    have hball0 : G.kOutBall 0 u = ∅ := by
      ext w; simp [OrientedDigraph.kOutBall, OrientedDigraph.cumBall_eq_true_iff]
    have hball1 : G.kOutBall 1 u = G.outNbrs u := by
      ext w; simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter,
        Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, h1, h2, hw⟩; have ht1 : t = 1 := by omega
        subst ht1
        rcases hw with ⟨z, huz, hzw⟩; change z = w at hzw; rwa [← hzw]
      · intro h; exact ⟨1, le_rfl, le_rfl, ⟨w, h, rfl⟩⟩
    have hL_sum : ∀ r : ℕ, (G.kOutBall r u).card = ∑ t ∈ Finset.Icc 1 r, (L t).card := fun r => by
      induction r with
      | zero => simp [hball0]
      | succ r ih =>
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by ext t; simp; omega
          have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
          rw [hIcc, Finset.sum_insert hnot, ← ih]
          have hsub := hball_mono (Nat.le_succ r)
          have h := Finset.card_sdiff_add_card_eq_card hsub
          change (L (r + 1)).card + (G.kOutBall r u).card = (G.kOutBall (r + 1) u).card at h
          exact h.symm
    let small : Finset ℕ := (Finset.Icc 2 k).filter fun j => (L j).card < 3
    have hsmall_ne : small.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hge3 : ∀ j ∈ Finset.Icc 2 k, 3 ≤ (L j).card := fun j hj => by
        by_contra hlt; exact Finset.notMem_empty j (he ▸ Finset.mem_filter.mpr ⟨hj, by omega⟩)
      have h1 : (L 1).card = 3 := by
        simp only [L, Nat.sub_self, hball0, Finset.sdiff_empty, hball1]
        exact hreg.1 u
      have hsum : 3 * k ≤ (G.kOutBall k u).card := by
        rw [hL_sum k]
        have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by ext t; simp; omega
        rw [hIcc, Finset.sum_insert (by simp), h1]
        have htail : 3 * (Finset.Icc 2 k).card ≤ ∑ j ∈ Finset.Icc 2 k, (L j).card :=
          (by rw [Finset.sum_const, smul_eq_mul, mul_comm] : 3 * (Finset.Icc 2 k).card = ∑ _j ∈ Finset.Icc 2 k, 3).trans_le
            (Finset.sum_le_sum hge3)
        have hcard : (Finset.Icc 2 k).card = k - 1 := by rw [Nat.card_Icc]; omega
        omega
      have := hall u; omega
    let j := small.max' hsmall_ne
    have hj_mem := Finset.max'_mem small hsmall_ne
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem).1).2
    have hLj_lt3 : (L j).card < 3 := (Finset.mem_filter.mp hj_mem).2
    let F := G.kOutBall (j - 1) u
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by
      have hc := Finset.card_le_card (hball_mono (by omega : 1 ≤ j - 1))
      rw [hball1, show (G.outNbrs u).card = 3 from hreg.1 u] at hc
      change 3 ≤ F.card at hc; omega)
    have hu_notF : u ∉ F := G.self_not_mem_kOutBall (fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, by omega, v, hw⟩) u
    have hF_disj_I : Disjoint F (G.inNbrs u) := Finset.disjoint_left.mpr fun w hwF hwI => by
      obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff (j - 1) u w).mp (Finset.mem_filter.mp hwF).2
      exact hfree ⟨t + 1, by omega, by omega, u, G.hasWalk_trans hw ⟨u, (Finset.mem_filter.mp hwI).2, rfl⟩⟩
    have hbd_eq : s23_outBdry G F = L j := by
      ext w; simp only [s23_outBdry, L, Finset.mem_sdiff, Finset.mem_biUnion, OrientedDigraph.outNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z, hzF, hzw⟩, hwnF⟩
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff (j - 1) u z).mp (Finset.mem_filter.mp hzF).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff j u w).mpr
          ⟨t + 1, by omega, by omega, G.hasWalk_trans hw ⟨w, hzw, rfl⟩⟩⟩, hwnF⟩
      · rintro ⟨hwj, hwnF⟩
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff j u w).mp (Finset.mem_filter.mp hwj).2
        have htj : t = j := by
          by_contra hne; exact hwnF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff (j - 1) u w).mpr ⟨t, h1, by omega, hw⟩⟩)
        subst htj
        have hlast : ∀ (s : ℕ) (a b : Fin m), G.hasWalk (s + 1) a b →
            ∃ z : Fin m, G.hasWalk s a z ∧ G.adj z b = true := fun s => by
          induction s with
          | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, rfl, haz⟩
          | succ s ih => intro a b ⟨z, haz, hzb⟩; obtain ⟨y, hzy, hyb⟩ := ih z b hzb; exact ⟨y, ⟨z, haz, hzy⟩, hyb⟩
        obtain ⟨z, huz, hzw⟩ := hlast (j - 1) u w (by convert hw using 1; omega)
        exact ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff (j - 1) u z).mpr ⟨j - 1, by omega, le_rfl, huz⟩⟩, hzw⟩, hwnF⟩
    have hbd_ge1 : 1 ≤ (s23_outBdry G F).card := hbpos F hF_ne (fun h => hu_notF (h ▸ Finset.mem_univ u))
    have hbd_le2 : (s23_outBdry G F).card ≤ 2 := by rw [hbd_eq]; omega
    have hF_bd_le : F.card + (s23_outBdry G F).card ≤ 3 * j - 1 := by
      have hsplit_k : (G.kOutBall k u).card = (G.kOutBall j u).card + ∑ r ∈ Finset.Icc (j + 1) k, (L r).card := by
        rw [hL_sum k, hL_sum j]
        have hu' : Finset.Icc 1 k = Finset.Icc 1 j ∪ Finset.Icc (j + 1) k := by ext r; simp; omega
        have hdj' : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) k) :=
          Finset.disjoint_left.mpr fun r h1 h2 => by simp at h1 h2; omega
        rw [hu', Finset.sum_union hdj']
      have htail : 3 * (k - j) ≤ ∑ r ∈ Finset.Icc (j + 1) k, (L r).card := by
        have hge : ∀ r ∈ Finset.Icc (j + 1) k, 3 ≤ (L r).card := fun r hr => by
          by_contra hlt
          have hmem : r ∈ small := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩, by omega⟩
          have := Finset.le_max' small r hmem; have := (Finset.mem_Icc.mp hr).1; omega
        have hc : (Finset.Icc (j + 1) k).card = k - j := by rw [Nat.card_Icc]; omega
        calc 3 * (k - j) = ∑ _r ∈ Finset.Icc (j + 1) k, 3 := by rw [Finset.sum_const, smul_eq_mul, hc, mul_comm]
          _ ≤ _ := Finset.sum_le_sum hge
      have hFj : F.card + (s23_outBdry G F).card = (G.kOutBall j u).card := by
        rw [hbd_eq]; have := Finset.card_sdiff_add_card_eq_card (hball_mono (by omega : j - 1 ≤ j))
        change (L j).card + F.card = (G.kOutBall j u).card at this; omega
      have := hall u; omega
    exact ⟨j, hj2, hjk, hF_ne, hu_notF, hF_disj_I, hbd_ge1, hbd_le2, hF_bd_le⟩
  -- Sub-claim `(20)`: combining a minimal `S ⊆ M` (`b(S) ≤ 2`) with `F` from `(19)`!
  have hcombine : ∀ (S : Finset (Fin m)), S.Nonempty → (s23_outBdry G S).card ≤ 2 →
      (∀ S' : Finset (Fin m), S' ⊆ S → S'.Nonempty → S'.card < S.card → 3 ≤ (s23_outBdry G S').card) →
      ∀ u ∈ S, ∃ (j : ℕ) (F : Finset (Fin m)),
        2 ≤ j ∧ j ≤ k ∧ u ∉ F ∧ Disjoint F (G.inNbrs u) ∧
        (s23_outBdry G (S ∪ F)).card ≤ 1 ∧ (F \ S).card ≤ 2 * j - 1 := by
    intro S hSne hSb hSmin u huS
    obtain ⟨j, hj2, hjk, _, hu_notF, hF_disj_I, hFb1, hFb2, hF_sum⟩ := hlast_small u
    let F := G.kOutBall (j - 1) u
    have hS_out_pos : ∀ v ∈ S, ∃ w ∈ S, G.adj v w = true := fun v hv => by
      have hsub : G.outNbrs v \ s23_outBdry G S ⊆ G.outNbrs v ∩ S := fun w hw => by
        obtain ⟨hwO, hwnB⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_inter.mpr ⟨hwO, ?_⟩
        by_contra hwnS; exact hwnB (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, hwO⟩, hwnS⟩)
      have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs v) (s23_outBdry G S)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.outNbrs v) (s₂ := s23_outBdry G S))
      have h3 := Finset.card_le_card hsub
      have h4 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.outNbrs v) (s₂ := S))
      have hdeg : (G.outNbrs v).card = 3 := hreg.1 v
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.outNbrs v ∩ S).card)
      exact ⟨w, (Finset.mem_inter.mp hw).2, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2⟩
    have hpath : ∀ t : ℕ, ∃ p : Fin (t + 1) → Fin m,
        (∀ i, p i ∈ S) ∧ p 0 = u ∧ ∀ i : Fin t, G.adj (p i.castSucc) (p i.succ) = true := fun t => by
      induction t with
      | zero => exact ⟨fun _ => u, fun _ => huS, rfl, fun i => Fin.elim0 i⟩
      | succ t ih =>
          obtain ⟨p, hpS, hp0, hpA⟩ := ih
          obtain ⟨w, hwS, hpw⟩ := hS_out_pos (p (Fin.last t)) (hpS _)
          exact ⟨Fin.snoc p w,
            fun i => Fin.lastCases (by simpa using hwS) (fun r => by simpa using hpS r) i,
            by simpa using hp0,
            fun i => Fin.lastCases (by
              rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last, Fin.snoc_castSucc]; exact hpw)
              (fun r => by rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hpA r) i⟩
    obtain ⟨p, hpS, hp0, hpA⟩ := hpath (j - 1)
    have hwalk_seg : ∀ (a b : ℕ) (_ : a ≤ b) (hb : b ≤ j - 1), G.hasWalk (b - a) (p ⟨a, by omega⟩) (p ⟨b, by omega⟩) := by
      intro a b hab hb
      induction h : b - a generalizing b with
      | zero =>
          have hab_eq : a = b := by omega
          subst hab_eq; rfl
      | succ d ih =>
          have h1 := ih (b - 1) (by omega) (by omega) (by omega)
          have h2 : G.hasWalk 1 (p ⟨b - 1, by omega⟩) (p ⟨b, by omega⟩) :=
            ⟨p ⟨b, by omega⟩, by
              have := hpA ⟨b - 1, by omega⟩
              have hs : (⟨b - 1, by omega⟩ : Fin (j - 1)).succ = ⟨b, by omega⟩ := Fin.ext (by dsimp; omega)
              rwa [hs] at this, rfl⟩
          have h3 := G.hasWalk_trans h1 h2
          convert h3 using 1
    have hpinj : Function.Injective (fun i : Fin (j - 1) => p ⟨i.val + 1, by omega⟩) := fun i1 i2 heq => by
      by_contra hne
      have hbad : ∀ (a b : ℕ) (_ : a < b) (hb : b ≤ j - 1), p ⟨a, by omega⟩ ≠ p ⟨b, by omega⟩ := fun a b hab hb he =>
        hfree ⟨b - a, by omega, by omega, p ⟨a, by omega⟩, he.symm ▸ hwalk_seg a b hab.le hb⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hbad (i1.val + 1) (i2.val + 1) (by omega) (by omega) heq
      · exact hbad (i2.val + 1) (i1.val + 1) (by omega) (by omega) heq.symm
    have hFS_ge : j - 1 ≤ (F ∩ S).card := by
      have himg_sub : (Finset.univ.image fun i : Fin (j - 1) => p ⟨i.val + 1, by omega⟩) ⊆ F ∩ S := fun w hw => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.cumBall_eq_true_iff (j - 1) u _).mpr ⟨i.val + 1, by omega, by omega, ?_⟩⟩, hpS _⟩
        have hw' := hwalk_seg 0 (i.val + 1) (by omega) (by omega)
        rw [Nat.sub_zero, show (⟨0, _⟩ : Fin (j - 1 + 1)) = 0 from rfl, hp0] at hw'; exact hw'
      have hc := Finset.card_le_card himg_sub
      rwa [Finset.card_image_of_injective _ hpinj, Finset.card_fin] at hc
    have hSF_ne : (S ∩ F).Nonempty := Finset.card_pos.mp (by rw [Finset.inter_comm]; omega)
    have hSF_lt : (S ∩ F).card < S.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
        hu_notF (Finset.mem_inter.mp (heq.symm ▸ huS)).2⟩)
    have hSF_b3 : 3 ≤ (s23_outBdry G (S ∩ F)).card := hSmin (S ∩ F) Finset.inter_subset_left hSF_ne hSF_lt
    have hsub := s23_outBdry_submod G S F
    have hU_b1 : (s23_outBdry G (S ∪ F)).card ≤ 1 := by
      change (s23_outBdry G F).card ≤ 2 at hFb2
      change (s23_outBdry G (S ∪ F)).card + (s23_outBdry G (S ∩ F)).card ≤
        (s23_outBdry G S).card + (s23_outBdry G F).card at hsub
      omega
    have hpart := Finset.card_sdiff_add_card_inter F S
    have hFS_le : (F \ S).card ≤ 2 * j - 1 := by
      change F.card + (s23_outBdry G F).card ≤ 3 * j - 1 at hF_sum
      omega
    exact ⟨j, F, hj2, hjk, hu_notF, hF_disj_I, hU_b1, hFS_le⟩
  -- Split into Case 1 (`∃ W, b(W) = 1` with nonempty exterior) and Case 2 (no such `W`).
  by_cases hC1 : ∃ W : Finset (Fin m), W.Nonempty ∧ (s23_outBdry G W).card = 1 ∧
      (Finset.univ \ (W ∪ s23_outBdry G W)).Nonempty
  · -- Case 1: Pick minimum-cardinality such `W`!
    let GoodW : Finset (Finset (Fin m)) := Finset.univ.filter fun W =>
      W.Nonempty ∧ (s23_outBdry G W).card = 1 ∧ (Finset.univ \ (W ∪ s23_outBdry G W)).Nonempty
    obtain ⟨W, hW_mem, hW_min⟩ := Finset.exists_min_image GoodW Finset.card
      (let ⟨W0, h⟩ := hC1; ⟨W0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    obtain ⟨hW_ne, hW_b1, hW_ext⟩ := (Finset.mem_filter.mp hW_mem).2
    -- Clean direct strong-connectivity lemma for `W`: every nonempty proper out-closed `C ⊂ W` fails minimality!
    have hW_no_outclosed : ∀ C : Finset (Fin m), C ⊆ W → C.Nonempty → C ≠ W →
        ¬(∀ x ∈ C, ∀ y ∈ W, G.adj x y = true → y ∈ C) := by
      intro C hCW hCne hCneW hCout
      have hbd_sub : s23_outBdry G C ⊆ s23_outBdry G W := fun y hy => by
        obtain ⟨hyO, hynC⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨x, hxC, hxy⟩ := Finset.mem_biUnion.mp hyO
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hCW hxC, hxy⟩, fun hyW =>
          hynC (hCout x hxC y hyW (Finset.mem_filter.mp hxy).2)⟩
      have hC_nu : C ≠ Finset.univ := fun hu => by
        have := Finset.Subset.antisymm hCW (hu ▸ Finset.subset_univ W); exact hCneW this
      have hCb1 : (s23_outBdry G C).card = 1 := by
        have h1 := hbpos C hCne hC_nu
        have h2 := (Finset.card_le_card hbd_sub).trans_eq hW_b1
        omega
      have hC_ext : (Finset.univ \ (C ∪ s23_outBdry G C)).Nonempty :=
        hW_ext.mono (Finset.sdiff_subset_sdiff Subset.rfl (by
          rw [s23_outClos_eq, s23_outClos_eq]; exact s23_outClos_mono G hCW))
      have hC_good : C ∈ GoodW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCne, hCb1, hC_ext⟩
      have hlt : C.card < W.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCW, hCneW⟩)
      have hle := hW_min C hC_good
      omega
    have hW_ge3 : 3 ≤ W.card := by
      obtain ⟨w, hw⟩ := hW_ne
      have hsub : G.outNbrs w \ s23_outBdry G W ⊆ W.erase w := fun y hy => by
        obtain ⟨hyO, hynB⟩ := Finset.mem_sdiff.mp hy
        have hne : y ≠ w := fun heq => by
          subst heq
          change y ∈ Finset.univ.filter (fun z => G.adj y z = true) at hyO
          simp [G.irrefl] at hyO
        refine Finset.mem_erase.mpr ⟨hne, ?_⟩
        by_contra hynW; exact hynB (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hw, hyO⟩, hynW⟩)
      have h1 := Finset.card_sdiff_add_card_inter (G.outNbrs w) (s23_outBdry G W)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.outNbrs w) (s₂ := s23_outBdry G W))
      have h3 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hw)
      have hd : (G.outNbrs w).card = 3 := hreg.1 w
      rw [hW_b1] at h2; rw [hd] at h1; omega
    -- Pick a minimum-cardinality nonempty `S ⊆ W` with `b(S) ≤ 2`!
    let GoodS : Finset (Finset (Fin m)) := Finset.univ.filter fun S =>
      S ⊆ W ∧ S.Nonempty ∧ (s23_outBdry G S).card ≤ 2
    have hGS_ne : GoodS.Nonempty := by
      obtain ⟨w, hw⟩ := hW_ne
      let S0 := W.erase w
      have hS0_ne : S0.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw]; omega)
      have hS0_bd : s23_outBdry G S0 ⊆ insert w (s23_outBdry G W) := fun y hy => by
        obtain ⟨hyO, hynS0⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨x, hxS0, hxy⟩ := Finset.mem_biUnion.mp hyO
        by_cases hyw : y = w
        · exact Finset.mem_insert.mpr (Or.inl hyw)
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨x, Finset.erase_subset w W hxS0, hxy⟩,
             fun hyW => hynS0 (Finset.mem_erase.mpr ⟨hyw, hyW⟩)⟩)
      have hS0_b2 : (s23_outBdry G S0).card ≤ 2 :=
        ((Finset.card_le_card hS0_bd).trans (Finset.card_insert_le _ _)).trans (by omega)
      exact ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset w W, hS0_ne, hS0_b2⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image GoodS Finset.card hGS_ne
    obtain ⟨hSW, hS_ne, hS_b2⟩ := (Finset.mem_filter.mp hS_mem).2
    have hS_ne_W : S ≠ W := by
      obtain ⟨w, hw⟩ := hW_ne
      let S0 := W.erase w
      have hS0_ne : S0.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw]; omega)
      have hS0_bd : s23_outBdry G S0 ⊆ insert w (s23_outBdry G W) := fun y hy => by
        obtain ⟨hyO, hynS0⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨x, hxS0, hxy⟩ := Finset.mem_biUnion.mp hyO
        by_cases hyw : y = w
        · exact Finset.mem_insert.mpr (Or.inl hyw)
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨x, Finset.erase_subset w W hxS0, hxy⟩,
             fun hyW => hynS0 (Finset.mem_erase.mpr ⟨hyw, hyW⟩)⟩)
      have hS0_good : S0 ∈ GoodS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset w W, hS0_ne,
        ((Finset.card_le_card hS0_bd).trans (Finset.card_insert_le _ _)).trans (by omega)⟩
      have hle := hS_min S0 hS0_good
      intro heq; rw [heq] at hle; rw [Finset.card_erase_of_mem hw] at hle; omega
    -- Since `W \ S` is not out-closed in `W`, there is an arc `z → u` with `z ∈ W \ S` and `u ∈ S`!
    have hWS_ne : (W \ S).Nonempty := Finset.sdiff_nonempty.mpr fun h => hS_ne_W (Finset.Subset.antisymm hSW h)
    have hWS_ne_W : W \ S ≠ W := fun heq => by
      obtain ⟨s0, hs0⟩ := hS_ne
      exact (Finset.mem_sdiff.mp (heq.symm ▸ hSW hs0)).2 hs0
    have hex_arc : ∃ z ∈ W \ S, ∃ u ∈ S, G.adj z u = true := by
      have hnot := hW_no_outclosed (W \ S) Finset.sdiff_subset hWS_ne hWS_ne_W
      push Not at hnot; obtain ⟨z, hz, u, huW, hzu, hunWS⟩ := hnot
      have huS : u ∈ S := by by_contra hn; exact hunWS (Finset.mem_sdiff.mpr ⟨huW, hn⟩)
      exact ⟨z, hz, u, huS, hzu⟩
    obtain ⟨z, hzWS, u, huS, hzu⟩ := hex_arc
    obtain ⟨j, F, _, hjk, _, hF_disj_I, hU_b1, hFS_le⟩ :=
      hcombine S hS_ne hS_b2
        (fun S' hS'S hS'ne hlt => by
          by_contra hb'; push Not at hb'
          have := hS_min S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'S.trans hSW, hS'ne, by omega⟩)
          omega) u huS
    let U := S ∪ F
    have hz_notF : z ∉ F := Finset.disjoint_right.mp hF_disj_I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩)
    have hz_notU : z ∉ U := fun hm => (Finset.mem_union.mp hm).elim (Finset.mem_sdiff.mp hzWS).2 hz_notF
    have hWU_ne : (W ∩ U).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hSW huS, Finset.mem_union_left _ huS⟩⟩
    have hWU_ne_W : W ∩ U ≠ W := fun heq => hz_notU (Finset.mem_inter.mp (heq.symm ▸ (Finset.mem_sdiff.mp hzWS).1)).2
    have hWU_ext : (Finset.univ \ ((W ∩ U) ∪ s23_outBdry G (W ∩ U))).Nonempty :=
      hW_ext.mono (Finset.sdiff_subset_sdiff Subset.rfl (by
        rw [s23_outClos_eq, s23_outClos_eq]; exact s23_outClos_mono G Finset.inter_subset_left))
    have hWU_b2 : 2 ≤ (s23_outBdry G (W ∩ U)).card := by
      have h1 := hbpos (W ∩ U) hWU_ne (fun hu => hWU_ne_W (Finset.Subset.antisymm Finset.inter_subset_left (hu ▸ Finset.subset_univ W)))
      by_contra hlt; have hb1 : (s23_outBdry G (W ∩ U)).card = 1 := by omega
      have hle := hW_min (W ∩ U) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWU_ne, hb1, hWU_ext⟩)
      have hltc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hWU_ne_W⟩)
      omega
    have hsub_WU := s23_outBdry_submod G W U
    have hWU_u0 : (s23_outBdry G (W ∪ U)).card = 0 := by
      change (s23_outBdry G (W ∪ U)).card + (s23_outBdry G (W ∩ U)).card ≤
        (s23_outBdry G W).card + (s23_outBdry G U).card at hsub_WU
      have hU_b1' : (s23_outBdry G U).card ≤ 1 := hU_b1
      rw [hW_b1] at hsub_WU; omega
    have hWU_univ : W ∪ U = Finset.univ := by
      by_contra hne
      have := hbpos (W ∪ U) (hW_ne.mono Finset.subset_union_left) hne; omega
    have hT_sub_FS : Finset.univ \ (W ∪ s23_outBdry G W) ⊆ F \ S := fun x hx => by
      have hx_notW : x ∉ W := fun hw => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hw)
      have hx_U : x ∈ U := by
        have := hWU_univ ▸ Finset.mem_univ x
        exact (Finset.mem_union.mp this).resolve_left hx_notW
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx_U).resolve_left fun hxS => hx_notW (hSW hxS),
        fun hxS => hx_notW (hSW hxS)⟩
    have hT_le := (Finset.card_le_card hT_sub_FS).trans hFS_le
    have hT_gt := threeRegular_qfreeK_exterior_bound hk G hfree hreg W (Or.inl rfl) hW_b1 hW_ext
    change 2 * k - 1 < (Finset.univ \ (W ∪ s23_outBdry G W)).card at hT_gt
    omega
  · -- Case 2: No nonempty `W` has `b(W) = 1` and nonempty exterior!
    push Not at hC1
    have hb1_card : ∀ U : Finset (Fin m), U.Nonempty → (s23_outBdry G U).card ≤ 1 →
        (Finset.univ \ U).card ≤ 1 := fun U hUne hUb => by
      by_cases hUu : U = Finset.univ
      · rw [hUu]; simp
      · have h1 := hbpos U hUne hUu
        have hUb1 : (s23_outBdry G U).card = 1 := by omega
        have hempty : Finset.univ \ (U ∪ s23_outBdry G U) = ∅ := hC1 U hUne hUb1
        have hsub : Finset.univ \ U ⊆ s23_outBdry G U := fun x hx => by
          by_contra hxnB
          exact Finset.notMem_empty x (hempty ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hu => (Finset.mem_union.mp hu).elim (Finset.mem_sdiff.mp hx).2 hxnB⟩)
        exact (Finset.card_le_card hsub).trans_eq hUb1
    -- Pick globally smallest nonempty `S` with `b(S) ≤ 2`!
    let GoodS : Finset (Finset (Fin m)) := Finset.univ.filter fun S =>
      S.Nonempty ∧ (s23_outBdry G S).card ≤ 2
    obtain ⟨j0, _, _, hF0_ne, hu0_notF0, hF0_disj_I, _, hF0_b2, _⟩ := hlast_small ⟨0, hm⟩
    let F0 := G.kOutBall (j0 - 1) ⟨0, hm⟩
    have hF0_good : F0 ∈ GoodS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF0_ne, hF0_b2⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image GoodS Finset.card ⟨F0, hF0_good⟩
    obtain ⟨hS_ne, hS_b2⟩ := (Finset.mem_filter.mp hS_mem).2
    have hF0_le : F0.card + 4 ≤ m := by
      have hdisj : Disjoint F0 (insert ⟨0, hm⟩ (G.inNbrs ⟨0, hm⟩)) :=
        Finset.disjoint_insert_right.mpr ⟨hu0_notF0, hF0_disj_I⟩
      have hu0_notI : (⟨0, hm⟩ : Fin m) ∉ G.inNbrs ⟨0, hm⟩ := fun hm' => by
        have := (Finset.mem_filter.mp hm').2; rw [G.irrefl] at this; cases this
      have hc := Finset.card_le_univ (F0 ∪ insert ⟨0, hm⟩ (G.inNbrs ⟨0, hm⟩))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hu0_notI,
        show (G.inNbrs ⟨0, hm⟩).card = 3 from hreg.2 ⟨0, hm⟩, Fintype.card_fin] at hc; omega
    have hS_le : S.card + 4 ≤ m := by have := hS_min F0 hF0_good; omega
    have hS_ext : (Finset.univ \ (S ∪ s23_outBdry G S)).Nonempty := Finset.card_pos.mp (by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ s23_outBdry G S))
      have hu := Finset.card_union_le S (s23_outBdry G S)
      rw [Finset.card_univ, Fintype.card_fin] at hc; omega)
    have hS_b_eq2 : (s23_outBdry G S).card = 2 := by
      have h1 := hbpos S hS_ne (fun h => by rw [h, Finset.card_univ, Fintype.card_fin] at hS_le; omega)
      by_contra hne2
      have hb1 : (s23_outBdry G S).card = 1 := by omega
      have := hC1 S hS_ne hb1
      exact hS_ext.ne_empty this
    obtain ⟨u, huS⟩ := hS_ne
    obtain ⟨j, F, _, hjk, _, _, hU_b1, hFS_le⟩ :=
      hcombine S ⟨u, huS⟩ hS_b2
        (fun S' _ hS'ne hlt => by
          by_contra hb'; push Not at hb'
          have := hS_min S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'ne, by omega⟩)
          omega) u huS
    have hrem_le1 : (Finset.univ \ (S ∪ F)).card ≤ 1 :=
      hb1_card (S ∪ F) (⟨u, Finset.mem_union_left _ huS⟩) hU_b1
    have hVS_sub : Finset.univ \ S ⊆ (F \ S) ∪ (Finset.univ \ (S ∪ F)) := fun x hx => by
      by_cases hxF : x ∈ F
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxF, (Finset.mem_sdiff.mp hx).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hu => (Finset.mem_union.mp hu).elim (Finset.mem_sdiff.mp hx).2 hxF⟩)
    have hVS_le : (Finset.univ \ S).card ≤ 2 * k :=
      ((Finset.card_le_card hVS_sub).trans (Finset.card_union_le _ _)).trans (by omega)
    have hT_card : (Finset.univ \ (S ∪ s23_outBdry G S)).card + 2 = (Finset.univ \ S).card := by
      have hB_sub : s23_outBdry G S ⊆ Finset.univ \ S := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
      have heq : Finset.univ \ (S ∪ s23_outBdry G S) = (Finset.univ \ S) \ s23_outBdry G S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
      rw [heq, ← hS_b_eq2]; exact Finset.card_sdiff_add_card_eq_card hB_sub
    have hT_gt := threeRegular_qfreeK_exterior_bound hk G hfree hreg S (Or.inr rfl) hS_b_eq2 hS_ext
    change 2 * k - 2 < (Finset.univ \ (S ∪ s23_outBdry G S)).card at hT_gt
    omega

/-- **Astra #2 §5 Reversal Corollary — Unweighted `PB(k)` for ALL `k ≥ 2` on ALL
    Doubly `3`-Regular `QFree(k)` Digraphs!** -/
theorem threeRegular_qfreeK_unweighted_pbK {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular 3) :
    ∃ v : Fin n, k * (D.outNbrs v).card ≤ (D.kInBall k v).card := by
  have hrev_reg : D.rev.DoublyRegular 3 :=
    ⟨fun v => by change (D.rev.outNbrs v).card = 3; rw [D.rev_outNbrs]; exact hreg.2 v,
     fun v => by change (D.rev.inNbrs v).card = 3; rw [D.rev_inNbrs]; exact hreg.1 v⟩
  obtain ⟨v, hv⟩ := threeRegular_qfreeK_exists_kOutBall_ge_threeK hn hk D.rev
    (D.rev_not_hasDirectedCycleLe hfree) hrev_reg
  have hball : D.rev.kOutBall k v = D.kInBall k v := by
    have hr : ∀ (t : ℕ) (a b : Fin n), D.rev.hasWalk t a b ↔ D.hasWalk t b a := fun t => by
      induction t with
      | zero => intro a b; exact ⟨fun h => h.symm, fun h => h.symm⟩
      | succ t ih =>
          intro a b; constructor
          · rintro ⟨w, haw, hwb⟩; exact D.hasWalk_trans ((ih w b).mp hwb) ⟨a, haw, rfl⟩
          · intro hw
            have hlast : ∀ (s : ℕ) (x y : Fin n), D.hasWalk (s + 1) x y →
                ∃ z, D.hasWalk s x z ∧ D.adj z y = true := fun s => by
              induction s with
              | zero => intro x y ⟨z, hxz, hzy⟩; change z = y at hzy; subst z; exact ⟨x, rfl, hxz⟩
              | succ s ihs => intro x y ⟨z, hxz, hzy⟩; obtain ⟨u, hzu, huy⟩ := ihs z y hzy; exact ⟨u, ⟨z, hxz, hzu⟩, huy⟩
            obtain ⟨z, hbz, hza⟩ := hlast t b a hw
            exact ⟨z, hza, (ih z b).mpr hbz⟩
    ext w; simp only [OrientedDigraph.kOutBall, OrientedDigraph.kInBall, Finset.mem_filter,
      Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
    exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => hr t v w
  rw [hball] at hv
  exact ⟨v, by rw [show (D.outNbrs v).card = 3 from hreg.1 v]; linarith⟩

/-! ### Part 2 — Strong-Quadratic Sion `PE` on All Interval Orders, Ferrers `F_m`,
    and All Weighted Crowns (`Astra #2 §2.2–2.4`) -/

/-- Layer-cake helper: a zero-total vector `d` on `S` with nonpositive sum on every up-set
    of `P|S` pairs nonnegatively with every downward-increasing function `f` on `S`. -/
private lemma s23_downward_inc_pairing_nonneg {n : ℕ} (P : OrientedDigraph n)
    (S : Finset (Fin n)) (d f : Fin n → ℝ)
    (hsum0 : ∑ j ∈ S, d j = 0)
    (hup : ∀ U ⊆ S, (∀ x ∈ U, ∀ y ∈ S, P.adj y x = true → y ∈ U) → ∑ j ∈ U, d j ≤ 0)
    (hanti : ∀ x ∈ S, ∀ y ∈ S, P.adj x y = true → f x ≤ f y) :
    0 ≤ ∑ j ∈ S, d j * f j := by
  by_cases hSe : S = ∅
  · subst hSe; simp
  suffices hgen : ∀ (m : ℕ) (g : Fin n → ℝ),
      (∀ x ∈ S, ∀ y ∈ S, P.adj x y = true → g x ≤ g y) →
      (S.image g).card ≤ m → 0 ≤ ∑ j ∈ S, d j * g j from hgen (S.image f).card f hanti le_rfl
  intro m; induction m with
  | zero =>
      intro g _ hc
      have := (Finset.nonempty_iff_ne_empty.mpr hSe).image g
      have := this.card_pos; omega
  | succ m ih =>
      intro g hg hc
      let V := S.image g
      have hVne : V.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hSe).image g
      let c0 := V.max' hVne
      let U := S.filter fun j => g j < c0
      have hU_up : ∀ x ∈ U, ∀ y ∈ S, P.adj y x = true → y ∈ U := fun x hx y hy hyx =>
        Finset.mem_filter.mpr ⟨hy, (hg y hy x (Finset.mem_filter.mp hx).1 hyx).trans_lt (Finset.mem_filter.mp hx).2⟩
      by_cases hUe : U = ∅
      · have hconst : ∀ j ∈ S, g j = c0 := fun j hj => le_antisymm
          (Finset.le_max' V (g j) (Finset.mem_image_of_mem g hj))
          (by by_contra hlt; exact Finset.notMem_empty j (hUe ▸ Finset.mem_filter.mpr ⟨hj, by linarith⟩))
        rw [Finset.sum_congr rfl fun j hj => by rw [hconst j hj], ← Finset.sum_mul, hsum0, zero_mul]
      · let V' := V.erase c0
        have hV'ne : V'.Nonempty := by
          obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
          exact ⟨g j, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne,
            Finset.mem_image_of_mem g (Finset.mem_filter.mp hj).1⟩⟩
        let c1 := V'.max' hV'ne
        have hc1_lt : c1 < c0 := by
          have hm := Finset.max'_mem V' hV'ne
          exact lt_of_le_of_ne (Finset.le_max' V c1 (Finset.mem_erase.mp hm).2) (Finset.mem_erase.mp hm).1
        let g' : Fin n → ℝ := fun j => if j ∈ U then g j - c1 else g j - c0
        have hg_dec : ∀ j : Fin n, g j = c0 - (if j ∈ U then c0 - c1 else 0) + g' j := fun j => by
          dsimp only [g']; split_ifs <;> ring
        have hg'_anti : ∀ x ∈ S, ∀ y ∈ S, P.adj x y = true → g' x ≤ g' y := fun x hx y hy hxy => by
          dsimp only [g']; have hle := hg x hx y hy hxy
          by_cases hxU : x ∈ U
          · by_cases hyU : y ∈ U
            · simp [hxU, hyU]; linarith
            · have hgy : g y = c0 := le_antisymm (Finset.le_max' V (g y) (Finset.mem_image_of_mem g hy))
                (by by_contra h; exact hyU (Finset.mem_filter.mpr ⟨hy, by linarith⟩))
              have hgx : g x ≤ c1 := Finset.le_max' V' (g x)
                (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hxU).2.ne, Finset.mem_image_of_mem g hx⟩)
              simp [hxU, hyU, hgy]; linarith
          · have hyU : y ∉ U := fun hm => hxU (hU_up y hm x hx hxy)
            simp [hxU, hyU]; linarith
        have hg'_card : (S.image g').card ≤ m := by
          have hsub : S.image g' ⊆ V'.image (· - c1) := fun r hr => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
            dsimp only [g']; split_ifs with hjU
            · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
                ⟨(Finset.mem_filter.mp hjU).2.ne, Finset.mem_image_of_mem g hj⟩)
            · have hgj : g j = c0 := le_antisymm (Finset.le_max' V (g j) (Finset.mem_image_of_mem g hj))
                (by by_contra h; exact hjU (Finset.mem_filter.mpr ⟨hj, by linarith⟩))
              rw [hgj, sub_self]
              exact Finset.mem_image.mpr ⟨c1, Finset.max'_mem V' hV'ne, by ring⟩
          have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
          have hc2 := Finset.card_erase_of_mem (Finset.max'_mem V hVne)
          have hVcard_pos := hVne.card_pos; change V.card ≤ m + 1 at hc; change V'.card = V.card - 1 at hc2; omega
        have hsum_eq : ∑ j ∈ S, d j * g j =
            c0 * (∑ j ∈ S, d j) - (c0 - c1) * (∑ j ∈ U, d j) + ∑ j ∈ S, d j * g' j := by
          calc ∑ j ∈ S, d j * g j
              = ∑ j ∈ S, (d j * c0 - (if j ∈ U then d j * (c0 - c1) else 0) + d j * g' j) :=
                  Finset.sum_congr rfl fun j _ => by rw [hg_dec j]; split_ifs <;> ring
            _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_filter,
                  show S.filter (fun j => j ∈ U) = U by ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩]
                ring
        have hstep : 0 ≤ -(c0 - c1) * (∑ j ∈ U, d j) := by
          nlinarith [hup U (Finset.filter_subset _ S) hU_up]
        rw [hsum_eq, hsum0, mul_zero, zero_sub]
        linarith [ih g' hg'_anti hg'_card]

/-- **`Astra #2 §2.2` (Sufficient Row Criterion on Incomparable Pairs — Incl. Explicit SoS Bound `(2)`!):** -/
theorem strongQuadSionPE_of_incomp_row_criterion {n : ℕ} (P : OrientedDigraph n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (s : ℝ) (hs : 1 ≤ s) (M : ℝ)
    (p : Fin n → ℝ) (α : Fin n → Fin n → ℝ)
    (hp_bd : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hp_sum : ∑ i : Fin n, w i * p i = M / (1 + s))
    (heff : ∀ x y : Fin n, P.adj x y = true → p x * (1 - p y) = 0)
    (hα_sym : ∀ i j : Fin n, i ≠ j → P.adj i j = false → P.adj j i = false → α i j = α j i)
    (hα_dec : ∀ i x y : Fin n,
      x ≠ i → P.adj i x = false → P.adj x i = false →
      y ≠ i → P.adj i y = false → P.adj y i = false →
      P.adj x y = true → α i x ≤ α i y)
    (hd_sum0 : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ P.adj i j = false ∧ P.adj j i = false),
        w j * (p j - α i j) = 0)
    (hd_up : ∀ (i : Fin n) (U : Finset (Fin n)),
      U ⊆ Finset.univ.filter (fun j => j ≠ i ∧ P.adj i j = false ∧ P.adj j i = false) →
      (∀ x ∈ U, ∀ y ∈ Finset.univ.filter (fun j => j ≠ i ∧ P.adj i j = false ∧ P.adj j i = false),
        P.adj y x = true → y ∈ U) →
      ∑ j ∈ U, w j * (p j - α i j) ≤ 0) :
    let L := 1 + s
    let r := 1 / L
    let W := ∑ i : Fin n, w i
    let m : Fin n → ℝ := fun i => L * w i * p i
    (∀ i, 0 ≤ m i ∧ m i ≤ L * w i) ∧
    (∑ i, m i = M) ∧
    (∀ U : Finset (Fin n), IsUpSet P U → ∑ i ∈ U, m i ≤ (M / W) * ∑ i ∈ U, w i) ∧
    (∀ C : Matrix (Fin n) (Fin n) ℝ, IsotoneSkewConeR P C →
      0 ≤ -(∑ i : Fin n, ∑ j : Fin n, m i * C i j * w j)) ∧
    ((L ^ 2 / 2) * ∑ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ P.adj i j = false ∧ P.adj j i = false),
        w i * w j * (α i j - r) ^ 2 ≤
      posetQuadQ P w s m - (1 / 2 : ℝ) * (∑ i : Fin n, (m i - w i) ^ 2) +
        (1 / 2 : ℝ) * (M - W) ^ 2) ∧
    ((1 / 2 : ℝ) * (∑ i : Fin n, (m i - w i) ^ 2) - (1 / 2 : ℝ) * (M - W) ^ 2 ≤
      posetQuadQ P w s m) := by
  intro L r W m
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let Ni : Fin n → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => j ≠ i ∧ P.adj i j = false ∧ P.adj j i = false
  have hm_bd : ∀ i, 0 ≤ m i ∧ m i ≤ L * w i := fun i => by
    constructor
    · dsimp [m]; exact mul_nonneg (mul_nonneg hL_pos.le (hw i).le) (hp_bd i).1
    · dsimp [m]; nlinarith [mul_pos hL_pos (hw i), (hp_bd i).2]
  have hm_sum : ∑ i : Fin n, m i = M := by
    have : ∑ i : Fin n, m i = L * ∑ i : Fin n, w i * p i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp [m]; ring
    rw [this, hp_sum]; dsimp [L]; exact mul_div_cancel₀ M hL_pos.ne'
  have hup_dom : ∀ U : Finset (Fin n), IsUpSet P U → ∑ i ∈ U, m i ≤ (M / W) * ∑ i ∈ U, w i := by
    intro U hU
    by_cases hW0 : W = 0
    · have : U = ∅ := by
        by_contra hne; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have := Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
        linarith [hw i]
      subst this; simp
    have hWp : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => (hw i).le) (Ne.symm hW0)
    -- Use `∑_{i} w_i ∑_{j ∈ U ∩ Ni i} w_j (p_j - p_i) ≤ 0`!
    have hinc_le : ∑ j ∈ U, ∑ i ∈ Ni j, w j * w i * (p j - p i) ≤ 0 := by
      have hsplit_in_out : ∑ j ∈ U, ∑ i ∈ Ni j, w j * w i * (p j - p i) =
          ∑ j ∈ U, ∑ i ∈ Ni j \ U, w j * w i * (p j - p i) := by
        have hdiag : ∑ j ∈ U, ∑ i ∈ U ∩ Ni j, w j * w i * (p j - p i) = 0 := by
          have h1 : ∑ j ∈ U, ∑ i ∈ U ∩ Ni j, w j * w i * (p j - p i) =
              ∑ j ∈ U, ∑ i ∈ U, (if i ∈ Ni j then w j * w i * (p j - p i) else 0) :=
            Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_filter]; congr 1
          have hsw : ∑ j ∈ U, ∑ i ∈ U, (if i ∈ Ni j then w j * w i * (p j - p i) else 0) =
              -(∑ j ∈ U, ∑ i ∈ U, (if i ∈ Ni j then w j * w i * (p j - p i) else 0)) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hj : j ∈ Ni i
              · have hni := (Finset.mem_filter.mp hj).2
                have hi : i ∈ Ni j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni.1.symm, hni.2.2, hni.2.1⟩
                rw [ite_eq_left hj, ite_eq_left hi]; ring
              · have hi : i ∉ Ni j := fun hm => by
                  have hni := (Finset.mem_filter.mp hm).2
                  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni.1.symm, hni.2.2, hni.2.1⟩)
                rw [ite_eq_right hj, ite_eq_right hi]; ring
          linarith
        have hsp : ∀ j : Fin n, ∑ i ∈ Ni j, w j * w i * (p j - p i) =
            (∑ i ∈ U ∩ Ni j, w j * w i * (p j - p i)) + ∑ i ∈ Ni j \ U, w j * w i * (p j - p i) := fun j => by
          have hu : (U ∩ Ni j) ∪ (Ni j \ U) = Ni j := by
            ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hd : Disjoint (U ∩ Ni j) (Ni j \ U) := Finset.disjoint_left.mpr fun i h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
          conv_lhs => rw [← hu]
          rw [Finset.sum_union hd]
        rw [Finset.sum_congr rfl fun j _ => hsp j, Finset.sum_add_distrib, hdiag, zero_add]
      rw [hsplit_in_out]
      have hid : ∑ j ∈ U, ∑ i ∈ Ni j \ U, w j * w i * (p j - p i) =
          (∑ i ∈ Finset.univ \ U, w i * ∑ j ∈ U ∩ Ni i, w j * (p j - α i j)) -
          (∑ j ∈ U, w j * ∑ i ∈ Ni j \ U, w i * (p i - α j i)) := by
        have h1 : ∑ j ∈ U, ∑ i ∈ Ni j \ U, w j * w i * (p j - p i) =
            (∑ j ∈ U, ∑ i ∈ Ni j \ U, w i * (w j * (p j - α i j))) -
            (∑ j ∈ U, ∑ i ∈ Ni j \ U, w j * (w i * (p i - α j i))) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi => ?_
          have hni := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
          rw [hα_sym i j hni.1 hni.2.2 hni.2.1]; ring
        rw [h1]; congr 1
        · simp_rw [Finset.mul_sum]
          calc ∑ j ∈ U, ∑ i ∈ Ni j \ U, w i * (w j * (p j - α i j))
              = ∑ j : Fin n, ∑ i : Fin n, (if j ∈ U ∧ i ∈ Ni j \ U then w i * (w j * (p j - α i j)) else 0) := by
                  rw [show (∑ j ∈ U, ∑ i ∈ Ni j \ U, w i * (w j * (p j - α i j))) =
                      ∑ j : Fin n, if j ∈ U then (∑ i ∈ Ni j \ U, w i * (w j * (p j - α i j))) else 0 by
                    rw [← Finset.sum_filter]; simp]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  by_cases hjU : j ∈ U
                  · simp only [hjU, true_and, ↓reduceIte, ← Finset.sum_filter]; congr 1; ext i; simp
                  · simp only [hjU, false_and, ↓reduceIte, Finset.sum_const_zero]
            _ = ∑ i : Fin n, ∑ j : Fin n, (if j ∈ U ∧ i ∈ Ni j \ U then w i * (w j * (p j - α i j)) else 0) := Finset.sum_comm
            _ = ∑ i ∈ Finset.univ \ U, ∑ j ∈ U ∩ Ni i, w i * (w j * (p j - α i j)) := by
                  rw [show (∑ i ∈ Finset.univ \ U, ∑ j ∈ U ∩ Ni i, w i * (w j * (p j - α i j))) =
                      ∑ i : Fin n, if i ∈ Finset.univ \ U then (∑ j ∈ U ∩ Ni i, w i * (w j * (p j - α i j))) else 0 by
                    rw [← Finset.sum_filter]; congr 1; ext i; simp]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hiU : i ∈ U
                  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hiU, not_true_eq_false, ↓reduceIte]
                    exact Finset.sum_eq_zero fun j _ => by simp
                  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hiU, not_false_eq_true, ↓reduceIte]
                    rw [show (∑ j ∈ U ∩ Ni i, w i * (w j * (p j - α i j))) =
                        ∑ j : Fin n, if j ∈ U ∩ Ni i then w i * (w j * (p j - α i j)) else 0 by
                      rw [← Finset.sum_filter]; congr 1; ext j; simp]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    have hiff : (j ∈ U ∧ i ∈ Ni j \ U) ↔ j ∈ U ∩ Ni i := by
                      simp only [Ni, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hiU, not_false_eq_true, and_true]
                      exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2.symm, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2.symm, h4, h3⟩⟩
                    simp only [Finset.mem_sdiff, Finset.mem_inter, hiU, not_false_eq_true, and_true] at hiff ⊢
                    exact if_congr hiff rfl rfl
        · exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hid]
      have hA : ∑ i ∈ Finset.univ \ U, w i * ∑ j ∈ U ∩ Ni i, w j * (p j - α i j) ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i).le
          (hd_up i (U ∩ Ni i) Finset.inter_subset_right fun x hx y hy hyx =>
            Finset.mem_inter.mpr ⟨hU x (Finset.mem_inter.mp hx).1 y hyx, hy⟩)
      have hB : 0 ≤ ∑ j ∈ U, w j * ∑ i ∈ Ni j \ U, w i * (p i - α j i) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (by
          have htot := hd_sum0 j
          have hsp : ∑ i ∈ Ni j, w i * (p i - α j i) =
              (∑ i ∈ U ∩ Ni j, w i * (p i - α j i)) + ∑ i ∈ Ni j \ U, w i * (p i - α j i) := by
            have hu : (U ∩ Ni j) ∪ (Ni j \ U) = Ni j := by
              ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
            have hd : Disjoint (U ∩ Ni j) (Ni j \ U) := Finset.disjoint_left.mpr fun i h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
            conv_lhs => rw [← hu]
            rw [Finset.sum_union hd]
          have hle := hd_up j (U ∩ Ni j) Finset.inter_subset_right fun x hx y hy hyx =>
            Finset.mem_inter.mpr ⟨hU x (Finset.mem_inter.mp hx).1 y hyx, hy⟩
          linarith)
      linarith
    -- Add comparable pairs: internal cancel, boundary has `j > i` so `p_j ≤ p_i` by efficiency!
    have hcomp_le : ∑ j ∈ U, ∑ i : Fin n, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0) ≤ 0 := by
      have hsplit : ∑ j ∈ U, ∑ i : Fin n, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0) =
          (∑ j ∈ U, ∑ i ∈ U, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0)) +
          (∑ j ∈ U, ∑ i ∈ Finset.univ \ U, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        have hu : U ∪ (Finset.univ \ U) = Finset.univ := by ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]; exact em _
        have hd : Disjoint U (Finset.univ \ U) := Finset.disjoint_sdiff
        conv_lhs => rw [← hu]
        rw [Finset.sum_union hd]
      have hint0 : ∑ j ∈ U, ∑ i ∈ U, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0) = 0 := by
        have hsw : ∑ j ∈ U, ∑ i ∈ U, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0) =
            -(∑ j ∈ U, ∑ i ∈ U, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0)) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : P.adj j i = true ∨ P.adj i j = true
          · simp [h, h.symm]; ring
          · simp [h, (show ¬(P.adj i j = true ∨ P.adj j i = true) from fun hc => h hc.symm)]
        linarith
      have hbd_le : ∑ j ∈ U, ∑ i ∈ Finset.univ \ U,
          (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0) ≤ 0 :=
        Finset.sum_nonpos fun j hj => Finset.sum_nonpos fun i hi => by
          split_ifs with hc
          · rcases hc with hji | hij
            · have hp_le : p j ≤ p i := by
                have := heff j i hji
                rcases mul_eq_zero.mp this with h0 | h1
                · rw [h0]; exact (hp_bd i).1
                · rw [show p i = 1 by linarith]; exact (hp_bd j).2
              exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw j).le (hw i).le) (by linarith)
            · exact absurd (hU j hj i hij) (Finset.mem_sdiff.mp hi).2
          · exact le_rfl
      rw [hsplit, hint0, zero_add]; exact hbd_le
    -- Combine incomparable + comparable + diagonal (`= 0`) = `W * ∑_{j ∈ U} w_j (p_j - M/(LW))`!
    have htot_eq : ∑ j ∈ U, ∑ i : Fin n, w j * w i * (p j - p i) =
        (∑ j ∈ U, ∑ i ∈ Ni j, w j * w i * (p j - p i)) +
        ∑ j ∈ U, ∑ i : Fin n, (if P.adj j i = true ∨ P.adj i j = true then w j * w i * (p j - p i) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ∑ i ∈ Ni j, w j * w i * (p j - p i) = ∑ i : Fin n, if i ∈ Ni j then w j * w i * (p j - p i) else 0 by
        rw [← Finset.sum_filter]; congr 1; ext i; simp [Ni], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hji : j = i
      · subst hji; simp [Ni, P.irrefl]
      · by_cases h1 : P.adj j i = true
        · simp [Ni, h1]
        · by_cases h2 : P.adj i j = true
          · simp [Ni, h2]
          · simp [Ni, Ne.symm hji, Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]
    have htot_le : ∑ j ∈ U, ∑ i : Fin n, w j * w i * (p j - p i) ≤ 0 := by linarith
    have htot_val : ∑ j ∈ U, ∑ i : Fin n, w j * w i * (p j - p i) =
        W * (∑ j ∈ U, w j * p j) - (M / L) * (∑ j ∈ U, w j) := by
      have h1 : ∀ j : Fin n, ∑ i : Fin n, w j * w i * (p j - p i) =
          W * (w j * p j) - (∑ i : Fin n, w i * p i) * w j := fun j => by
        rw [show (∑ i : Fin n, w j * w i * (p j - p i)) =
            (∑ i : Fin n, w i * (w j * p j)) - ∑ i : Fin n, (w i * p i) * w j by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring,
          ← Finset.sum_mul, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
    have hU_m : ∑ j ∈ U, m j = L * ∑ j ∈ U, w j * p j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp [m]; ring
    rw [htot_val] at htot_le
    rw [hU_m]
    have hmul : W * (L * ∑ j ∈ U, w j * p j) ≤ M * ∑ j ∈ U, w j := by
      have hcancel : L * (M / L) = M := mul_div_cancel₀ M hL_pos.ne'
      have h1 : L * (W * ∑ j ∈ U, w j * p j - (M / L) * ∑ j ∈ U, w j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hL_pos.le htot_le
      have h2 : W * (L * ∑ j ∈ U, w j * p j) - M * ∑ j ∈ U, w j =
          L * (W * ∑ j ∈ U, w j * p j - (M / L) * ∑ j ∈ U, w j) := by
        calc W * (L * ∑ j ∈ U, w j * p j) - M * ∑ j ∈ U, w j
            = W * (L * ∑ j ∈ U, w j * p j) - (L * (M / L)) * ∑ j ∈ U, w j := by rw [hcancel]
          _ = L * (W * ∑ j ∈ U, w j * p j - (M / L) * ∑ j ∈ U, w j) := by ring
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hWp]; linarith
  have hcone : ∀ C : Matrix (Fin n) (Fin n) ℝ, IsotoneSkewConeR P C →
      0 ≤ -(∑ i : Fin n, ∑ j : Fin n, m i * C i j * w j) := by
    intro C hC
    have hsym_zero : ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * α i j * C i j = 0 := by
      have h1 : ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * α i j * C i j =
          ∑ i : Fin n, ∑ j : Fin n, (if j ∈ Ni i then w i * w j * α i j * C i j else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
      have hsw : ∑ i : Fin n, ∑ j : Fin n, (if j ∈ Ni i then w i * w j * α i j * C i j else 0) =
          -(∑ i : Fin n, ∑ j : Fin n, (if j ∈ Ni i then w i * w j * α i j * C i j else 0)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ Ni i
        · have hni := (Finset.mem_filter.mp hj).2
          have hi : i ∈ Ni j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni.1.symm, hni.2.2, hni.2.1⟩
          simp only [hj, hi, ↓reduceIte]
          rw [hα_sym j i hni.1 hni.2.2 hni.2.1, hC.1 j i]; ring
        · have hi : i ∉ Ni j := fun hm => by
            have hni := (Finset.mem_filter.mp hm).2
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni.1.symm, hni.2.2, hni.2.1⟩)
          simp [hj, hi]
      linarith
    have hexp : -(∑ i : Fin n, ∑ j : Fin n, m i * C i j * w j) =
        L * ∑ i : Fin n, w i * ∑ j ∈ Ni i, (w j * (p j - α i j)) * C i j := by
      have hL1 : -(∑ i : Fin n, ∑ j : Fin n, m i * C i j * w j) =
          L * ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * p j * C i j := by
        have hcomp0 : ∀ i j : Fin n, j ∉ Ni i → m i * C i j * w j = 0 := fun i j hj => by
          simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj
          by_cases hji : j = i
          · subst hji; have h0 : C j j = 0 := by linarith [hC.1 j j]
            rw [h0]; ring
          · by_cases h1 : P.adj i j = true
            · simp [hC.2.1 i j h1]
            · have h2 : P.adj j i = true := by
                by_contra h2; exact absurd (Bool.eq_false_iff.mpr h2) (hj hji (Bool.eq_false_iff.mpr h1))
              have h0 : C i j = 0 := by linarith [hC.1 i j, hC.2.1 j i h2]
              simp [h0]
        calc -(∑ i, ∑ j, m i * C i j * w j)
            = -(∑ i, ∑ j ∈ Ni i, m i * C i j * w j) := by
                congr 1; refine Finset.sum_congr rfl fun i _ =>
                  (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hcomp0 i j hj).symm
          _ = ∑ i, ∑ j ∈ Ni i, L * (w i * w j * p i * C j i) := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
                dsimp [m]; rw [hC.1 i j]; ring
          _ = L * ∑ i, ∑ j ∈ Ni i, w i * w j * p j * C i j := by
                rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
                have hsw : ∑ i : Fin n, ∑ j ∈ Ni i, L * (w i * w j * p i * C j i) =
                    ∑ j : Fin n, ∑ i ∈ Ni j, L * (w i * w j * p i * C j i) := by
                  calc _ = ∑ i : Fin n, ∑ j : Fin n, if j ∈ Ni i then L * (w i * w j * p i * C j i) else 0 :=
                          Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
                    _ = ∑ j : Fin n, ∑ i : Fin n, if j ∈ Ni i then L * (w i * w j * p i * C j i) else 0 := Finset.sum_comm
                    _ = _ := Finset.sum_congr rfl fun j _ => by
                          rw [← Finset.sum_filter]; congr 1; ext i
                          simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
                rw [hsw]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hL1]; congr 1
      have h2 : ∑ i : Fin n, w i * ∑ j ∈ Ni i, (w j * (p j - α i j)) * C i j =
          (∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * p j * C i j) -
          (∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * α i j * C i j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, hsym_zero, sub_zero]
    rw [hexp]
    refine mul_nonneg hL_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le ?_)
    exact s23_downward_inc_pairing_nonneg P (Ni i) (fun j => w j * (p j - α i j)) (fun j => C i j)
      (hd_sum0 i) (hd_up i) fun x hx y hy hxy => by
        have hnx := (Finset.mem_filter.mp hx).2
        have hny := (Finset.mem_filter.mp hy).2
        have h := hC.2.2 x y i hxy hnx.1.symm hny.1.symm hnx.2.2 hnx.2.1 hny.2.2 hny.2.1
        rw [hC.1 x i, hC.1 y i] at h; linarith
  -- Strong quadratic SoS lower bound `(2)`!
  have hsos : (L ^ 2 / 2) * ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (α i j - r) ^ 2 ≤
      posetQuadQ P w s m - (1 / 2 : ℝ) * (∑ i : Fin n, (m i - w i) ^ 2) +
        (1 / 2 : ℝ) * (M - W) ^ 2 := by
    have hid := strongQuadratic_universal_identity P w hw s m
    dsimp only at hid
    have hsq_eq : ∑ i : Fin n, (m i - w i) ^ 2 = ∑ i : Fin n, (w i - m i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hcmp0 : ∑ x : Fin n, ∑ y : Fin n,
        (if P.adj x y = true then w x * w y * (m x / w x) * (1 + s - m y / w y) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        split_ifs with hxy
        · have hx : m x / w x = L * p x := by dsimp [m]; field_simp [(hw x).ne']
          have hy : m y / w y = L * p y := by dsimp [m]; field_simp [(hw y).ne']
          rw [hx, hy, show 1 + s = L from rfl]
          calc w x * w y * (L * p x) * (L - L * p y)
              = w x * w y * L ^ 2 * (p x * (1 - p y)) := by ring
            _ = 0 := by rw [heff x y hxy, mul_zero]
        · rfl
    have hinc_eq : ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ j ∧ P.adj i j = false ∧ P.adj j i = false then (w i - m i) * (w j - m j) else 0) =
        L ^ 2 * ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (p i - r) * (p j - r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter (s := Finset.univ)]
      have hf : Finset.univ.filter (fun j => i ≠ j ∧ P.adj i j = false ∧ P.adj j i = false) = Ni i := by
        ext j; simp [Ni, ne_comm]
      rw [hf]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [m, r]; field_simp [hL_pos.ne']; ring
    have hstep1 : ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (p i - r) * (p j - r) =
        ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (p i - r) * (α i j - r) :=
      Finset.sum_congr rfl fun i _ => by
        have h0 : ∑ j ∈ Ni i, w j * (p j - α i j) = 0 := hd_sum0 i
        have hsub : (∑ j ∈ Ni i, w i * w j * (p i - r) * (p j - r)) -
            (∑ j ∈ Ni i, w i * w j * (p i - r) * (α i j - r)) =
            w i * (p i - r) * ∑ j ∈ Ni i, w j * (p j - α i j) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h0, mul_zero] at hsub; linarith
    have hstep2 : ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (α i j - r) ^ 2 ≤
        ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (p i - r) * (α i j - r) := by
      have hsw : ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (p i - r) * (α i j - r) =
          ∑ j : Fin n, ∑ i ∈ Ni j, w j * w i * (p i - r) * (α j i - r) := by
        calc _ = ∑ i : Fin n, ∑ j : Fin n, if j ∈ Ni i then w i * w j * (p i - r) * (α i j - r) else 0 :=
                Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
          _ = ∑ j : Fin n, ∑ i : Fin n, if j ∈ Ni i then w i * w j * (p i - r) * (α i j - r) else 0 := Finset.sum_comm
          _ = ∑ j : Fin n, ∑ i : Fin n, if i ∈ Ni j then w j * w i * (p i - r) * (α j i - r) else 0 :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                  by_cases hj : j ∈ Ni i
                  · have hni := (Finset.mem_filter.mp hj).2
                    have hi : i ∈ Ni j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni.1.symm, hni.2.2, hni.2.1⟩
                    rw [ite_eq_left hj, ite_eq_left hi, hα_sym i j hni.1.symm hni.2.1 hni.2.2]; ring
                  · have hi : i ∉ Ni j := fun hm => by
                      have hni := (Finset.mem_filter.mp hm).2
                      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni.1.symm, hni.2.2, hni.2.1⟩)
                    rw [ite_eq_right hj, ite_eq_right hi]
          _ = _ := Finset.sum_congr rfl fun j _ => by
                rw [← Finset.sum_filter]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiff_nn : 0 ≤ ∑ j : Fin n, w j * ∑ i ∈ Ni j, (w i * (p i - α j i)) * (α j i - r) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
          (s23_downward_inc_pairing_nonneg P (Ni j) (fun i => w i * (p i - α j i)) (fun i => α j i - r)
            (hd_sum0 j) (hd_up j) fun x hx y hy hxy => by
              have hnx := (Finset.mem_filter.mp hx).2; have hny := (Finset.mem_filter.mp hy).2
              linarith [hα_dec j x y hnx.1 hnx.2.1 hnx.2.2 hny.1 hny.2.1 hny.2.2 hxy])
      have heq_diff : (∑ j : Fin n, ∑ i ∈ Ni j, w j * w i * (p i - r) * (α j i - r)) -
          (∑ j : Fin n, ∑ i ∈ Ni j, w j * w i * (α j i - r) ^ 2) =
          ∑ j : Fin n, w j * ∑ i ∈ Ni j, (w i * (p i - α j i)) * (α j i - r) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hL2_nn : 0 ≤ L ^ 2 / 2 := by positivity
    rw [hsq_eq]; rw [hm_sum, hcmp0, sub_zero, hinc_eq, hstep1] at hid
    nlinarith
  have hsq_nn : 0 ≤ (L ^ 2 / 2) * ∑ i : Fin n, ∑ j ∈ Ni i, w i * w j * (α i j - r) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw i).le (hw j).le) (sq_nonneg _))
  exact ⟨hm_bd, hm_sum, hup_dom, hcone, hsos, by linarith⟩

/-- Finite interval order predicate: `x ≻ y ↔ b y < a x` for closed intervals `[a i, b i]`. -/
def IsIntervalOrder {n : ℕ} (P : OrientedDigraph n) : Prop :=
  ∃ a b : Fin n → ℕ, (∀ i : Fin n, a i ≤ b i) ∧
    ∀ x y : Fin n, P.adj x y = decide (b y < a x)

private def intUpd (a b : ℕ) (J : ℕ × ℕ) : ℕ × ℕ :=
  if max J.1 a ≤ min J.2 b then (max J.1 a, min J.2 b) else J

private lemma intUpd_sub {a b : ℕ} {J : ℕ × ℕ} (hJ : J.1 ≤ J.2) :
    J.1 ≤ (intUpd a b J).1 ∧ (intUpd a b J).1 ≤ (intUpd a b J).2 ∧ (intUpd a b J).2 ≤ J.2 := by
  unfold intUpd; split_ifs with h <;> omega

private lemma intUpd_lt_of_ne {a b : ℕ} {J : ℕ × ℕ} (hJ : J.1 ≤ J.2) (hne : intUpd a b J ≠ J) :
    (intUpd a b J).2 - (intUpd a b J).1 < J.2 - J.1 := by
  unfold intUpd at hne ⊢; split_ifs at hne ⊢ with h
  · have : max J.1 a ≠ J.1 ∨ min J.2 b ≠ J.2 := by
      by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
    omega
  · exact absurd rfl hne

private lemma intUpd_mono {a b : ℕ} {J K : ℕ × ℕ} (hJ : J.1 ≤ J.2) (hK : K.1 ≤ K.2)
    (h1 : J.1 ≤ K.1) (h2 : J.2 ≤ K.2) :
    (intUpd a b J).1 ≤ (intUpd a b K).1 ∧ (intUpd a b J).2 ≤ (intUpd a b K).2 := by
  unfold intUpd; split_ifs <;> omega

/-- **`Astra #2 §2.3` (Strong-Quadratic Sion `PE` on ALL Finite Interval Orders!):**
    15-line Markov-operator harmonic function `H(J)` + coordinatewise monotonicity +
    Helly commutator `T_B T_U H ≥ T_U T_B H`! -/
theorem strongQuadSionPE_intervalOrder {n : ℕ} (P : OrientedDigraph n) (hInt : IsIntervalOrder P) :
    StrongQuadSionPE P := by
  obtain ⟨a, b, hab, hadj⟩ := hInt
  intro w hw s hs M hM0 hMle
  by_cases hn0 : n = 0
  · subst hn0
    have hM0' : M = 0 := by simp at hMle; linarith
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hM0'],
      fun _ _ => by simp [hM0', Finset.sum_eq_zero fun i _ => Fin.elim0 i], fun _ _ => by simp, by simp [posetQuadQ, hM0']⟩
  let L : ℝ := 1 + s
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let W : ℝ := ∑ i : Fin n, w i
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let μ : ℝ := M / (L * W)
  have hμ0 : 0 ≤ μ := div_nonneg hM0 (mul_pos hL_pos hW_pos).le
  have hμ1 : μ ≤ 1 := by dsimp [μ]; rw [div_le_one (mul_pos hL_pos hW_pos)]; exact hMle
  let T : Fin n → ℕ × ℕ → ℕ × ℕ := fun i J => intUpd (a i) (b i) J
  let moved : ℕ × ℕ → Finset (Fin n) := fun J => Finset.univ.filter fun i => T i J ≠ J
  let Wmov : ℕ × ℕ → ℝ := fun J => ∑ i ∈ moved J, w i
  -- Define `H g J` by well-founded recursion on `J.2 - J.1`!
  let H : (ℕ → ℝ) → ℕ × ℕ → ℝ := fun g =>
    WellFounded.fix (InvImage.wf (fun J : ℕ × ℕ => J.2 - J.1) wellFounded_lt) fun J rec =>
      if hJ : J.1 ≤ J.2 then
        if hne : (moved J).Nonempty then
          (∑ i : Fin n, if hi : T i J ≠ J then
            w i * rec (T i J) (intUpd_lt_of_ne hJ hi) else 0) / Wmov J
        else g J.1
      else 0
  have H_eq : ∀ (g : ℕ → ℝ) (J : ℕ × ℕ), J.1 ≤ J.2 →
      H g J = if (moved J).Nonempty then (∑ i ∈ moved J, w i * H g (T i J)) / Wmov J else g J.1 := by
    intro g J hJ
    conv_lhs => unfold H; rw [WellFounded.fix_eq]
    dsimp only; rw [dite_eq_left hJ]; split_ifs with hne
    · congr 1
      calc (∑ i : Fin n, if hi : T i J ≠ J then
              w i * WellFounded.fix (InvImage.wf (fun J : ℕ × ℕ => J.2 - J.1) wellFounded_lt)
                (fun J rec =>
                  if hJ : J.1 ≤ J.2 then
                    if hne : (moved J).Nonempty then
                      (∑ i : Fin n, if hi : T i J ≠ J then
                        w i * rec (T i J) (intUpd_lt_of_ne hJ hi) else 0) / Wmov J
                    else g J.1
                  else 0) (T i J)
            else 0)
          = ∑ i : Fin n, if T i J ≠ J then w i * H g (T i J) else 0 :=
              Finset.sum_congr rfl fun i _ => by
                by_cases hti : T i J ≠ J
                · rw [dite_eq_left hti, ite_eq_left hti]
                · rw [dite_eq_right hti, ite_eq_right hti]
        _ = ∑ i ∈ moved J, w i * H g (T i J) := (Finset.sum_filter _ _).symm
    · rfl
  -- Property 1: Harmonic equation `∑ i, w i * H g (T i J) = W * H g J`!
  have H_harm : ∀ (g : ℕ → ℝ) (J : ℕ × ℕ), J.1 ≤ J.2 →
      ∑ i : Fin n, w i * H g (T i J) = W * H g J := fun g J hJ => by
    by_cases hne : (moved J).Nonempty
    · have hWp : 0 < Wmov J := Finset.sum_pos (fun i _ => hw i) hne
      have hHeq : Wmov J * H g J = ∑ i ∈ moved J, w i * H g (T i J) := by
        rw [H_eq g J hJ, ite_eq_left hne]; exact mul_div_cancel₀ _ hWp.ne'
      have hsp : ∑ i : Fin n, w i * H g (T i J) =
          (∑ i ∈ moved J, w i * H g (T i J)) + ∑ i ∈ Finset.univ \ moved J, w i * H g J := by
        have hu : moved J ∪ (Finset.univ \ moved J) = Finset.univ := by ext i; simp
        conv_lhs => rw [← hu]
        rw [Finset.sum_union Finset.disjoint_sdiff]; congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hfix : T i J = J := by
          by_contra h; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [hfix]
      have hWsp : W = Wmov J + ∑ i ∈ Finset.univ \ moved J, w i := by
        have hu : moved J ∪ (Finset.univ \ moved J) = Finset.univ := by ext i; simp
        dsimp only [W, Wmov]; conv_lhs => rw [← hu]
        exact Finset.sum_union Finset.disjoint_sdiff
      rw [hsp, ← hHeq, ← Finset.sum_mul, hWsp]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hfix : ∀ i : Fin n, T i J = J := fun i => by
        by_contra h; exact Finset.notMem_empty i (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp_rw [hfix, ← Finset.sum_mul]; rfl
  -- Property 2: Bounds `0 ≤ g ≤ 1 ⇒ 0 ≤ H g J ≤ 1`!
  have H_bd : ∀ (g : ℕ → ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      ∀ (J : ℕ × ℕ), J.1 ≤ J.2 → 0 ≤ H g J ∧ H g J ≤ 1 := fun g hg => by
    intro J; induction hsz : J.2 - J.1 using Nat.strongRecOn generalizing J with
    | ind d ih =>
        intro hJ; rw [H_eq g J hJ]; split_ifs with hne
        · have hWp : 0 < Wmov J := Finset.sum_pos (fun i _ => hw i) hne
          constructor
          · exact div_nonneg (Finset.sum_nonneg fun i hi =>
              mul_nonneg (hw i).le (ih _ (hsz ▸ intUpd_lt_of_ne (a := a i) (b := b i) hJ (Finset.mem_filter.mp hi).2)
                (T i J) rfl (intUpd_sub (a := a i) (b := b i) hJ).2.1).1) hWp.le
          · rw [div_le_one hWp]
            exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (ih _ (hsz ▸ intUpd_lt_of_ne (a := a i) (b := b i) hJ (Finset.mem_filter.mp hi).2)
                (T i J) rfl (intUpd_sub (a := a i) (b := b i) hJ).2.1).2 (hw i).le).trans_eq (by simp [Wmov])
        · exact hg J.1
  -- Property 3: Coordinatewise monotonicity!
  have H_mono : ∀ (g : ℕ → ℝ), (∀ x y, x ≤ y → g y ≤ g x) →
      ∀ (J K : ℕ × ℕ), J.1 ≤ J.2 → K.1 ≤ K.2 → J.1 ≤ K.1 → J.2 ≤ K.2 → H g K ≤ H g J := fun g hg => by
    intro J K; induction hsz : (J.2 - J.1) + (K.2 - K.1) using Nat.strongRecOn generalizing J K with
    | ind d ih =>
        intro hJ hK h1 h2
        let act := moved J ∪ moved K
        by_cases hne : act.Nonempty
        · have hWp : 0 < ∑ i ∈ act, w i := Finset.sum_pos (fun i _ => hw i) hne
          have hsum_eq : (∑ i ∈ act, w i) * (H g J - H g K) =
              ∑ i ∈ act, w i * (H g (T i J) - H g (T i K)) := by
            have hJ0 : ∑ i : Fin n, w i * (H g J - H g (T i J)) = 0 := by
              have h := H_harm g J hJ
              have : ∑ i, w i * (H g J - H g (T i J)) = W * H g J - ∑ i, w i * H g (T i J) := by
                rw [show ∑ i, w i * (H g J - H g (T i J)) = (∑ i, w i * H g J) - ∑ i, w i * H g (T i J) by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring,
                  ← Finset.sum_mul]
              linarith
            have hK0 : ∑ i : Fin n, w i * (H g K - H g (T i K)) = 0 := by
              have h := H_harm g K hK
              have : ∑ i, w i * (H g K - H g (T i K)) = W * H g K - ∑ i, w i * H g (T i K) := by
                rw [show ∑ i, w i * (H g K - H g (T i K)) = (∑ i, w i * H g K) - ∑ i, w i * H g (T i K) by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring,
                  ← Finset.sum_mul]
              linarith
            have hdiff : ∑ i : Fin n, w i * ((H g J - H g K) - (H g (T i J) - H g (T i K))) = 0 := by
              rw [show ∑ i, w i * ((H g J - H g K) - (H g (T i J) - H g (T i K))) =
                  (∑ i, w i * (H g J - H g (T i J))) - ∑ i, w i * (H g K - H g (T i K)) by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
              linarith
            rw [← Finset.sum_subset (Finset.subset_univ act) fun i _ hnot => by
              have h1f : T i J = J := by
                by_contra h; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              have h2f : T i K = K := by
                by_contra h; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
              rw [h1f, h2f]; ring] at hdiff
            have : ∑ i ∈ act, w i * ((H g J - H g K) - (H g (T i J) - H g (T i K))) =
                (∑ i ∈ act, w i) * (H g J - H g K) - ∑ i ∈ act, w i * (H g (T i J) - H g (T i K)) := by
              rw [show ∑ i ∈ act, w i * ((H g J - H g K) - (H g (T i J) - H g (T i K))) =
                  (∑ i ∈ act, w i * (H g J - H g K)) - ∑ i ∈ act, w i * (H g (T i J) - H g (T i K)) by
                rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring,
                ← Finset.sum_mul]
            linarith
          have hnn : 0 ≤ ∑ i ∈ act, w i * (H g (T i J) - H g (T i K)) :=
            Finset.sum_nonneg fun i hi => mul_nonneg (hw i).le (sub_nonneg.mpr (by
              have hlt : ((T i J).2 - (T i J).1) + ((T i K).2 - (T i K).1) < d := by
                rcases Finset.mem_union.mp hi with hmJ | hmK
                · have h1' := intUpd_lt_of_ne (a := a i) (b := b i) hJ (Finset.mem_filter.mp hmJ).2
                  have h2' := intUpd_sub (a := a i) (b := b i) hK
                  change (T i J).2 - (T i J).1 < J.2 - J.1 at h1'
                  change K.1 ≤ (T i K).1 ∧ (T i K).1 ≤ (T i K).2 ∧ (T i K).2 ≤ K.2 at h2'
                  omega
                · have h1' := intUpd_sub (a := a i) (b := b i) hJ
                  have h2' := intUpd_lt_of_ne (a := a i) (b := b i) hK (Finset.mem_filter.mp hmK).2
                  change J.1 ≤ (T i J).1 ∧ (T i J).1 ≤ (T i J).2 ∧ (T i J).2 ≤ J.2 at h1'
                  change (T i K).2 - (T i K).1 < K.2 - K.1 at h2'
                  omega
              have hm := intUpd_mono (a := a i) (b := b i) hJ hK h1 h2
              exact ih _ hlt (T i J) (T i K) rfl (intUpd_sub (a := a i) (b := b i) hJ).2.1
                (intUpd_sub (a := a i) (b := b i) hK).2.1 hm.1 hm.2))
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hJe : ¬(moved J).Nonempty := fun hm =>
            let ⟨i, hi⟩ := hm; Finset.notMem_empty i (hne ▸ Finset.mem_union_left _ hi)
          have hKe : ¬(moved K).Nonempty := fun hm =>
            let ⟨i, hi⟩ := hm; Finset.notMem_empty i (hne ▸ Finset.mem_union_right _ hi)
          rw [H_eq g J hJ, H_eq g K hK, ite_eq_right hJe, ite_eq_right hKe]
          exact hg J.1 K.1 h1
  -- Property 4: Linearity in `g`!
  have H_aff : ∀ (g0 g1 : ℕ → ℝ) (t : ℝ) (J : ℕ × ℕ), J.1 ≤ J.2 →
      H (fun x => (1 - t) * g0 x + t * g1 x) J = (1 - t) * H g0 J + t * H g1 J := by
    intro g0 g1 t J; induction hsz : J.2 - J.1 using Nat.strongRecOn generalizing J with
    | ind d ih =>
        intro hJ; rw [H_eq (fun x => (1 - t) * g0 x + t * g1 x) J hJ, H_eq g0 J hJ, H_eq g1 J hJ]; split_ifs with hne
        · have hsum : ∑ i ∈ moved J, w i * H (fun x => (1 - t) * g0 x + t * g1 x) (T i J) =
              (1 - t) * (∑ i ∈ moved J, w i * H g0 (T i J)) + t * (∑ i ∈ moved J, w i * H g1 (T i J)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [ih _ (hsz ▸ intUpd_lt_of_ne (a := a i) (b := b i) hJ (Finset.mem_filter.mp hi).2) (T i J) rfl (intUpd_sub (a := a i) (b := b i) hJ).2.1]
            ring
          rw [hsum]; ring
        · rfl
  -- Property 5: Constant boundary values on `[0, D]`!
  let D : ℕ := Finset.univ.sup b
  have H_const : ∀ (g : ℕ → ℝ) (c : ℝ) (J : ℕ × ℕ), J.1 ≤ J.2 →
      (∀ x, J.1 ≤ x → x ≤ J.2 → g x = c) → H g J = c := fun g c => by
    intro J; induction hsz : J.2 - J.1 using Nat.strongRecOn generalizing J with
    | ind d ih =>
        intro hJ hg; rw [H_eq g J hJ]; split_ifs with hne
        · have hWp : 0 < Wmov J := Finset.sum_pos (fun i _ => hw i) hne
          have hsum : ∑ i ∈ moved J, w i * H g (T i J) = ∑ i ∈ moved J, w i * c :=
            Finset.sum_congr rfl fun i hi => by
              have hs := intUpd_sub (a := a i) (b := b i) hJ
              have hlt := hsz ▸ intUpd_lt_of_ne (a := a i) (b := b i) hJ (Finset.mem_filter.mp hi).2
              rw [ih _ hlt (T i J) rfl hs.2.1 (fun x h1 h2 => hg x (hs.1.trans h1) (h2.trans hs.2.2))]
          rw [hsum, ← Finset.sum_mul]; exact mul_div_cancel_left₀ c hWp.ne'
        · exact hg J.1 le_rfl hJ
  -- Property 6: Mass sweep using `g_{k, t}(x) := if x < k then 1 else if x = k then t else 0`!
  let gk : ℕ → ℝ → ℕ → ℝ := fun k t x => if x < k then 1 else if x = k then t else 0
  have hgk_bd : ∀ k t, 0 ≤ t → t ≤ 1 → ∀ x, 0 ≤ gk k t x ∧ gk k t x ≤ 1 := fun k t h0 h1 x => by
    dsimp [gk]; split_ifs <;> constructor <;> linarith
  have hgk_dec : ∀ k t, 0 ≤ t → t ≤ 1 → ∀ x y, x ≤ y → gk k t y ≤ gk k t x := fun k t h0 h1 x y hxy => by
    dsimp [gk]; split_ifs <;> first | linarith | omega
  let mass : ℕ → ℝ → ℝ := fun k t => ∑ i : Fin n, w i * H (gk k t) (a i, b i)
  have hmass_0 : mass 0 0 = 0 := Finset.sum_eq_zero fun i _ => by
    rw [H_const (gk 0 0) 0 (a i, b i) (hab i) (fun x _ _ => by simp [gk])]; ring
  have hmass_D1 : mass D 1 = W := Finset.sum_congr rfl fun i _ => by
    rw [H_const (gk D 1) 1 (a i, b i) (hab i) (fun x _ h2 => by
      have hbi : b i ≤ D := Finset.le_sup (f := b) (Finset.mem_univ i)
      dsimp [gk]; split_ifs <;> first | rfl | omega)]; ring
  have hmass_step : ∀ k : ℕ, mass k 1 = mass (k + 1) 0 := fun k => by
    have heq : gk k 1 = gk (k + 1) 0 := funext fun x => by
      dsimp [gk]; split_ifs <;> first | rfl | omega
    simp [mass, heq]
  have hex_kt : ∃ k : ℕ, k ≤ D ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ mass k t = μ * W := by
    have hfind : ∀ m : ℕ, mass m 1 ≥ μ * W →
        ∃ k : ℕ, k ≤ m ∧ mass k 0 ≤ μ * W ∧ μ * W ≤ mass k 1 := fun m => by
      induction m with
      | zero => intro h; exact ⟨0, le_rfl, by linarith [hmass_0, mul_nonneg hμ0 hW_pos.le], h⟩
      | succ m ih =>
          intro h
          by_cases hle : μ * W ≤ mass m 1
          · obtain ⟨k, hkm, h1, h2⟩ := ih hle; exact ⟨k, by omega, h1, h2⟩
          · push Not at hle; exact ⟨m + 1, le_rfl, by rw [← hmass_step]; exact hle.le, h⟩
    have htop : μ * W ≤ mass D 1 := by rw [hmass_D1]; nlinarith
    obtain ⟨k, hkD, hlo, hhi⟩ := hfind D htop
    have haff : ∀ t : ℝ, mass k t = (1 - t) * mass k 0 + t * mass k 1 := fun t => by
      have hgk_aff : gk k t = fun x => (1 - t) * gk k 0 x + t * gk k 1 x := funext fun x => by
        dsimp [gk]; split_ifs <;> ring
      dsimp only [mass]; rw [hgk_aff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [H_aff (gk k 0) (gk k 1) t (a i, b i) (hab i)]; ring
    by_cases heq : mass k 0 = mass k 1
    · exact ⟨k, hkD, 0, le_rfl, zero_le_one, by linarith⟩
    · have hlt : mass k 0 < mass k 1 := lt_of_le_of_ne (by linarith) heq
      let t := (μ * W - mass k 0) / (mass k 1 - mass k 0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by linarith)]; linarith
      refine ⟨k, hkD, t, ht0, ht1, ?_⟩
      rw [haff t]; dsimp [t]; field_simp [(by linarith : mass k 1 - mass k 0 ≠ 0)]; ring
  obtain ⟨k0, _, t0, ht0, ht1, hmass_eq⟩ := hex_kt
  let g := gk k0 t0
  have hg_bd := hgk_bd k0 t0 ht0 ht1
  have hg_dec := hgk_dec k0 t0 ht0 ht1
  let p : Fin n → ℝ := fun i => H g (a i, b i)
  let α : Fin n → Fin n → ℝ := fun i j =>
    p i + p j - H g (max (a i) (a j), min (b i) (b j))
  have hincomp_ne : ∀ i j : Fin n, P.adj i j = false → P.adj j i = false →
      max (a i) (a j) ≤ min (b i) (b j) := fun i j h1 h2 => by
    rw [hadj] at h1 h2; simp only [decide_eq_false_iff_not, not_lt] at h1 h2
    have := hab i; have := hab j; omega
  -- Verify ALL row criterion hypotheses of `§2.2`!
  have hres := strongQuadSionPE_of_incomp_row_criterion P w hw s hs M p α
    (fun i => H_bd g hg_bd (a i, b i) (hab i))
    (by
      have heq : μ * W = M / (1 + s) := by dsimp [μ, L]; field_simp [hW_pos.ne', hL_pos.ne']
      exact hmass_eq.trans heq)
    (fun x y hxy => by
      rw [hadj, decide_eq_true_eq] at hxy
      by_cases hkx : k0 < a x
      · have hx0 : p x = 0 := H_const g 0 (a x, b x) (hab x) fun r h1 _ => by
          dsimp [g, gk]; split_ifs <;> first | rfl | omega
        rw [hx0, zero_mul]
      · have hy1 : p y = 1 := H_const g 1 (a y, b y) (hab y) fun r _ h2 => by
          dsimp [g, gk]; split_ifs <;> first | rfl | omega
        rw [hy1]; ring)
    (fun i j _ _ _ => by dsimp [α]; rw [max_comm, min_comm]; ring)
    (fun i x y _ hix hxi _ hiy hyi hxy => by
      have hne_ix := hincomp_ne i x hix hxi
      have hne_iy := hincomp_ne i y hiy hyi
      rw [hadj, decide_eq_true_eq] at hxy
      have h1 : H g (a x, b x) ≤ H g (max (a i) (a x), min (b i) (b x)) :=
        H_mono g hg_dec _ _ hne_ix (hab x) (by omega) (by omega)
      have h2 : H g (max (a i) (a y), min (b i) (b y)) ≤ H g (a y, b y) :=
        H_mono g hg_dec _ _ (hab y) hne_iy (by omega) (by omega)
      dsimp [α]; linarith)
    (fun i => by
      let Ni := Finset.univ.filter fun j => j ≠ i ∧ P.adj i j = false ∧ P.adj j i = false
      have hfix : ∀ j : Fin n, j ∉ Ni → T j (a i, b i) = (a i, b i) := fun j hj => by
        simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj
        by_cases hji : j = i
        · subst hji; simp [T, intUpd, hab j]
        · by_cases h1 : P.adj i j = true
          · rw [hadj, decide_eq_true_eq] at h1
            dsimp [T, intUpd]; have := hab i; have := hab j
            rw [ite_eq_right (by omega)]
          · have h2 : P.adj j i = true := by
              by_contra h2; exact absurd (Bool.eq_false_iff.mpr h2) (hj hji (Bool.eq_false_iff.mpr h1))
            rw [hadj, decide_eq_true_eq] at h2
            dsimp [T, intUpd]; have := hab i; have := hab j
            rw [ite_eq_right (by omega)]
      have hharm := H_harm g (a i, b i) (hab i)
      have hsp : ∑ j : Fin n, w j * (H g (T j (a i, b i)) - p i) = 0 := by
        rw [show ∑ j : Fin n, w j * (H g (T j (a i, b i)) - p i) =
            (∑ j : Fin n, w j * H g (T j (a i, b i))) - W * p i by
          rw [show (∑ j : Fin n, w j * (H g (T j (a i, b i)) - p i)) =
              (∑ j : Fin n, w j * H g (T j (a i, b i))) - ∑ j : Fin n, w j * p i by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring,
            ← Finset.sum_mul]]
        exact sub_eq_zero.mpr hharm
      rw [← Finset.sum_subset (Finset.subset_univ Ni) fun j _ hj => by rw [hfix j hj]; ring] at hsp
      rw [← hsp]; refine Finset.sum_congr rfl fun j hj => ?_
      have hnj := (Finset.mem_filter.mp hj).2
      have hne := hincomp_ne i j hnj.2.1 hnj.2.2
      have hTj : T j (a i, b i) = (max (a i) (a j), min (b i) (b j)) := by
        dsimp [T, intUpd]; rw [ite_eq_left hne]
      rw [hTj]; dsimp [α]; ring)
    (fun i U hU_sub hU_up => by
      let Ni := Finset.univ.filter fun j => j ≠ i ∧ P.adj i j = false ∧ P.adj j i = false
      let B := Ni \ U
      have htot0 : ∑ j ∈ Ni, w j * (p j - α i j) = 0 := by
        have hfix : ∀ j : Fin n, j ∉ Ni → T j (a i, b i) = (a i, b i) := fun j hj => by
          simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj
          by_cases hji : j = i
          · subst hji; simp [T, intUpd, hab j]
          · by_cases h1 : P.adj i j = true
            · rw [hadj, decide_eq_true_eq] at h1
              dsimp [T, intUpd]; have := hab i; have := hab j; rw [ite_eq_right (by omega)]
            · have h2 : P.adj j i = true := by
                by_contra h2; exact absurd (Bool.eq_false_iff.mpr h2) (hj hji (Bool.eq_false_iff.mpr h1))
              rw [hadj, decide_eq_true_eq] at h2
              dsimp [T, intUpd]; have := hab i; have := hab j; rw [ite_eq_right (by omega)]
        have hsp : ∑ j : Fin n, w j * (H g (T j (a i, b i)) - p i) = 0 := by
          have := H_harm g (a i, b i) (hab i)
          rw [show (∑ j : Fin n, w j * (H g (T j (a i, b i)) - p i)) =
              (∑ j : Fin n, w j * H g (T j (a i, b i))) - W * p i by
            rw [show (∑ j : Fin n, w j * (H g (T j (a i, b i)) - p i)) =
                (∑ j : Fin n, w j * H g (T j (a i, b i))) - ∑ j : Fin n, w j * p i by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring,
              ← Finset.sum_mul]]
          exact sub_eq_zero.mpr this
        rw [← Finset.sum_subset (Finset.subset_univ Ni) fun j _ hj => by rw [hfix j hj]; ring] at hsp
        rw [← hsp]; refine Finset.sum_congr rfl fun j hj => ?_
        have hnj := (Finset.mem_filter.mp hj).2
        have hne := hincomp_ne i j hnj.2.1 hnj.2.2
        have hTj : T j (a i, b i) = (max (a i) (a j), min (b i) (b j)) := by
          dsimp [T, intUpd]; rw [ite_eq_left hne]
        rw [hTj]; dsimp [α]; ring
      by_cases hUe : U = ∅
      · subst hUe; simp
      by_cases hBe : B = ∅
      · have hUNi : U = Ni := Finset.Subset.antisymm hU_sub (fun j hj => by
          by_contra hn; exact Finset.notMem_empty j (hBe ▸ Finset.mem_sdiff.mpr ⟨hj, hn⟩))
        rw [hUNi, htot0]
      -- Both `B` and `U` are nonempty! Prove `T_B H J - H J ≥ 0` on all nonempty `J ⊆ I_i` by Helly commutator!
      have hWB_pos : 0 < ∑ x ∈ B, w x := Finset.sum_pos (fun x _ => hw x) (Finset.nonempty_iff_ne_empty.mpr hBe)
      have hWU_pos : 0 < ∑ y ∈ U, w y := Finset.sum_pos (fun y _ => hw y) (Finset.nonempty_iff_ne_empty.mpr hUe)
      have hWNi_eq : (∑ x ∈ B, w x) + (∑ y ∈ U, w y) = ∑ j ∈ Ni, w j := by
        have hu : B ∪ U = Ni := by
          ext j; simp only [B, Finset.mem_union, Finset.mem_sdiff]; constructor
          · rintro (h | h)
            · exact h.1
            · exact hU_sub h
          · intro h; by_cases hj : j ∈ U
            · exact Or.inr hj
            · exact Or.inl ⟨h, hj⟩
        have hd : Disjoint B U := Finset.sdiff_disjoint
        conv_rhs => rw [← hu]
        exact (Finset.sum_union hd).symm
      have hWNi_pos : 0 < ∑ j ∈ Ni, w j := by linarith
      let TB : ℕ × ℕ → ℝ := fun J => (∑ x ∈ B, w x * H g (T x J)) / ∑ x ∈ B, w x
      let f : ℕ × ℕ → ℝ := fun J => TB J - H g J
      have hH_Ni_harm : ∀ J : ℕ × ℕ, a i ≤ J.1 → J.1 ≤ J.2 → J.2 ≤ b i →
          ∑ j ∈ Ni, w j * H g (T j J) = (∑ j ∈ Ni, w j) * H g J := fun J h1 h2 h3 => by
        have hfix : ∀ j : Fin n, j ∉ Ni → T j J = J := fun j hj => by
          simp only [Ni, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj
          by_cases hji : j = i
          · subst hji; dsimp [T, intUpd]; rw [ite_eq_left (by omega)]; exact Prod.ext (by omega) (by omega)
          · by_cases h1' : P.adj i j = true
            · rw [hadj, decide_eq_true_eq] at h1'
              dsimp [T, intUpd]; rw [ite_eq_right (by omega)]
            · have h2' : P.adj j i = true := by
                by_contra h2'; exact absurd (Bool.eq_false_iff.mpr h2') (hj hji (Bool.eq_false_iff.mpr h1'))
              rw [hadj, decide_eq_true_eq] at h2'
              dsimp [T, intUpd]; rw [ite_eq_right (by omega)]
        have hharm := H_harm g J h2
        have hsp : ∑ j : Fin n, w j * (H g (T j J) - H g J) = 0 := by
          rw [show (∑ j : Fin n, w j * (H g (T j J) - H g J)) =
              (∑ j : Fin n, w j * H g (T j J)) - W * H g J by
            rw [show (∑ j : Fin n, w j * (H g (T j J) - H g J)) =
                (∑ j : Fin n, w j * H g (T j J)) - ∑ j : Fin n, w j * H g J by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring,
              ← Finset.sum_mul]]
          exact sub_eq_zero.mpr hharm
        rw [← Finset.sum_subset (Finset.subset_univ Ni) fun j _ hj => by rw [hfix j hj]; ring] at hsp
        rw [show (∑ j ∈ Ni, w j * (H g (T j J) - H g J)) =
            (∑ j ∈ Ni, w j * H g (T j J)) - (∑ j ∈ Ni, w j) * H g J by
          rw [show (∑ j ∈ Ni, w j * (H g (T j J) - H g J)) =
              (∑ j ∈ Ni, w j * H g (T j J)) - ∑ j ∈ Ni, w j * H g J by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring,
            ← Finset.sum_mul]] at hsp
        exact sub_eq_zero.mp hsp
      -- Helly commutator: for `x ∈ B, y ∈ U`, `H g (T x (T y J)) ≤ H g (T y (T x J))`!
      have hhelly : ∀ x ∈ B, ∀ y ∈ U, ∀ J : ℕ × ℕ, J.1 ≤ J.2 →
          H g (T x (T y J)) ≤ H g (T y (T x J)) := fun x hx y hy J hJ => by
        have hby : ¬(b y < a x) := fun hlt =>
          (Finset.mem_sdiff.mp hx).2 (hU_up y hy x (Finset.mem_sdiff.mp hx).1 (by rw [hadj]; exact decide_eq_true hlt))
        have hsub_x := intUpd_sub (a := a x) (b := b x) hJ
        have hsub_y := intUpd_sub (a := a y) (b := b y) hJ
        have hsub_xy := intUpd_sub (a := a y) (b := b y) hsub_x.2.1
        have hsub_yx := intUpd_sub (a := a x) (b := b x) hsub_y.2.1
        have hcoord : (T y (T x J)).1 ≤ (T x (T y J)).1 ∧ (T y (T x J)).2 ≤ (T x (T y J)).2 := by
          dsimp [T, intUpd]; split_ifs <;> omega
        exact H_mono g hg_dec (T y (T x J)) (T x (T y J)) hsub_xy.2.1 hsub_yx.2.1 hcoord.1 hcoord.2
      have hf_super : ∀ J : ℕ × ℕ, a i ≤ J.1 → J.1 ≤ J.2 → J.2 ≤ b i →
          (∑ j ∈ Ni, w j) * f J ≥ ∑ j ∈ Ni, w j * f (T j J) := fun J h1 h2 h3 => by
        -- Compute `((∑_{j ∈ Ni} w_j) * TB J) - ∑_{j ∈ Ni} w_j * TB (T j J) ≥ 0` directly!
        have hTB_ineq : ∑ j ∈ Ni, w j * TB (T j J) ≤ (∑ j ∈ Ni, w j) * TB J := by
          have hsp_Ni : ∀ F : Fin n → ℝ, ∑ j ∈ Ni, F j = (∑ x ∈ B, F x) + ∑ y ∈ U, F y := fun F => by
            have hu : B ∪ U = Ni := by
              ext j; simp only [B, Finset.mem_union, Finset.mem_sdiff]; constructor
              · rintro (h | h)
                · exact h.1
                · exact hU_sub h
              · intro h; by_cases hj : j ∈ U
                · exact Or.inr hj
                · exact Or.inl ⟨h, hj⟩
            conv_lhs => rw [← hu]
            exact Finset.sum_union Finset.sdiff_disjoint
          have hL_eq : (∑ x ∈ B, w x) * ((∑ j ∈ Ni, w j) * TB J) =
              ∑ x ∈ B, w x * ∑ j ∈ Ni, w j * H g (T j (T x J)) := by
            have h1' : (∑ x ∈ B, w x) * ((∑ j ∈ Ni, w j) * TB J) =
                (∑ j ∈ Ni, w j) * ∑ x ∈ B, w x * H g (T x J) := by
              dsimp only [TB]; field_simp [hWB_pos.ne']
            rw [h1', Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            have hs := intUpd_sub (a := a x) (b := b x) h2
            rw [hH_Ni_harm (T x J) (h1.trans hs.1) hs.2.1 (hs.2.2.trans h3)]; ring
          have hR_eq : (∑ x ∈ B, w x) * (∑ j ∈ Ni, w j * TB (T j J)) =
              ∑ j ∈ Ni, w j * ∑ x ∈ B, w x * H g (T x (T j J)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [TB]; field_simp [hWB_pos.ne']
          have hcmp : ∑ j ∈ Ni, w j * ∑ x ∈ B, w x * H g (T x (T j J)) ≤
              ∑ x ∈ B, w x * ∑ j ∈ Ni, w j * H g (T j (T x J)) := by
            rw [hsp_Ni (fun j => w j * ∑ x ∈ B, w x * H g (T x (T j J)))]
            have hR2 : ∑ x ∈ B, w x * ∑ j ∈ Ni, w j * H g (T j (T x J)) =
                (∑ x ∈ B, w x * ∑ j ∈ B, w j * H g (T j (T x J))) +
                (∑ x ∈ B, w x * ∑ y ∈ U, w y * H g (T y (T x J))) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [hsp_Ni (fun j => w j * H g (T j (T x J)))]; ring
            rw [hR2]
            have hBB : ∑ x ∈ B, w x * ∑ j ∈ B, w j * H g (T j (T x J)) =
                ∑ j ∈ B, w j * ∑ x ∈ B, w x * H g (T x (T j J)) := rfl
            have hBU : ∑ y ∈ U, w y * ∑ x ∈ B, w x * H g (T x (T y J)) ≤
                ∑ x ∈ B, w x * ∑ y ∈ U, w y * H g (T y (T x J)) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => by
                have := hhelly x hx y hy J h2
                nlinarith [mul_pos (hw x) (hw y)]
            linarith
          nlinarith
        have hHeq := hH_Ni_harm J h1 h2 h3
        have hf_sum : ∑ j ∈ Ni, w j * f (T j J) =
            (∑ j ∈ Ni, w j * TB (T j J)) - ∑ j ∈ Ni, w j * H g (T j J) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
        rw [hf_sum, hHeq]; dsimp only [f]; linarith
      have hf_nn : ∀ J : ℕ × ℕ, a i ≤ J.1 → J.1 ≤ J.2 → J.2 ≤ b i → 0 ≤ f J := fun J => by
        induction hsz : J.2 - J.1 using Nat.strongRecOn generalizing J with
        | ind d ih =>
            intro h1 h2 h3
            let act := Ni.filter fun j => T j J ≠ J
            by_cases hne : act.Nonempty
            · have hWact : 0 < ∑ j ∈ act, w j := Finset.sum_pos (fun j _ => hw j) hne
              have hsup := hf_super J h1 h2 h3
              have hrest : ∑ j ∈ Ni, w j * f (T j J) =
                  (∑ j ∈ act, w j * f (T j J)) + ∑ j ∈ Ni \ act, w j * f J := by
                have hu : act ∪ (Ni \ act) = Ni := by
                  ext j; simp only [act, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
                conv_lhs => rw [← hu]
                rw [Finset.sum_union Finset.disjoint_sdiff]; congr 1
                refine Finset.sum_congr rfl fun j hj => ?_
                have hfix : T j J = J := by
                  by_contra h; exact (Finset.mem_sdiff.mp hj).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, h⟩)
                rw [hfix]
              have hWsp : ∑ j ∈ Ni, w j = (∑ j ∈ act, w j) + ∑ j ∈ Ni \ act, w j := by
                have hu : act ∪ (Ni \ act) = Ni := by
                  ext j; simp only [act, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]; tauto
                conv_lhs => rw [← hu]; exact Finset.sum_union Finset.disjoint_sdiff
              rw [hrest, ← Finset.sum_mul, hWsp] at hsup
              have hih_sum : 0 ≤ ∑ j ∈ act, w j * f (T j J) := Finset.sum_nonneg fun j hj => by
                have htj := (Finset.mem_filter.mp hj).2
                have hs := intUpd_sub (a := a j) (b := b j) h2
                exact mul_nonneg (hw j).le (ih _ (hsz ▸ intUpd_lt_of_ne h2 htj) (T j J) rfl
                  (h1.trans hs.1) hs.2.1 (hs.2.2.trans h3))
              nlinarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              have hfix : ∀ j ∈ Ni, T j J = J := fun j hj => by
                by_contra h; exact Finset.notMem_empty j (hne ▸ Finset.mem_filter.mpr ⟨hj, h⟩)
              have hTB_eq : TB J = H g J := by
                dsimp only [TB]
                rw [Finset.sum_congr rfl fun x hx => by rw [hfix x (Finset.mem_sdiff.mp hx).1],
                  ← Finset.sum_mul, mul_div_cancel_left₀ _ hWB_pos.ne']
              dsimp [f]; linarith
      have hfI : 0 ≤ f (a i, b i) := hf_nn (a i, b i) le_rfl (hab i) le_rfl
      have hB_nn : 0 ≤ ∑ x ∈ B, w x * (H g (T x (a i, b i)) - p i) := by
        dsimp only [f, TB] at hfI
        have h1 : (∑ x ∈ B, w x) * p i ≤ ∑ x ∈ B, w x * H g (T x (a i, b i)) := by
          have := (le_div_iff₀ hWB_pos).mp (show p i ≤ (∑ x ∈ B, w x * H g (T x (a i, b i))) / ∑ x ∈ B, w x by linarith)
          linarith
        rw [show ∑ x ∈ B, w x * (H g (T x (a i, b i)) - p i) =
            (∑ x ∈ B, w x * H g (T x (a i, b i))) - (∑ x ∈ B, w x) * p i by
          rw [show ∑ x ∈ B, w x * (H g (T x (a i, b i)) - p i) =
              (∑ x ∈ B, w x * H g (T x (a i, b i))) - ∑ x ∈ B, w x * p i by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring,
            ← Finset.sum_mul]]
        linarith
      have hB_eq : ∑ x ∈ B, w x * (H g (T x (a i, b i)) - p i) = ∑ x ∈ B, w x * (p x - α i x) :=
        Finset.sum_congr rfl fun x hx => by
          have hnx := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          have hTj : T x (a i, b i) = (max (a i) (a x), min (b i) (b x)) := by
            dsimp [T, intUpd]; rw [ite_eq_left (hincomp_ne i x hnx.2.1 hnx.2.2)]
          rw [hTj]; dsimp [α]; ring
      have hsp_BU : ∑ j ∈ Ni, w j * (p j - α i j) =
          (∑ x ∈ B, w x * (p x - α i x)) + ∑ y ∈ U, w y * (p y - α i y) := by
        have hu : B ∪ U = Ni := by
          ext j; simp only [B, Finset.mem_union, Finset.mem_sdiff]; constructor
          · rintro (h | h)
            · exact h.1
            · exact hU_sub h
          · intro h; by_cases hj : j ∈ U
            · exact Or.inr hj
            · exact Or.inl ⟨h, hj⟩
        conv_lhs => rw [← hu]; exact Finset.sum_union Finset.sdiff_disjoint
      linarith)
  exact ⟨fun i => L * w i * p i, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.2⟩

/-- The Ferrers staircase poset `F_m` on `Fin (m + m)`: tops `A_i` (`inl i`), bottoms `B_j` (`inr j`),
    with `A_i ≻ B_j ↔ j ≤ i`. -/
def ferrersPoset (m : ℕ) : OrientedDigraph (m + m) where
  adj x y :=
    match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | Sum.inl i, Sum.inr j => decide (j.val ≤ i.val)
    | _, _ => false
  irrefl x := by cases finSumFinEquiv.symm x <;> rfl
  antisymm x y h := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;> simp [hx, hy] at h ⊢

/-- Every Ferrers staircase `F_m` (`m ≥ 1`) is an interval order (`I(A_i) = [i+1, m]`, `I(B_j) = [0, j]`). -/
theorem ferrersPoset_isIntervalOrder (m : ℕ) (_hm : 1 ≤ m) : IsIntervalOrder (ferrersPoset m) := by
  let a : Fin (m + m) → ℕ := fun x =>
    match finSumFinEquiv.symm x with
    | Sum.inl i => i.val + 1
    | Sum.inr _ => 0
  let b : Fin (m + m) → ℕ := fun x =>
    match finSumFinEquiv.symm x with
    | Sum.inl _ => m
    | Sum.inr j => j.val
  refine ⟨a, b, fun x => ?_, fun x y => ?_⟩
  · dsimp only [a, b]; cases finSumFinEquiv.symm x with
    | inl i => exact i.isLt
    | inr _ => exact Nat.zero_le _
  · rcases hx : finSumFinEquiv.symm x with i | j <;> rcases hy : finSumFinEquiv.symm y with i' | j'
    · simp [ferrersPoset, a, b, hx, hy, show ¬(m < i.val + 1) by omega]
    · simp [ferrersPoset, a, b, hx, hy, show j'.val < i.val + 1 ↔ j'.val ≤ i.val by omega]
    · simp [ferrersPoset, a, b, hx, hy]
    · simp [ferrersPoset, a, b, hx, hy]

/-- **`Astra #2 §2.3` Corollary:** Every Ferrers staircase `F_m` (`m ≥ 1`, incl. `F_3`!) satisfies `StrongQuadSionPE`! -/
theorem strongQuadSionPE_ferrers (m : ℕ) (hm : 1 ≤ m) : StrongQuadSionPE (ferrersPoset m) :=
  strongQuadSionPE_intervalOrder (ferrersPoset m) (ferrersPoset_isIntervalOrder m hm)

/-- Full Parabolic Envelope `PE` (`∀ θ ∈ [-2, 2]`, all `C ∈ R(F_m)`) on every Ferrers staircase `F_m`! -/
theorem ferrersPoset_full_PE (m : ℕ) (hm : 1 ≤ m)
    (w : Fin (m + m) → ℝ) (hw : ∀ i, 0 < w i)
    (C : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) (hC : IsotoneSkewConeR (ferrersPoset m) C) :
    ParabolicEnvelopeHoldsGen (posetSymE (ferrersPoset m)) (posetSkewU (ferrersPoset m) + C) w := by
  have hrev_int : IsIntervalOrder (ferrersPoset m).rev := by
    let a : Fin (m + m) → ℕ := fun x =>
      match finSumFinEquiv.symm x with
      | Sum.inl _ => 0
      | Sum.inr j => m - j.val
    let b : Fin (m + m) → ℕ := fun x =>
      match finSumFinEquiv.symm x with
      | Sum.inl i => m - 1 - i.val
      | Sum.inr _ => m
    refine ⟨a, b, fun x => ?_, fun x y => ?_⟩
    · dsimp only [a, b]; cases finSumFinEquiv.symm x with
      | inl _ => exact Nat.zero_le _
      | inr j => exact Nat.sub_le m j.val
    · change (ferrersPoset m).adj y x = decide (b y < a x)
      rcases hx : finSumFinEquiv.symm x with i | j <;> rcases hy : finSumFinEquiv.symm y with i' | j'
      · simp [ferrersPoset, a, b, hx, hy]
      · simp [ferrersPoset, a, b, hx, hy]
      · simp [ferrersPoset, a, b, hx, hy, show m - 1 - i'.val < m - j.val ↔ j.val ≤ i'.val by omega]
      · simp [ferrersPoset, a, b, hx, hy, show ¬(m < m - j.val) by omega]
  exact strongQuadSionPE_implies_full_PE (ferrersPoset m)
    (strongQuadSionPE_ferrers m hm)
    (strongQuadSionPE_intervalOrder (ferrersPoset m).rev hrev_int) w hw C hC

/-- The crown poset `Crown_m` on `Fin (m + m)`: tops `A_i` (`inl i`), bottoms `B_j` (`inr j`),
    with `A_i ≻ B_j ↔ i ≠ j`. -/
def crownPoset (m : ℕ) : OrientedDigraph (m + m) where
  adj x y :=
    match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | Sum.inl i, Sum.inr j => decide (i ≠ j)
    | _, _ => false
  irrefl x := by cases finSumFinEquiv.symm x <;> rfl
  antisymm x y h := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;> simp [hx, hy] at h ⊢

private lemma s23_crown_build (m : ℕ) (w : Fin (m + m) → ℝ) (hw : ∀ x, 0 < w x)
    (s : ℝ) (hs : 1 ≤ s) (M : ℝ) (hM0 : 0 ≤ M) (hMle : M ≤ (1 + s) * ∑ x, w x)
    (i0 : Fin m) (p x y q : ℝ)
    (hp0 : 0 ≤ p) (hpx : p ≤ x) (hxy : x ≤ y) (hyq : y ≤ q) (hq1 : q ≤ 1)
    (hmass :
      let top : Fin m → Fin (m + m) := fun i => finSumFinEquiv (Sum.inl i)
      let bot : Fin m → Fin (m + m) := fun j => finSumFinEquiv (Sum.inr j)
      let rest : Finset (Fin m) := Finset.univ.erase i0
      let L : ℝ := 1 + s
      let W : ℝ := ∑ z, w z
      let μ : ℝ := M / (L * W)
      (∑ i ∈ rest, w (top i)) * p + w (top i0) * x + w (bot i0) * y + (∑ j ∈ rest, w (bot j)) * q = μ * W)
    (heff : p * (1 - y) = 0 ∧ p * (1 - q) = 0 ∧ x * (1 - q) = 0)
    (hcone_eq :
      let top : Fin m → Fin (m + m) := fun i => finSumFinEquiv (Sum.inl i)
      let bot : Fin m → Fin (m + m) := fun j => finSumFinEquiv (Sum.inr j)
      let uV : Fin m → ℝ := fun i => w (top i)
      let vV : Fin m → ℝ := fun j => w (bot j)
      let dV : Fin m → ℝ := fun i => uV i * vV i
      let rest : Finset (Fin m) := Finset.univ.erase i0
      ∀ C : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, IsotoneSkewConeR (crownPoset m) C →
        0 ≤ (y - x) * (uV i0 * vV i0) * C (top i0) (bot i0) +
            (q - p) * (∑ j ∈ rest, dV j * C (top j) (bot j)) -
            (x - p) * (∑ j ∈ rest, uV i0 * uV j * C (top i0) (top j)) -
            (q - y) * (∑ j ∈ rest, vV i0 * vV j * C (bot j) (bot i0)))
    (hUi :
      let top : Fin m → Fin (m + m) := fun i => finSumFinEquiv (Sum.inl i)
      let bot : Fin m → Fin (m + m) := fun j => finSumFinEquiv (Sum.inr j)
      let L : ℝ := 1 + s
      let W : ℝ := ∑ z, w z
      let μ : ℝ := M / (L * W)
      ∀ i : Fin m,
        let Ui := (Finset.univ.erase i).image top ∪ {bot i}
        (∑ z ∈ Ui, w z * (if finSumFinEquiv.symm z = Sum.inl i0 then x
          else if finSumFinEquiv.symm z = Sum.inr i0 then y
          else match finSumFinEquiv.symm z with | Sum.inl _ => p | Sum.inr _ => q)) ≤
        μ * ∑ z ∈ Ui, w z)
    (hμ_mid :
      let L : ℝ := 1 + s
      let W : ℝ := ∑ z, w z
      let μ : ℝ := M / (L * W)
      x ≤ μ ∧ μ ≤ y)
    (hinc :
      let top : Fin m → Fin (m + m) := fun i => finSumFinEquiv (Sum.inl i)
      let bot : Fin m → Fin (m + m) := fun j => finSumFinEquiv (Sum.inr j)
      let uV : Fin m → ℝ := fun i => w (top i)
      let vV : Fin m → ℝ := fun j => w (bot j)
      let dV : Fin m → ℝ := fun i => uV i * vV i
      let r : ℝ := 1 / (1 + s)
      0 ≤ (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) +
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) +
          (∑ i : Fin m, dV i * ((if i = i0 then x else p) - r) * ((if i = i0 then y else q) - r))) :
    ∃ mv : Fin (m + m) → ℝ,
      (∀ z, 0 ≤ mv z ∧ mv z ≤ (1 + s) * w z) ∧ (∑ z, mv z = M) ∧
      (∀ U : Finset (Fin (m + m)), IsUpSet (crownPoset m) U → ∑ z ∈ U, mv z ≤ (M / ∑ z, w z) * ∑ z ∈ U, w z) ∧
      (∀ C : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, IsotoneSkewConeR (crownPoset m) C →
        0 ≤ -(∑ z1, ∑ z2, mv z1 * C z1 z2 * w z2)) ∧
      ((1 / 2 : ℝ) * (∑ z, (mv z - w z) ^ 2) - (1 / 2 : ℝ) * (M - ∑ z, w z) ^ 2 ≤ posetQuadQ (crownPoset m) w s mv) := by
  let top : Fin m → Fin (m + m) := fun i => finSumFinEquiv (Sum.inl i)
  let bot : Fin m → Fin (m + m) := fun j => finSumFinEquiv (Sum.inr j)
  let uV : Fin m → ℝ := fun i => w (top i)
  let vV : Fin m → ℝ := fun j => w (bot j)
  let dV : Fin m → ℝ := fun i => uV i * vV i
  let L : ℝ := 1 + s
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let W : ℝ := ∑ z : Fin (m + m), w z
  have hW_pos : 0 < W := Finset.sum_pos (fun z _ => hw z) ⟨top i0, Finset.mem_univ _⟩
  let μ : ℝ := M / (L * W)
  have _hμ0 : 0 ≤ μ := div_nonneg hM0 (mul_pos hL_pos hW_pos).le
  have _hμ1 : μ ≤ 1 := by dsimp [μ]; rw [div_le_one (mul_pos hL_pos hW_pos)]; exact hMle
  let r : ℝ := 1 / L
  let rest : Finset (Fin m) := Finset.univ.erase i0
  let u : ℝ := uV i0; let v : ℝ := vV i0
  let A : ℝ := ∑ i ∈ rest, uV i; let B : ℝ := ∑ j ∈ rest, vV j
  let c : ℝ := u * v
  have hbuild_aux : True := trivial
  let _ := hbuild_aux
  dsimp only at hmass hcone_eq hUi hμ_mid hinc
  have hbuild : ∀ (p' x' y' q' : ℝ),
      p' = p → x' = x → y' = y → q' = q →
      0 ≤ p' → p' ≤ x' → x' ≤ y' → y' ≤ q' → q' ≤ 1 →
      A * p' + u * x' + v * y' + B * q' = μ * W →
      p' * (1 - y') = 0 ∧ p' * (1 - q') = 0 ∧ x' * (1 - q') = 0 →
      (∀ C : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, IsotoneSkewConeR (crownPoset m) C →
        0 ≤ (y' - x') * c * C (top i0) (bot i0) +
            (q' - p') * (∑ j ∈ rest, dV j * C (top j) (bot j)) -
            (x' - p') * (∑ j ∈ rest, u * uV j * C (top i0) (top j)) -
            (q' - y') * (∑ j ∈ rest, v * vV j * C (bot j) (bot i0))) →
      (∀ i : Fin m,
        let Ui := (Finset.univ.erase i).image top ∪ {bot i}
        (∑ z ∈ Ui, w z * (if finSumFinEquiv.symm z = Sum.inl i0 then x'
          else if finSumFinEquiv.symm z = Sum.inr i0 then y'
          else match finSumFinEquiv.symm z with | Sum.inl _ => p' | Sum.inr _ => q')) ≤
        μ * ∑ z ∈ Ui, w z) →
      x' ≤ μ ∧ μ ≤ y' →
      0 ≤ (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j * ((if i = i0 then x' else p') - r) * ((if j = i0 then x' else p') - r) else 0) +
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then vV i * vV j * ((if i = i0 then y' else q') - r) * ((if j = i0 then y' else q') - r) else 0) +
          (∑ i : Fin m, dV i * ((if i = i0 then x' else p') - r) * ((if i = i0 then y' else q') - r)) →
      ∃ mv : Fin (m + m) → ℝ,
        (∀ z, 0 ≤ mv z ∧ mv z ≤ L * w z) ∧ (∑ z, mv z = M) ∧
        (∀ U : Finset (Fin (m + m)), IsUpSet (crownPoset m) U → ∑ z ∈ U, mv z ≤ (M / W) * ∑ z ∈ U, w z) ∧
        (∀ C : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, IsotoneSkewConeR (crownPoset m) C →
          0 ≤ -(∑ z1, ∑ z2, mv z1 * C z1 z2 * w z2)) ∧
        ((1 / 2 : ℝ) * (∑ z, (mv z - w z) ^ 2) - (1 / 2 : ℝ) * (M - W) ^ 2 ≤ posetQuadQ (crownPoset m) w s mv) := by
    intro p x y q _ _ _ _ hp0 hpx hxy hyq hq1 hmass heff hcone_eq hUi hμ_mid hinc
    let ρ : Fin (m + m) → ℝ := fun z =>
      match finSumFinEquiv.symm z with
      | Sum.inl i => if i = i0 then x else p
      | Sum.inr j => if j = i0 then y else q
    let mv : Fin (m + m) → ℝ := fun z => L * w z * ρ z
    have hρ_bd : ∀ z, 0 ≤ ρ z ∧ ρ z ≤ 1 := fun z => by
      dsimp only [ρ]; cases finSumFinEquiv.symm z with
      | inl i => dsimp only; split_ifs <;> constructor <;> linarith only [hp0, hpx, hxy, hyq, hq1]
      | inr j => dsimp only; split_ifs <;> constructor <;> linarith only [hp0, hpx, hxy, hyq, hq1]
    have hm_sum : ∑ z : Fin (m + m), mv z = M := by
      have h1 : ∑ z, mv z = L * ∑ z, w z * ρ z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by dsimp [mv]; ring
      have h2 : ∑ z, w z * ρ z = A * p + u * x + v * y + B * q := by
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        simp only [ρ, Equiv.symm_apply_apply]
        rw [← Finset.add_sum_erase Finset.univ (fun i : Fin m => w (top i) * (if i = i0 then x else p)) (Finset.mem_univ i0),
          ← Finset.add_sum_erase Finset.univ (fun j : Fin m => w (bot j) * (if j = i0 then y else q)) (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        have hT : ∑ i ∈ rest, w (top i) * (if i = i0 then x else p) = A * p := by
          rw [Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1],
            ← Finset.sum_mul]
        have hB : ∑ j ∈ rest, w (bot j) * (if j = i0 then y else q) = B * q := by
          rw [Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1],
            ← Finset.sum_mul]
        rw [hT, hB]; dsimp [u, v, uV, vV]; ring
      rw [h1, h2, hmass]; dsimp [μ]; field_simp [hL_pos.ne', hW_pos.ne']
    refine ⟨mv, fun z => ⟨mul_nonneg (mul_nonneg hL_pos.le (hw z).le) (hρ_bd z).1,
        by dsimp [mv]; nlinarith [mul_pos hL_pos (hw z), (hρ_bd z).2]⟩,
      hm_sum, ?_, ?_, ?_⟩
    · -- Up-set dominance
      intro U hU
      have hrewrite : ∀ z : Fin (m + m), mv z = L * (w z * ρ z) := fun z => by dsimp [mv]; ring
      rw [Finset.sum_congr rfl fun z _ => hrewrite z, ← Finset.mul_sum]
      suffices hρU : ∑ z ∈ U, w z * ρ z ≤ μ * ∑ z ∈ U, w z by
        have hLμ : L * μ = M / W := by dsimp [μ]; field_simp [hL_pos.ne', hW_pos.ne']
        calc L * ∑ z ∈ U, w z * ρ z ≤ L * (μ * ∑ z ∈ U, w z) := mul_le_mul_of_nonneg_left hρU hL_pos.le
          _ = (M / W) * ∑ z ∈ U, w z := by rw [← mul_assoc, hLμ]
      by_cases hbot_ex : ∃ j : Fin m, bot j ∈ U
      · obtain ⟨j, hj⟩ := hbot_ex
        have hall_other : ∀ i : Fin m, i ≠ j → top i ∈ U := fun i hij =>
          hU (bot j) hj (top i) (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true hij)
        by_cases htop_j : top j ∈ U
        · have hcompl : ∀ z ∈ Finset.univ \ U, μ * w z ≤ w z * ρ z := fun z hz => by
            cases hsz : finSumFinEquiv.symm z with
            | inl i =>
                exfalso; have hz_eq : z = top i := finSumFinEquiv.symm.injective (by simp [top, hsz])
                by_cases hij : i = j
                · exact (Finset.mem_sdiff.mp hz).2 (by rw [hz_eq, hij]; exact htop_j)
                · exact (Finset.mem_sdiff.mp hz).2 (hz_eq ▸ hall_other i hij)
            | inr k =>
                have : μ ≤ ρ z := by dsimp only [ρ]; rw [hsz]; dsimp only; split_ifs <;> linarith only [hμ_mid.2, hyq]
                rw [mul_comm μ]; exact mul_le_mul_of_nonneg_left this (hw z).le
          have hcs := Finset.sum_le_sum hcompl
          rw [← Finset.mul_sum] at hcs
          have hsp_m := Finset.sum_sdiff (Finset.subset_univ U) (f := fun z => w z * ρ z)
          have hsp_w := Finset.sum_sdiff (Finset.subset_univ U) (f := w)
          have htot_m : ∑ z : Fin (m + m), w z * ρ z = μ * W := by
            have h1 := hm_sum
            rw [Finset.sum_congr rfl fun z _ => hrewrite z, ← Finset.mul_sum] at h1
            have hLμ : L * (μ * W) = M := by dsimp [μ]; field_simp [hL_pos.ne', hW_pos.ne']
            exact mul_left_cancel₀ hL_pos.ne' (h1.trans hLμ.symm)
          have hμw := congrArg (μ * ·) hsp_w
          rw [mul_add] at hμw
          dsimp only [W] at htot_m; linarith only [hcs, hsp_m, hμw, htot_m]
        · by_cases hbot_2 : ∃ j2 : Fin m, j2 ≠ j ∧ bot j2 ∈ U
          · obtain ⟨j2, hj2, hbj2⟩ := hbot_2
            exact absurd (hU (bot j2) hbj2 (top j) (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true hj2.symm)) htop_j
          · push Not at hbot_2
            have hU_eq : U = (Finset.univ.erase j).image top ∪ {bot j} := by
              ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase,
                Finset.mem_univ, and_true, Finset.mem_singleton]
              cases hsz : finSumFinEquiv.symm z with
              | inl i =>
                  have hze : z = top i := by dsimp only [top]; rw [← hsz, finSumFinEquiv.apply_symm_apply]
                  subst hze; constructor
                  · intro hiU; exact Or.inl ⟨i, fun hij => htop_j (hij ▸ hiU), rfl⟩
                  · rintro (⟨i', hi', heq⟩ | heq)
                    · have := Sum.inl.inj (finSumFinEquiv.injective heq); subst this; exact hall_other i' hi'
                    · cases finSumFinEquiv.injective heq
              | inr k =>
                  have hze : z = bot k := by dsimp only [bot]; rw [← hsz, finSumFinEquiv.apply_symm_apply]
                  subst hze; constructor
                  · intro hkU; exact Or.inr (by
                      by_contra hne; exact hbot_2 k (fun hk => hne (hk ▸ rfl)) hkU)
                  · rintro (⟨_, _, heq⟩ | heq)
                    · cases finSumFinEquiv.injective heq
                    · rw [heq]; exact hj
            rw [hU_eq]
            have hρ_eq : ∀ z, ρ z = (if finSumFinEquiv.symm z = Sum.inl i0 then x
              else if finSumFinEquiv.symm z = Sum.inr i0 then y
              else match finSumFinEquiv.symm z with | Sum.inl _ => p | Sum.inr _ => q) := fun z => by
              dsimp [ρ]; cases finSumFinEquiv.symm z with
              | inl i => by_cases h : i = i0 <;> simp [h]
              | inr k => by_cases h : k = i0 <;> simp [h]
            simp_rw [hρ_eq]; exact hUi j
      · push Not at hbot_ex
        calc ∑ z ∈ U, w z * ρ z ≤ ∑ z ∈ U, w z * μ := Finset.sum_le_sum fun z hz =>
                mul_le_mul_of_nonneg_left (by
                  cases hsz : finSumFinEquiv.symm z with
                  | inl i => dsimp [ρ]; rw [hsz]; dsimp only; split_ifs <;> linarith only [hpx, hμ_mid.1]
                  | inr j =>
                      have hze : z = bot j := by dsimp only [bot]; rw [← hsz, finSumFinEquiv.apply_symm_apply]
                      exact absurd (hze ▸ hz) (hbot_ex j)) (hw z).le
          _ = μ * ∑ z ∈ U, w z := by rw [← Finset.sum_mul, mul_comm]
    · -- Cone inequality `-mᵀ C w ≥ 0`
      intro C hC
      have hdiv : -(∑ z1, ∑ z2, mv z1 * C z1 z2 * w z2) =
          L * ((y - x) * c * C (top i0) (bot i0) +
               (q - p) * (∑ j ∈ rest, dV j * C (top j) (bot j)) -
               (x - p) * (∑ j ∈ rest, u * uV j * C (top i0) (top j)) -
               (q - y) * (∑ j ∈ rest, v * vV j * C (bot j) (bot i0))) := by
        have hexp : -(∑ z1, ∑ z2, mv z1 * C z1 z2 * w z2) =
            L * ((∑ i : Fin m, uV i * vV i * ((if i = i0 then y else q) - (if i = i0 then x else p)) * C (top i) (bot i)) -
                 (∑ i : Fin m, ∑ j : Fin m, uV i * uV j * (if i = i0 then x else p) * C (top i) (top j)) -
                 (∑ i : Fin m, ∑ j : Fin m, vV i * vV j * (if i = i0 then y else q) * C (bot i) (bot j))) := by
          rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
          simp_rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
          have hTB : ∑ i : Fin m, ∑ j : Fin m, mv (top i) * C (top i) (bot j) * w (bot j) =
              L * ∑ i : Fin m, uV i * vV i * (if i = i0 then x else p) * C (top i) (bot i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
            · simp only [mv, ρ, top, bot, uV, vV, Equiv.symm_apply_apply]; ring
            · intro j _ hji; rw [hC.2.1 (top i) (bot j) (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true (Ne.symm hji))]; ring
          have hBT : ∑ j : Fin m, ∑ i : Fin m, mv (bot j) * C (bot j) (top i) * w (top i) =
              -(L * ∑ i : Fin m, uV i * vV i * (if i = i0 then y else q) * C (top i) (bot i)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
            · simp only [mv, ρ, top, bot, uV, vV, Equiv.symm_apply_apply]; rw [hC.1 (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl i))]; ring
            · intro j _ hji; rw [hC.1 _ _, hC.2.1 (top j) (bot i) (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true hji)]; ring
          have hTT : ∑ i : Fin m, ∑ j : Fin m, mv (top i) * C (top i) (top j) * w (top j) =
              L * ∑ i : Fin m, ∑ j : Fin m, uV i * uV j * (if i = i0 then x else p) * C (top i) (top j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [mv, ρ, top, uV, Equiv.symm_apply_apply]; ring
          have hBB : ∑ i : Fin m, ∑ j : Fin m, mv (bot i) * C (bot i) (bot j) * w (bot j) =
              L * ∑ i : Fin m, ∑ j : Fin m, vV i * vV j * (if i = i0 then y else q) * C (bot i) (bot j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [mv, ρ, bot, vV, Equiv.symm_apply_apply]; ring
          change -((∑ i, ∑ j, mv (top i) * C (top i) (top j) * w (top j)) +
            (∑ i, ∑ j, mv (top i) * C (top i) (bot j) * w (bot j)) +
            ((∑ i, ∑ j, mv (bot i) * C (bot i) (top j) * w (top j)) +
             (∑ i, ∑ j, mv (bot i) * C (bot i) (bot j) * w (bot j)))) = _
          rw [hTT, hTB, hBT, hBB]
          have hsub : (∑ i : Fin m, uV i * vV i * (if i = i0 then y else q) * C (top i) (bot i)) -
              (∑ i : Fin m, uV i * vV i * (if i = i0 then x else p) * C (top i) (bot i)) =
              ∑ i : Fin m, uV i * vV i * ((if i = i0 then y else q) - (if i = i0 then x else p)) * C (top i) (bot i) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          rw [← hsub]; ring
        rw [hexp]; congr 1
        have hdiag_t : ∀ i : Fin m, C (top i) (top i) = 0 := fun i => by linarith only [hC.1 (top i) (top i)]
        have hdiag_b : ∀ j : Fin m, C (bot j) (bot j) = 0 := fun j => by linarith only [hC.1 (bot j) (bot j)]
        have h1 : ∑ i : Fin m, uV i * vV i * ((if i = i0 then y else q) - (if i = i0 then x else p)) * C (top i) (bot i) =
            (y - x) * c * C (top i0) (bot i0) + (q - p) * ∑ j ∈ rest, dV j * C (top j) (bot j) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          simp only [↓reduceIte]; congr 1
          · dsimp [c, u, v]; ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => by
              simp only [ite_eq_right (Finset.mem_erase.mp hj).1]; dsimp [dV]; ring
        have h2 : ∑ i : Fin m, ∑ j : Fin m, uV i * uV j * (if i = i0 then x else p) * C (top i) (top j) =
            (x - p) * ∑ j ∈ rest, u * uV j * C (top i0) (top j) := by
          have hskew : ∑ i : Fin m, ∑ j : Fin m, uV i * uV j * p * C (top i) (top j) = 0 := by
            have hsw : ∑ i : Fin m, ∑ j : Fin m, uV i * uV j * p * C (top i) (top j) =
                -(∑ i : Fin m, ∑ j : Fin m, uV i * uV j * p * C (top i) (top j)) := by
              conv_lhs => rw [Finset.sum_comm]
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by
                  rw [hC.1 (top j) (top i)]; ring
            linarith only [hsw]
          have hdiff : (∑ i : Fin m, ∑ j : Fin m, uV i * uV j * (if i = i0 then x else p) * C (top i) (top j)) -
              (∑ i : Fin m, ∑ j : Fin m, uV i * uV j * p * C (top i) (top j)) =
              (x - p) * ∑ j ∈ rest, u * uV j * C (top i0) (top j) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
            · rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
                hdiag_t i0, Finset.mul_sum]
              rw [mul_zero, mul_zero, sub_self, zero_add]
              refine Finset.sum_congr rfl fun j _ => by simp only [↓reduceIte]; dsimp [u]; ring
            · intro i _ hne; rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right hne]; ring
          linarith only [hskew, hdiff]
        have h3 : ∑ i : Fin m, ∑ j : Fin m, vV i * vV j * (if i = i0 then y else q) * C (bot i) (bot j) =
            (q - y) * ∑ j ∈ rest, v * vV j * C (bot j) (bot i0) := by
          have hskew : ∑ i : Fin m, ∑ j : Fin m, vV i * vV j * q * C (bot i) (bot j) = 0 := by
            have hsw : ∑ i : Fin m, ∑ j : Fin m, vV i * vV j * q * C (bot i) (bot j) =
                -(∑ i : Fin m, ∑ j : Fin m, vV i * vV j * q * C (bot i) (bot j)) := by
              conv_lhs => rw [Finset.sum_comm]
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by
                  rw [hC.1 (bot j) (bot i)]; ring
            linarith only [hsw]
          have hdiff : (∑ i : Fin m, ∑ j : Fin m, vV i * vV j * (if i = i0 then y else q) * C (bot i) (bot j)) -
              (∑ i : Fin m, ∑ j : Fin m, vV i * vV j * q * C (bot i) (bot j)) =
              (q - y) * ∑ j ∈ rest, v * vV j * C (bot j) (bot i0) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
            · rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
                hdiag_b i0, Finset.mul_sum]
              rw [mul_zero, mul_zero, sub_self, zero_add]
              refine Finset.sum_congr rfl fun j _ => by
                simp only [↓reduceIte]; rw [hC.1 (bot i0) (bot j)]; dsimp [v]; ring
            · intro i _ hne; rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right hne]; ring
          linarith only [hskew, hdiff]
        linarith only [h1, h2, h3]
      rw [hdiv]; exact mul_nonneg hL_pos.le (hcone_eq C hC)
    · -- Strong quadratic
      have hid := strongQuadratic_universal_identity (crownPoset m) w hw s mv
      dsimp only at hid
      have hcmp0 : ∑ z1, ∑ z2, (if (crownPoset m).adj z1 z2 = true then
          w z1 * w z2 * (mv z1 / w z1) * (1 + s - mv z2 / w z2) else 0) = 0 :=
        Finset.sum_eq_zero fun z1 _ => Finset.sum_eq_zero fun z2 _ => by
          split_ifs with h12
          · have hρ1 : mv z1 / w z1 = L * ρ z1 := by dsimp [mv]; field_simp [(hw z1).ne']
            have hρ2 : mv z2 / w z2 = L * ρ z2 := by dsimp [mv]; field_simp [(hw z2).ne']
            rw [hρ1, hρ2, show 1 + s = L from rfl]
            have hz : ρ z1 * (1 - ρ z2) = 0 := by
              dsimp [crownPoset] at h12; dsimp [ρ]
              cases h1 : finSumFinEquiv.symm z1 <;> cases h2 : finSumFinEquiv.symm z2 <;> simp [h1, h2] at h12 ⊢
              split_ifs with ha hb
              · subst ha; subst hb; exact absurd rfl h12
              · exact heff.2.2
              · exact heff.1
              · exact heff.2.1
            calc w z1 * w z2 * (L * ρ z1) * (L - L * ρ z2) = w z1 * w z2 * L ^ 2 * (ρ z1 * (1 - ρ z2)) := by ring
              _ = 0 := by rw [hz, mul_zero]
          · rfl
      have hinc_eq : (1 / 2 : ℝ) * ∑ z1, ∑ z2,
          (if z1 ≠ z2 ∧ (crownPoset m).adj z1 z2 = false ∧ (crownPoset m).adj z2 z1 = false then
            (w z1 - mv z1) * (w z2 - mv z2) else 0) =
          L ^ 2 * ((1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) +
            (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) +
            (∑ i : Fin m, dV i * ((if i = i0 then x else p) - r) * ((if i = i0 then y else q) - r))) := by
        have hzm : ∀ z, w z - mv z = L * (w z * (r - ρ z)) := fun z => by
          dsimp [mv, r]; field_simp [hL_pos.ne']
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        simp_rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
        have hTT : ∑ i : Fin m, ∑ j : Fin m,
            (if top i ≠ top j ∧ (crownPoset m).adj (top i) (top j) = false ∧ (crownPoset m).adj (top j) (top i) = false then
              (w (top i) - mv (top i)) * (w (top j) - mv (top j)) else 0) =
            L ^ 2 * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
              by_cases hij : i ≠ j
              · have hne : top i ≠ top j := fun h => hij (Sum.inl.inj (finSumFinEquiv.injective h))
                have ha1 : (crownPoset m).adj (top i) (top j) = false := by simp only [crownPoset, top, Equiv.symm_apply_apply]
                have ha2 : (crownPoset m).adj (top j) (top i) = false := by simp only [crownPoset, top, Equiv.symm_apply_apply]
                rw [ite_eq_left ⟨hne, ha1, ha2⟩, ite_eq_left hij, hzm, hzm]
                simp only [ρ, top, uV, Equiv.symm_apply_apply]; ring
              · have hne : ¬(top i ≠ top j) := fun h => hij (fun he => h (congrArg top he))
                rw [ite_eq_right (fun h => hne h.1), ite_eq_right hij, mul_zero]
        have hBB : ∑ i : Fin m, ∑ j : Fin m,
            (if bot i ≠ bot j ∧ (crownPoset m).adj (bot i) (bot j) = false ∧ (crownPoset m).adj (bot j) (bot i) = false then
              (w (bot i) - mv (bot i)) * (w (bot j) - mv (bot j)) else 0) =
            L ^ 2 * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
              by_cases hij : i ≠ j
              · have hne : bot i ≠ bot j := fun h => hij (Sum.inr.inj (finSumFinEquiv.injective h))
                have ha1 : (crownPoset m).adj (bot i) (bot j) = false := by simp only [crownPoset, bot, Equiv.symm_apply_apply]
                have ha2 : (crownPoset m).adj (bot j) (bot i) = false := by simp only [crownPoset, bot, Equiv.symm_apply_apply]
                rw [ite_eq_left ⟨hne, ha1, ha2⟩, ite_eq_left hij, hzm, hzm]
                simp only [ρ, bot, vV, Equiv.symm_apply_apply]; ring
              · have hne : ¬(bot i ≠ bot j) := fun h => hij (fun he => h (congrArg bot he))
                rw [ite_eq_right (fun h => hne h.1), ite_eq_right hij, mul_zero]
        have hTB : ∑ i : Fin m, ∑ j : Fin m,
            (if top i ≠ bot j ∧ (crownPoset m).adj (top i) (bot j) = false ∧ (crownPoset m).adj (bot j) (top i) = false then
              (w (top i) - mv (top i)) * (w (bot j) - mv (bot j)) else 0) =
            L ^ 2 * ∑ i : Fin m, dV i * ((if i = i0 then x else p) - r) * ((if i = i0 then y else q) - r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
            · have hne : top i ≠ bot i := fun h => by cases finSumFinEquiv.injective h
              have ha1 : (crownPoset m).adj (top i) (bot i) = false := by
                simp only [crownPoset, top, bot, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_not]
              have ha2 : (crownPoset m).adj (bot i) (top i) = false := by
                simp only [crownPoset, top, bot, Equiv.symm_apply_apply]
              rw [ite_eq_left ⟨hne, ha1, ha2⟩, hzm, hzm]
              simp only [ρ, top, bot, uV, vV, dV, Equiv.symm_apply_apply]; ring
            · intro j _ hji
              have ha1 : (crownPoset m).adj (top i) (bot j) = true := by
                simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true (Ne.symm hji)
              exact ite_eq_right (fun h => by cases ha1.symm.trans h.2.1)
        have hBT : ∑ j : Fin m, ∑ i : Fin m,
            (if bot j ≠ top i ∧ (crownPoset m).adj (bot j) (top i) = false ∧ (crownPoset m).adj (top i) (bot j) = false then
              (w (bot j) - mv (bot j)) * (w (top i) - mv (top i)) else 0) =
            L ^ 2 * ∑ i : Fin m, dV i * ((if i = i0 then x else p) - r) * ((if i = i0 then y else q) - r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
            · have hne : bot i ≠ top i := fun h => by cases finSumFinEquiv.injective h
              have ha1 : (crownPoset m).adj (bot i) (top i) = false := by
                simp only [crownPoset, top, bot, Equiv.symm_apply_apply]
              have ha2 : (crownPoset m).adj (top i) (bot i) = false := by
                simp only [crownPoset, top, bot, Equiv.symm_apply_apply, decide_eq_false_iff_not, not_not]
              rw [ite_eq_left ⟨hne, ha1, ha2⟩, hzm, hzm]
              simp only [ρ, top, bot, uV, vV, dV, Equiv.symm_apply_apply]; ring
            · intro j _ hji
              have ha2 : (crownPoset m).adj (top j) (bot i) = true := by
                simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true hji
              exact ite_eq_right (fun h => by cases ha2.symm.trans h.2.2)
        change (1 / 2 : ℝ) * ((∑ i, ∑ j, if top i ≠ top j ∧ _ then _ else 0) +
          (∑ i, ∑ j, if top i ≠ bot j ∧ _ then _ else 0) +
          ((∑ j, ∑ i, if bot j ≠ top i ∧ _ then _ else 0) +
           (∑ i, ∑ j, if bot i ≠ bot j ∧ _ then _ else 0))) = _
        rw [hTT, hTB, hBT, hBB]; ring
      have hsq_eq : ∑ z, (mv z - w z) ^ 2 = ∑ z, (w z - mv z) ^ 2 := Finset.sum_congr rfl fun z _ => by ring
      rw [hsq_eq]; rw [hm_sum, hcmp0, sub_zero] at hid
      have hnn := mul_nonneg (sq_nonneg L) hinc
      linarith only [hid, hinc_eq, hnn]
  exact hbuild p x y q rfl rfl rfl rfl hp0 hpx hxy hyq hq1 hmass heff hcone_eq hUi hμ_mid hinc

private lemma s23_crown_heavy_quad (m : ℕ) (i0 : Fin m)
    (uV vV : Fin m → ℝ) (hu_pos : ∀ i, 0 < uV i) (hv_pos : ∀ i, 0 < vV i)
    (p x y q r : ℝ) (hpx : p ≤ x) (hxy : x ≤ y) (hyq : y ≤ q)
    (hA_pos : 0 < ∑ j ∈ Finset.univ.erase i0, uV j)
    (hB_pos : 0 < ∑ j ∈ Finset.univ.erase i0, vV j)
    (hd_pos_sum : 0 < ∑ j ∈ Finset.univ.erase i0, uV j * vV j)
    (hcd_le_ab : (uV i0 * vV i0) * (∑ j ∈ Finset.univ.erase i0, uV j * vV j) ≤
      (uV i0 * ∑ j ∈ Finset.univ.erase i0, uV j) * (vV i0 * ∑ j ∈ Finset.univ.erase i0, vV j))
    (h4 : (uV i0 * vV i0) * (y - x) =
      (uV i0 * ∑ j ∈ Finset.univ.erase i0, uV j) * (x - p) +
      (vV i0 * ∑ j ∈ Finset.univ.erase i0, vV j) * (q - y) +
      (∑ j ∈ Finset.univ.erase i0, uV j * vV j) * (q - p)) :
    0 ≤ (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) +
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) +
      (∑ i : Fin m, (uV i * vV i) * ((if i = i0 then x else p) - r) * ((if i = i0 then y else q) - r)) := by
  let rest : Finset (Fin m) := Finset.univ.erase i0
  let dV : Fin m → ℝ := fun i => uV i * vV i
  let u : ℝ := uV i0; let v : ℝ := vV i0
  let A : ℝ := ∑ i ∈ rest, uV i; let B : ℝ := ∑ j ∈ rest, vV j
  let a : ℝ := u * A; let b : ℝ := v * B; let c : ℝ := u * v; let d : ℝ := ∑ i ∈ rest, dV i
  have ha_pos : 0 < a := mul_pos (hu_pos i0) hA_pos
  have hb_pos : 0 < b := mul_pos (hv_pos i0) hB_pos
  have hc_pos : 0 < c := mul_pos (hu_pos i0) (hv_pos i0)
  set P := p - r; set X := x - r; set Y := y - r; set Q := q - r
  have hrest_P : 0 ≤ (1 / 2 : ℝ) * ∑ i ∈ rest, ∑ j ∈ rest, if i ≠ j then uV i * uV j * P * P else 0 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · have : uV i * uV j * P * P = uV i * uV j * P ^ 2 := by ring
        rw [this]; exact mul_nonneg (mul_pos (hu_pos i) (hu_pos j)).le (sq_nonneg P)
      · exact le_rfl)
  have hrest_Q : 0 ≤ (1 / 2 : ℝ) * ∑ i ∈ rest, ∑ j ∈ rest, if i ≠ j then vV i * vV j * Q * Q else 0 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs
      · have : vV i * vV j * Q * Q = vV i * vV j * Q ^ 2 := by ring
        rw [this]; exact mul_nonneg (mul_pos (hv_pos i) (hv_pos j)).le (sq_nonneg Q)
      · exact le_rfl)
  have hT_split : (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      (if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) =
      a * X * P + (1 / 2 : ℝ) * ∑ i ∈ rest, ∑ j ∈ rest, if i ≠ j then uV i * uV j * P * P else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrow0 : ∑ j : Fin m, (if i0 ≠ j then uV i0 * uV j * ((if i0 = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) = a * X * P := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl fun j hj => by
        rw [ite_eq_left (Finset.mem_erase.mp hj).1.symm, ite_eq_right (Finset.mem_erase.mp hj).1]]
      dsimp [a, u, A, X, P]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    have hrest_r : ∑ i ∈ rest, ∑ j : Fin m, (if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) =
        a * X * P + ∑ i ∈ rest, ∑ j ∈ rest, if i ≠ j then uV i * uV j * P * P else 0 := by
      have hsp : ∀ i ∈ rest, ∑ j : Fin m, (if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) =
          u * uV i * X * P + ∑ j ∈ rest, if i ≠ j then uV i * uV j * P * P else 0 := fun i hi => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp only [hi0, ↓reduceIte, ne_eq, not_false_eq_true]
        congr 1; · dsimp [u, X, P]; ring
        · exact Finset.sum_congr rfl fun j hj => by
            rw [ite_eq_right (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
      congr 1; dsimp [a, A]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hrow0, hrest_r]; ring
  have hB_split : (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
      (if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) =
      b * Y * Q + (1 / 2 : ℝ) * ∑ i ∈ rest, ∑ j ∈ rest, if i ≠ j then vV i * vV j * Q * Q else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrow0 : ∑ j : Fin m, (if i0 ≠ j then vV i0 * vV j * ((if i0 = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) = b * Y * Q := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      rw [Finset.sum_congr rfl fun j hj => by
        rw [ite_eq_left (Finset.mem_erase.mp hj).1.symm, ite_eq_right (Finset.mem_erase.mp hj).1]]
      dsimp [b, v, B, Y, Q]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    have hrest_r : ∑ i ∈ rest, ∑ j : Fin m, (if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) =
        b * Y * Q + ∑ i ∈ rest, ∑ j ∈ rest, if i ≠ j then vV i * vV j * Q * Q else 0 := by
      have hsp : ∀ i ∈ rest, ∑ j : Fin m, (if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) =
          v * vV i * Y * Q + ∑ j ∈ rest, if i ≠ j then vV i * vV j * Q * Q else 0 := fun i hi => by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hi0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp only [hi0, ↓reduceIte, ne_eq, not_false_eq_true]
        congr 1; · dsimp [v, Y, Q]; ring
        · exact Finset.sum_congr rfl fun j hj => by
            rw [ite_eq_right (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib]
      congr 1; dsimp [b, B]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hrow0, hrest_r]; ring
  have hM_split : ∑ i : Fin m, dV i * ((if i = i0 then x else p) - r) * ((if i = i0 then y else q) - r) =
      c * X * Y + d * P * Q := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]; congr 1
    rw [show ∑ j ∈ rest, dV j * ((if j = i0 then x else p) - r) * ((if j = i0 then y else q) - r) =
        ∑ j ∈ rest, dV j * P * Q from Finset.sum_congr rfl fun j hj => by
          rw [ite_eq_right (Finset.mem_erase.mp hj).1, ite_eq_right (Finset.mem_erase.mp hj).1],
      ← Finset.sum_mul, ← Finset.sum_mul]
  change 0 ≤ (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j then uV i * uV j * ((if i = i0 then x else p) - r) * ((if j = i0 then x else p) - r) else 0) +
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m,
        if i ≠ j then vV i * vV j * ((if i = i0 then y else q) - r) * ((if j = i0 then y else q) - r) else 0) +
      (∑ i : Fin m, dV i * ((if i = i0 then x else p) - r) * ((if i = i0 then y else q) - r))
  rw [hT_split, hB_split, hM_split]
  suffices h4_nn : 0 ≤ a * X * P + b * Y * Q + c * X * Y + d * P * Q by linarith only [hrest_P, hrest_Q, h4_nn]
  have hX_eq : X = ((a + d) * P + (b + c) * Y - (b + d) * Q) / (a + c) := by
    have hlin : (a + c) * X = (a + d) * P + (b + c) * Y - (b + d) * Q := by
      dsimp [P, X, Y, Q]; linarith only [h4]
    exact (eq_div_iff (by linarith only [ha_pos, hc_pos])).mpr (by linarith only [hlin])
  have hSoS : (a + b + c + d) * (a * X * P + b * Y * Q + c * X * Y + d * P * Q) =
      ((a + d) * P + (b + c) * Y) ^ 2 + (a * b - c * d) * (q - x) * (y - p) := by
    have hqx : q - x = Q - X := by dsimp [Q, X]; ring
    have hyp : y - p = Y - P := by dsimp [Y, P]; ring
    rw [hqx, hyp, hX_eq]
    field_simp [(by linarith only [ha_pos, hc_pos] : a + c ≠ 0)]; ring
  have hR_nn : 0 ≤ ((a + d) * P + (b + c) * Y) ^ 2 + (a * b - c * d) * (q - x) * (y - p) :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith only [hcd_le_ab]) (by linarith only [hxy, hyq])) (by linarith only [hpx, hxy]))
  exact nonneg_of_mul_nonneg_right (hSoS ▸ hR_nn) (by linarith only [ha_pos, hb_pos, hc_pos, hd_pos_sum])

/-- **`Astra #2 §2.4` (Strong-Quadratic Sion `PE` on ALL Weighted Crowns `Crown_m`, `m ≥ 2`!):**
    Balanced case `c ≤ d` + heavy case `c > d` with the exact SoS identity
    `(a+b+c+d)(aXP+bYQ+cXY+dPQ) = ((a+d)P+(b+c)Y)^2 + (ab-cd)(q-x)(y-p)`! -/
theorem strongQuadSionPE_crown (m : ℕ) (hm : 2 ≤ m) : StrongQuadSionPE (crownPoset m) := by
  intro w hw s hs M hM0 hMle
  let top : Fin m → Fin (m + m) := fun i => finSumFinEquiv (Sum.inl i)
  let bot : Fin m → Fin (m + m) := fun j => finSumFinEquiv (Sum.inr j)
  let uV : Fin m → ℝ := fun i => w (top i)
  let vV : Fin m → ℝ := fun j => w (bot j)
  let dV : Fin m → ℝ := fun i => uV i * vV i
  have hu_pos : ∀ i, 0 < uV i := fun i => hw _
  have hv_pos : ∀ j, 0 < vV j := fun j => hw _
  have hd_pos : ∀ i, 0 < dV i := fun i => mul_pos (hu_pos i) (hv_pos i)
  let L : ℝ := 1 + s
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let W : ℝ := ∑ x : Fin (m + m), w x
  have hW_split : W = (∑ i : Fin m, uV i) + ∑ j : Fin m, vV j := by
    dsimp only [W]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hW_pos : 0 < W := Finset.sum_pos (fun x _ => hw x) ⟨top ⟨0, by omega⟩, Finset.mem_univ _⟩
  let μ : ℝ := M / (L * W)
  have hμ0 : 0 ≤ μ := div_nonneg hM0 (mul_pos hL_pos hW_pos).le
  have hμ1 : μ ≤ 1 := by dsimp [μ]; rw [div_le_one (mul_pos hL_pos hW_pos)]; exact hMle
  let r : ℝ := 1 / L
  -- Choose `i0` maximizing `d_i = u_i * v_i`.
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) dV ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let rest : Finset (Fin m) := Finset.univ.erase i0
  let u : ℝ := uV i0; let v : ℝ := vV i0
  let A : ℝ := ∑ i ∈ rest, uV i; let B : ℝ := ∑ j ∈ rest, vV j
  let a : ℝ := u * A; let b : ℝ := v * B; let c : ℝ := u * v; let d : ℝ := ∑ i ∈ rest, dV i
  have hW_eq : W = u + A + v + B := by
    rw [hW_split, ← Finset.add_sum_erase Finset.univ uV (Finset.mem_univ i0),
      ← Finset.add_sum_erase Finset.univ vV (Finset.mem_univ i0)]; ring
  have hA_pos : 0 < A := by
    have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ i0)]; simp; omega)
    exact Finset.sum_pos (fun i _ => hu_pos i) hrest_ne
  have hB_pos : 0 < B := by
    have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ i0)]; simp; omega)
    exact Finset.sum_pos (fun j _ => hv_pos j) hrest_ne
  have hd_pos_sum : 0 < d := by
    have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ i0)]; simp; omega)
    exact Finset.sum_pos (fun i _ => hd_pos i) hrest_ne
  have hd_le_AB : d ≤ A * B := by
    calc d = ∑ i ∈ rest, uV i * vV i := rfl
      _ ≤ ∑ i ∈ rest, ∑ j ∈ rest, uV i * vV j := Finset.sum_le_sum fun i hi =>
            Finset.single_le_sum (fun j _ => (mul_pos (hu_pos i) (hv_pos j)).le) hi
      _ = A * B := (Finset.sum_mul_sum rest rest uV vV).symm
  have hcd_le_ab : c * d ≤ a * b := by
    have : a * b - c * d = u * v * (A * B - d) := by dsimp [a, b, c]; ring
    nlinarith [mul_pos (hu_pos i0) (hv_pos i0)]
  have hbuild := s23_crown_build m w hw s hs M hM0 hMle i0
  -- Cone lemma: `C_i + C_j ≥ 0` and `C_{A0, Aj} ≤ C_0` and `C_{Bj, B0} ≤ C_0`!
  have hcone_le : ∀ C : Matrix (Fin (m + m)) (Fin (m + m)) ℝ, IsotoneSkewConeR (crownPoset m) C →
      (∀ i j : Fin m, i ≠ j → C (top i) (top j) ≤ C (top i) (bot i)) ∧
      (∀ i j : Fin m, i ≠ j → C (bot j) (bot i) ≤ C (top i) (bot i)) ∧
      (∀ i j : Fin m, i ≠ j → 0 ≤ C (top i) (bot i) + C (top j) (bot j)) := fun C hC => by
    have h1 : ∀ i j : Fin m, i ≠ j → C (top i) (top j) ≤ C (top i) (bot i) := fun i j hij => by
      have h := hC.2.2 (top j) (bot i) (top i)
        (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true hij.symm)
        (by intro heq; exact hij (Sum.inl.inj (finSumFinEquiv.injective heq)))
        (by intro heq; cases finSumFinEquiv.injective heq)
        (by simp only [crownPoset, top, Equiv.symm_apply_apply])
        (by simp only [crownPoset, top, Equiv.symm_apply_apply])
        (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply])
        (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; simp)
      rw [hC.1 (bot i) (top i), hC.1 (top j) (top i)] at h; linarith only [h]
    have h2 : ∀ i j : Fin m, i ≠ j → C (bot j) (bot i) ≤ C (top i) (bot i) := fun i j hij =>
      hC.2.2 (top i) (bot j) (bot i)
        (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; exact decide_eq_true hij)
        (by intro heq; cases finSumFinEquiv.injective heq)
        (by intro heq; exact hij (Sum.inr.inj (finSumFinEquiv.injective heq)))
        (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply]; simp)
        (by simp only [crownPoset, top, bot, Equiv.symm_apply_apply])
        (by simp only [crownPoset, bot, Equiv.symm_apply_apply])
        (by simp only [crownPoset, bot, Equiv.symm_apply_apply])
    have h3 : ∀ i j : Fin m, i ≠ j → 0 ≤ C (top i) (bot i) + C (top j) (bot j) := fun i j hij => by
      have ha := h1 i j hij; have hb := h1 j i hij.symm; linarith only [ha, hb, hC.1 (top i) (top j)]
    exact ⟨h1, h2, h3⟩
  have hu0 : 0 < u := hu_pos i0
  have hv0 : 0 < v := hv_pos i0
  -- Split into balanced case `c ≤ d` and heavy case `c > d`!
  by_cases hbal : c ≤ d
  · -- **Balanced Case `c ≤ d`:** knots `(0,0,0,0) → (0,0,1,1) → (1,1,1,1)`!
    let p : ℝ := if μ * W ≤ v + B then 0 else (μ * W - (v + B)) / (u + A)
    let q : ℝ := if μ * W ≤ v + B then μ * W / (v + B) else 1
    have hp_bd : 0 ≤ p ∧ p ≤ 1 := by
      dsimp [p]; split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · constructor
        · exact div_nonneg (by linarith only [h]) (by linarith only [hu0, hA_pos])
        · rw [div_le_one (by linarith only [hu0, hA_pos])]
          have : μ * W ≤ W := mul_le_of_le_one_left hW_pos.le hμ1
          linarith only [this, hW_eq]
    have hq_bd : 0 ≤ q ∧ q ≤ 1 := by
      dsimp [q]; split_ifs with h
      · exact ⟨div_nonneg (mul_nonneg hμ0 hW_pos.le) (by linarith only [hv0, hB_pos]),
          (div_le_one (by linarith only [hv0, hB_pos])).mpr h⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hpq : p ≤ q := by
      by_cases h : μ * W ≤ v + B
      · simp only [p, q, h, ↓reduceIte]
        exact div_nonneg (mul_nonneg hμ0 hW_pos.le) (by linarith only [hv0, hB_pos])
      · simp only [p, q, h, ↓reduceIte]
        exact (div_le_one (by linarith only [hu0, hA_pos])).mpr (by
          have : μ * W ≤ W := mul_le_of_le_one_left hW_pos.le hμ1
          linarith only [this, hW_eq])
    have hmass : A * p + u * p + v * q + B * q = μ * W := by
      dsimp [p, q]; split_ifs
      · have hne : v + B ≠ 0 := by linarith only [hv0, hB_pos]
        calc A * 0 + u * 0 + v * (μ * W / (v + B)) + B * (μ * W / (v + B))
            = (μ * W / (v + B)) * (v + B) := by ring
          _ = μ * W := div_mul_cancel₀ _ hne
      · have hne : u + A ≠ 0 := by linarith only [hu0, hA_pos]
        calc A * ((μ * W - (v + B)) / (u + A)) + u * ((μ * W - (v + B)) / (u + A)) + v * 1 + B * 1
            = ((μ * W - (v + B)) / (u + A)) * (u + A) + (v + B) := by ring
          _ = μ * W := by rw [div_mul_cancel₀ _ hne]; ring
    have heff : p * (1 - q) = 0 := by dsimp [p, q]; split_ifs <;> ring
    have hμ_mid : p ≤ μ ∧ μ ≤ q := by
      dsimp [p, q]; split_ifs with h
      · exact ⟨hμ0, by
          rw [le_div_iff₀ (by linarith only [hv0, hB_pos] : 0 < v + B)]
          have : μ * (v + B) ≤ μ * W := mul_le_mul_of_nonneg_left (by linarith only [hW_eq, hu0, hA_pos]) hμ0
          exact this⟩
      · exact ⟨by
          rw [div_le_iff₀ (by linarith only [hu0, hA_pos] : 0 < u + A)]
          have : μ * (v + B) ≤ v + B := mul_le_of_le_one_left (by linarith only [hv0, hB_pos]) hμ1
          have : μ * (u + A) + μ * (v + B) = μ * W := by rw [← mul_add, show (u + A) + (v + B) = W by linarith only [hW_eq]]
          linarith only [this, ‹μ * (v + B) ≤ v + B›], hμ1⟩
    refine hbuild p p q q hp_bd.1 le_rfl hpq le_rfl hq_bd.2 hmass ⟨heff, heff, heff⟩ ?_ ?_ hμ_mid ?_
    · -- Cone inequality: `(q - p) * ∑_i d_i C_i ≥ 0`!
      dsimp only
      intro C hC
      obtain ⟨_, _, hpair⟩ := hcone_le C hC
      simp only [sub_self, zero_mul, sub_zero]
      have htot : (q - p) * c * C (top i0) (bot i0) + (q - p) * ∑ j ∈ rest, dV j * C (top j) (bot j) =
          (q - p) * ∑ i : Fin m, dV i * C (top i) (bot i) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]; dsimp [c, dV, u, v]; ring
      rw [htot]; refine mul_nonneg (by linarith) ?_
      by_cases hall_nn : ∀ i : Fin m, 0 ≤ C (top i) (bot i)
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (hd_pos i).le (hall_nn i)
      · push Not at hall_nn; obtain ⟨k, hk_neg⟩ := hall_nn
        have hdk_le : dV k ≤ (∑ i : Fin m, dV i) - dV k := by
          have hk_le : dV k ≤ c := hi0_max k (Finset.mem_univ k)
          have hsum_eq : ∑ i : Fin m, dV i = c + d := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          linarith
        have hother : ∀ i ∈ Finset.univ.erase k, -C (top k) (bot k) ≤ C (top i) (bot i) := fun i hi => by
          linarith [hpair k i (Finset.mem_erase.mp hi).1.symm]
        calc 0 ≤ (-C (top k) (bot k)) * (((∑ i : Fin m, dV i) - dV k) - dV k) :=
                mul_nonneg (by linarith) (by linarith)
          _ = dV k * C (top k) (bot k) + ∑ i ∈ Finset.univ.erase k, dV i * (-C (top k) (bot k)) := by
                rw [← Finset.sum_mul, show ∑ i ∈ Finset.univ.erase k, dV i = (∑ i, dV i) - dV k by
                  linarith [Finset.add_sum_erase Finset.univ dV (Finset.mem_univ k)]]; ring
          _ ≤ dV k * C (top k) (bot k) + ∑ i ∈ Finset.univ.erase k, dV i * C (top i) (bot i) :=
                add_le_add_right (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hother i hi) (hd_pos i).le) _
          _ = ∑ i : Fin m, dV i * C (top i) (bot i) :=
                Finset.add_sum_erase Finset.univ (fun i => dV i * C (top i) (bot i)) (Finset.mem_univ k)
    · -- Exceptional up-sets `U_i`!
      dsimp only
      intro i
      let Ui := (Finset.univ.erase i).image top ∪ {bot i}
      have hdisj : Disjoint ((Finset.univ.erase i).image top) {bot i} :=
        Finset.disjoint_singleton_right.mpr fun hm => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; cases finSumFinEquiv.injective hj
      have hUi_m : ∑ z ∈ Ui, w z * (if finSumFinEquiv.symm z = Sum.inl i0 then p
          else if finSumFinEquiv.symm z = Sum.inr i0 then q
          else match finSumFinEquiv.symm z with | Sum.inl _ => p | Sum.inr _ => q) =
          (∑ j ∈ Finset.univ.erase i, uV j) * p + vV i * q := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (finSumFinEquiv.injective h))]
        congr 1
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by simp only [top, uV, Equiv.symm_apply_apply, reduceCtorEq, ↓reduceIte]; split_ifs <;> rfl
        · simp only [bot, vV, Equiv.symm_apply_apply, reduceCtorEq, ↓reduceIte]; split_ifs <;> rfl
      have hUi_w : ∑ z ∈ Ui, w z = (∑ j ∈ Finset.univ.erase i, uV j) + vV i := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (finSumFinEquiv.injective h))]
      rw [hUi_m, hUi_w]
      have hsum_u : ∑ j : Fin m, uV j = u + A := by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hsum_v : ∑ j : Fin m, vV j = v + B := by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hdiff_id : ((u + A) * p + (v + B) * q) * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) -
          W * ((∑ j ∈ Finset.univ.erase i, uV j) * p + vV i * q) =
          (q - p) * ((∑ j ∈ Finset.univ.erase i, uV j) * (∑ j ∈ Finset.univ.erase i, vV j) - dV i) := by
        have h1 : (∑ j ∈ Finset.univ.erase i, uV j) + uV i = u + A := by
          rw [← hsum_u, add_comm]; exact Finset.add_sum_erase _ _ (Finset.mem_univ i)
        have h2 : (∑ j ∈ Finset.univ.erase i, vV j) + vV i = v + B := by
          rw [← hsum_v, add_comm]; exact Finset.add_sum_erase _ _ (Finset.mem_univ i)
        rw [show W = (u + A) + (v + B) by linarith only [hW_eq], ← h1, ← h2]; dsimp [dV]; ring
      have hprod_ge : dV i ≤ (∑ j ∈ Finset.univ.erase i, uV j) * (∑ j ∈ Finset.univ.erase i, vV j) := by
        have hd_other : ∑ j ∈ Finset.univ.erase i, dV j ≤ (∑ j ∈ Finset.univ.erase i, uV j) * (∑ j ∈ Finset.univ.erase i, vV j) :=
          calc _ = ∑ j ∈ Finset.univ.erase i, uV j * vV j := rfl
            _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, uV j * vV k :=
                  Finset.sum_le_sum fun j hj => Finset.single_le_sum (fun k _ => (mul_pos (hu_pos j) (hv_pos k)).le) hj
            _ = _ := (Finset.sum_mul_sum _ _ uV vV).symm
        have hdi_le : dV i ≤ ∑ j ∈ Finset.univ.erase i, dV j := by
          have h1 := hi0_max i (Finset.mem_univ i)
          have hsum_eq : ∑ j : Fin m, dV j = c + d := by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          have h2 := Finset.add_sum_erase Finset.univ dV (Finset.mem_univ i)
          linarith only [h1, hbal, hsum_eq, h2]
        linarith only [hd_other, hdi_le]
      have hmul : W * ((∑ j ∈ Finset.univ.erase i, uV j) * p + vV i * q) ≤
          (μ * W) * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) := by
        have h1 : (u + A) * p + (v + B) * q = μ * W := by linarith only [hmass]
        have hnn : 0 ≤ (q - p) * ((∑ j ∈ Finset.univ.erase i, uV j) * (∑ j ∈ Finset.univ.erase i, vV j) - dV i) :=
          mul_nonneg (by linarith only [hpq]) (by linarith only [hprod_ge])
        rw [← h1]; linarith only [hdiff_id, hnn]
      have hdiv : (μ * W) * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) / W =
          μ * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) := by field_simp [hW_pos.ne']
      have hle' := (le_div_iff₀ hW_pos).mpr (show ((∑ j ∈ Finset.univ.erase i, uV j) * p + vV i * q) * W ≤
          (μ * W) * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) by linarith only [hmul])
      linarith only [hle', hdiv]
    · -- Incomparable quadratic: `U * P² + V * Q² + (c + d) * P * Q ≥ 0` since `4 U V ≥ (c + d)²`!
      set P := p - r; set Q := q - r
      let U : ℝ := (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j else 0
      let V : ℝ := (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then vV i * vV j else 0
      have hU_nn : 0 ≤ U := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => by split_ifs; exact (mul_pos (hu_pos i) (hu_pos j)).le; exact le_rfl)
      have hsum_d : ∑ i : Fin m, dV i = c + d := by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hdi_le_half : ∀ i : Fin m, dV i ≤ (c + d) / 2 := fun i => by
        linarith [hi0_max i (Finset.mem_univ i)]
      have hsum_d2 : ∑ i : Fin m, (dV i) ^ 2 ≤ (c + d) ^ 2 / 2 := by
        calc ∑ i, (dV i) ^ 2 ≤ ∑ i, ((c + d) / 2) * dV i :=
                Finset.sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hdi_le_half i) (hd_pos i).le
          _ = ((c + d) / 2) * ∑ i, dV i := (Finset.mul_sum _ _ _).symm
          _ = (c + d) ^ 2 / 2 := by rw [hsum_d]; ring
      have hoff_d : (c + d) ^ 2 / 2 ≤ ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then dV i * dV j else 0 := by
        have htot : (c + d) ^ 2 = (∑ i, (dV i) ^ 2) + ∑ i, ∑ j, if i ≠ j then dV i * dV j else 0 := by
          rw [← hsum_d, sq, Finset.sum_mul, Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _]
          have hsq : ∑ i : Fin m, (dV i) ^ 2 = ∑ i, ∑ j, if i = j then dV i * dV j else 0 :=
            Finset.sum_congr rfl fun i _ => by simp [sq]
          rw [hsq, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by
              by_cases h : i = j <;> simp [h]
        linarith
      have h4UV : (c + d) ^ 2 ≤ 4 * U * V := by
        -- Use `(∑_{i≠j} u_i u_j) * (∑_{k≠l} v_k v_l) ≥ (∑_{i≠j} d_i d_j)²`? No, Cauchy-Schwarz!
        -- Even easier: `2 U * 2 V = (∑_{i≠j} u_i u_j)(∑_{i≠j} v_i v_j) ≥ (∑_{i≠j} d_i d_j) * ...` — WAIT!
        -- Check units! `d = u v` has degree 2, so `d²` has degree 4 = `u² v² = U V`!
        -- `(∑_{i≠j} u_i u_j)(∑_{i≠j} v_i v_j) ≥ ∑_{i≠j} u_i u_j v_i v_j = ∑_{i≠j} d_i d_j`!
        -- That's `(2 U)(2 V) = 4 U V ≥ ∑_{i≠j} d_i d_j ≥ (c + d)² / 2`, Wait — we need `4 U V ≥ (c + d)²`!
        -- AHA! Each unordered pair `{i, j}` gives `d_i d_j` ONCE in `U * V = (∑_{i<j} u_i u_j)(∑_{k<l} v_k v_l) ≥ ∑_{i<j} d_i d_j`!
        -- Check: `∑_{i<j} d_i d_j = (1/2) ∑_{i≠j} d_i d_j ≥ (c + d)² / 4`!
        -- SO `U * V ≥ (c + d)² / 4`, i.e., `4 U V ≥ (c + d)²`!
        -- In ordered pairs: `∑_{i≠j} ∑_{k≠l} u_i u_j v_k v_l` contains `(i, j, i, j)` AND `(i, j, j, i)`!
        have hsum_pair : ∀ (i j : Fin m), i ≠ j →
            2 * (dV i * dV j) ≤ ∑ k : Fin m, ∑ l : Fin m, if k ≠ l then uV i * uV j * (vV k * vV l) else 0 := by
          intro i j hij
          have hsub : ({(i, j), (j, i)} : Finset (Fin m × Fin m)) ⊆ Finset.univ.filter fun p => p.1 ≠ p.2 := fun p hp => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> simp [hij, hij.symm]
          have hne_p : ((i, j) : Fin m × Fin m) ≠ (j, i) := fun h => hij (congrArg Prod.fst h)
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : Fin m × Fin m => uV i * uV j * (vV p.1 * vV p.2)) hsub
            fun p _ _ => mul_nonneg (mul_pos (hu_pos i) (hu_pos j)).le (mul_pos (hv_pos p.1) (hv_pos p.2)).le
          rw [Finset.sum_pair hne_p] at hle
          rw [show ∑ k : Fin m, ∑ l : Fin m, (if k ≠ l then uV i * uV j * (vV k * vV l) else 0) =
              ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2), uV i * uV j * (vV p.1 * vV p.2) by
            rw [Finset.sum_filter, Fintype.sum_prod_type]]
          dsimp [dV]; linarith
        have hprod : 2 * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then dV i * dV j else 0) ≤ (2 * U) * (2 * V) := by
          have h2U : 2 * U = ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j else 0 := by dsimp [U]; ring
          have h2V : 2 * V = ∑ k : Fin m, ∑ l : Fin m, if k ≠ l then vV k * vV l else 0 := by dsimp [V]; ring
          rw [h2U, h2V, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i ≠ j
          · simp only [ite_eq_left hij]
            calc 2 * (dV i * dV j) ≤ ∑ k, ∑ l, if k ≠ l then uV i * uV j * (vV k * vV l) else 0 := hsum_pair i j hij
              _ = uV i * uV j * ∑ k, ∑ l, if k ≠ l then vV k * vV l else 0 := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
          · simp only [ite_eq_right hij, mul_zero, zero_mul, le_refl]
        linarith
      have hquad : (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j * ((if i = i0 then p else p) - r) * ((if j = i0 then p else p) - r) else 0) +
          (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then vV i * vV j * ((if i = i0 then q else q) - r) * ((if j = i0 then q else q) - r) else 0) +
          (∑ i : Fin m, dV i * ((if i = i0 then p else p) - r) * ((if i = i0 then q else q) - r)) =
          U * P ^ 2 + V * Q ^ 2 + (c + d) * P * Q := by
        simp only [ite_self]
        have h1 : (1 / 2 : ℝ) * (∑ i, ∑ j, if i ≠ j then uV i * uV j * P * P else 0) = U * P ^ 2 := by
          dsimp [U]; rw [mul_assoc]; congr 1
          calc (∑ i, ∑ j, if i ≠ j then uV i * uV j * P * P else 0)
              = ∑ i, ∑ j, (if i ≠ j then uV i * uV j else 0) * P ^ 2 :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            _ = (∑ i, ∑ j, if i ≠ j then uV i * uV j else 0) * P ^ 2 := by
                  simp_rw [← Finset.sum_mul]
        have h2 : (1 / 2 : ℝ) * (∑ i, ∑ j, if i ≠ j then vV i * vV j * Q * Q else 0) = V * Q ^ 2 := by
          dsimp [V]; rw [mul_assoc]; congr 1
          calc (∑ i, ∑ j, if i ≠ j then vV i * vV j * Q * Q else 0)
              = ∑ i, ∑ j, (if i ≠ j then vV i * vV j else 0) * Q ^ 2 :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            _ = (∑ i, ∑ j, if i ≠ j then vV i * vV j else 0) * Q ^ 2 := by
                  simp_rw [← Finset.sum_mul]
        have h3 : ∑ i, dV i * P * Q = (c + d) * P * Q := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_d]
        rw [h1, h2, h3]
      dsimp only at *; dsimp only [P, Q] at hquad; rw [hquad]
      by_cases hU0 : U = 0
      · exfalso
        have hU_pos : 0 < U := by
          let j1 : Fin m := ⟨(i0.val + 1) % m, Nat.mod_lt _ (by omega)⟩
          have hne : i0 ≠ j1 := fun h => by
            have hv := congrArg Fin.val h; dsimp [j1] at hv; have hlt0 := i0.isLt
            by_cases hlt : i0.val + 1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show i0.val + 1 = m by omega, Nat.mod_self] at hv; omega
          have h1 : uV i0 * uV j1 ≤ ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then uV i * uV j else 0 :=
            (le_trans (by simp [hne]) (Finset.single_le_sum (f := fun j => if i0 ≠ j then uV i0 * uV j else 0)
              (fun j _ => by split_ifs; exact (mul_pos (hu_pos i0) (hu_pos j)).le; exact le_rfl) (Finset.mem_univ j1))).trans
            (Finset.single_le_sum (f := fun i => ∑ j, if i ≠ j then uV i * uV j else 0)
              (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs; exact (mul_pos (hu_pos i) (hu_pos j)).le; exact le_rfl) (Finset.mem_univ i0))
          have hpos : 0 < uV i0 * uV j1 := mul_pos (hu_pos i0) (hu_pos j1)
          dsimp [U]; linarith only [h1, hpos]
        exact hU_pos.ne' hU0
      · have hU_pos : 0 < U := lt_of_le_of_ne hU_nn (Ne.symm hU0)
        have hkey : 4 * U * (U * P ^ 2 + V * Q ^ 2 + (c + d) * P * Q) =
            (2 * U * P + (c + d) * Q) ^ 2 + (4 * U * V - (c + d) ^ 2) * Q ^ 2 := by ring
        have hR : 0 ≤ (2 * U * P + (c + d) * Q) ^ 2 + (4 * U * V - (c + d) ^ 2) * Q ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [h4UV]) (sq_nonneg _))
        exact nonneg_of_mul_nonneg_right (hkey ▸ hR) (by linarith only [hU_pos])
  · -- **Heavy Case `c > d`:** 4 knots `(0,0,0,0) → (0,0,(b+d)/(b+c),1) → (0,(c-d)/(a+c),1,1) → (1,1,1,1)`!
    push Not at hbal
    have ha_pos : 0 < a := mul_pos (hu_pos i0) hA_pos
    have hb_pos : 0 < b := mul_pos (hv_pos i0) hB_pos
    have hc_pos : 0 < c := mul_pos (hu_pos i0) (hv_pos i0)
    let M1 : ℝ := v * ((b + d) / (b + c)) + B
    let M2 : ℝ := u * ((c - d) / (a + c)) + v + B
    have hM1_pos : 0 < M1 := add_pos (mul_pos hv0 (div_pos (by linarith only [hb_pos, hd_pos_sum]) (by linarith only [hb_pos, hc_pos]))) hB_pos
    have hM1_nn : 0 ≤ M1 := hM1_pos.le
    have hM1_le_M2 : M1 ≤ M2 := by
      dsimp [M1, M2]
      have h1 : (b + d) / (b + c) ≤ 1 := (div_le_one (by linarith only [hb_pos, hc_pos])).mpr (by linarith only [hbal])
      have h2 : 0 ≤ u * ((c - d) / (a + c)) :=
        mul_nonneg hu0.le (div_nonneg (by linarith only [hbal]) (by linarith only [ha_pos, hc_pos]))
      nlinarith only [hv0, h1, h2]
    have hM2_le_W : M2 ≤ W := by
      dsimp [M2]; rw [hW_eq]
      have h1 : (c - d) / (a + c) ≤ 1 := (div_le_one (by linarith only [ha_pos, hc_pos])).mpr (by linarith only [ha_pos, hd_pos_sum])
      nlinarith only [hu0, h1, hA_pos]
    have hex_seg : ∃ p x y q : ℝ,
        0 ≤ p ∧ p ≤ x ∧ x ≤ y ∧ y ≤ q ∧ q ≤ 1 ∧
        A * p + u * x + v * y + B * q = μ * W ∧
        p * (1 - y) = 0 ∧ p * (1 - q) = 0 ∧ x * (1 - q) = 0 ∧
        c * (y - x) = a * (x - p) + b * (q - y) + d * (q - p) := by
      by_cases h1 : μ * W ≤ M1
      · let t : ℝ := μ * W / M1
        have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hμ0 hW_pos.le) hM1_pos.le
        have ht1 : t ≤ 1 := (div_le_one hM1_pos).mpr h1
        refine ⟨0, 0, t * ((b + d) / (b + c)), t, le_rfl, le_rfl,
          mul_nonneg ht0 (div_nonneg (by linarith only [hb_pos, hd_pos_sum]) (by linarith only [hb_pos, hc_pos])),
          by have : (b + d) / (b + c) ≤ 1 := (div_le_one (by linarith only [hb_pos, hc_pos])).mpr (by linarith only [hbal]); nlinarith only [ht0, this],
          ht1, ?_, by ring, by ring, by ring, ?_⟩
        · have htM : t * M1 = μ * W := div_mul_cancel₀ _ hM1_pos.ne'
          dsimp [M1] at htM; linarith only [htM]
        · have hne : b + c ≠ 0 := by linarith only [hb_pos, hc_pos]
          field_simp [hne]; ring
      · by_cases h2 : μ * W ≤ M2
        · let t : ℝ := if M1 = M2 then 0 else (μ * W - M1) / (M2 - M1)
          have ht0 : 0 ≤ t := by
            dsimp [t]; split_ifs with heq
            · exact le_rfl
            · exact div_nonneg (by linarith only [h1]) (by linarith only [lt_of_le_of_ne hM1_le_M2 heq])
          have ht1 : t ≤ 1 := by
            dsimp [t]; split_ifs with heq
            · exact zero_le_one
            · exact (div_le_one (by linarith only [lt_of_le_of_ne hM1_le_M2 heq])).mpr (by linarith only [h2])
          let x : ℝ := t * ((c - d) / (a + c))
          let y : ℝ := (1 - t) * ((b + d) / (b + c)) + t
          have hxy : x ≤ y := by
            have h1' : (c - d) / (a + c) ≤ 1 := (div_le_one (by linarith only [ha_pos, hc_pos])).mpr (by linarith only [ha_pos, hd_pos_sum])
            have h2' : 0 ≤ (1 - t) * ((b + d) / (b + c)) := mul_nonneg (by linarith only [ht1]) (div_nonneg (by linarith only [hb_pos, hd_pos_sum]) (by linarith only [hb_pos, hc_pos]))
            dsimp [x, y]; nlinarith only [ht0, h1', h2']
          have hy1 : y ≤ 1 := by
            have h1' : (b + d) / (b + c) ≤ 1 := (div_le_one (by linarith only [hb_pos, hc_pos])).mpr (by linarith only [hbal])
            dsimp [y]; nlinarith only [ht1, h1']
          refine ⟨0, x, y, 1, le_rfl,
            mul_nonneg ht0 (div_nonneg (by linarith only [hbal]) (by linarith only [ha_pos, hc_pos])), hxy, hy1, le_rfl, ?_,
            by ring, by ring, by ring, ?_⟩
          · have htM : t * (M2 - M1) = μ * W - M1 := by
              dsimp [t]; split_ifs with heq
              · linarith only [h1, h2, heq]
              · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm heq))
            dsimp [x, y, M1, M2] at htM ⊢; linarith only [htM]
          · dsimp [x, y]; field_simp [(by linarith only [ha_pos, hc_pos] : a + c ≠ 0), (by linarith only [hb_pos, hc_pos] : b + c ≠ 0)]; ring
        · let t : ℝ := (μ * W - M2) / (W - M2)
          have hW_gt : M2 < W := by
            dsimp [M2]; rw [hW_eq]
            have h1' : (c - d) / (a + c) < 1 := (div_lt_one (by linarith only [ha_pos, hc_pos])).mpr (by linarith only [ha_pos, hd_pos_sum])
            nlinarith only [hu0, h1', hA_pos]
          have ht0 : 0 ≤ t := div_nonneg (by linarith only [h2]) (by linarith only [hW_gt])
          have ht1 : t ≤ 1 := (div_le_one (by linarith only [hW_gt])).mpr (by
            have : μ * W ≤ W := mul_le_of_le_one_left hW_pos.le hμ1
            linarith only [this])
          let p : ℝ := t
          let x : ℝ := (1 - t) * ((c - d) / (a + c)) + t
          have hpx : p ≤ x := by
            have h0' : 0 ≤ (1 - t) * ((c - d) / (a + c)) := mul_nonneg (by linarith only [ht1]) (div_nonneg (by linarith only [hbal]) (by linarith only [ha_pos, hc_pos]))
            dsimp [p, x]; linarith only [h0']
          have hx1 : x ≤ 1 := by
            have h1' : (c - d) / (a + c) ≤ 1 := (div_le_one (by linarith only [ha_pos, hc_pos])).mpr (by linarith only [ha_pos, hd_pos_sum])
            dsimp [x]; nlinarith only [ht1, h1']
          refine ⟨p, x, 1, 1, ht0, hpx, hx1, le_rfl, le_rfl, ?_,
            by ring, by ring, by ring, ?_⟩
          · have htM : t * (W - M2) = μ * W - M2 := div_mul_cancel₀ _ (by linarith only [hW_gt])
            dsimp [p, x, M2] at htM ⊢; rw [hW_eq] at htM ⊢; linarith only [htM]
          · dsimp [p, x]; field_simp [(by linarith only [ha_pos, hc_pos] : a + c ≠ 0)]; ring
    obtain ⟨p, x, y, q, hp0, hpx, hxy, hyq, hq1, hmass, h1e, h2e, h3e, h4⟩ := hex_seg
    have hμ_mid : x ≤ μ ∧ μ ≤ y := by
      have h1 : A * (x - p) ≤ v * (y - x) := by
        have h' : u * (v * (y - x) - A * (x - p)) = b * (q - y) + d * (q - p) := by
          dsimp [a, b, c] at h4 ⊢; linarith only [h4]
        have hnn : 0 ≤ b * (q - y) + d * (q - p) :=
          add_nonneg (mul_nonneg hb_pos.le (by linarith only [hyq])) (mul_nonneg hd_pos_sum.le (by linarith only [hpx, hxy, hyq]))
        have : 0 ≤ v * (y - x) - A * (x - p) := nonneg_of_mul_nonneg_right (h' ▸ hnn) hu0
        linarith only [this]
      have h2 : B * (q - y) ≤ u * (y - x) := by
        have h' : v * (u * (y - x) - B * (q - y)) = a * (x - p) + d * (q - p) := by
          dsimp [a, b, c] at h4 ⊢; linarith only [h4]
        have hnn : 0 ≤ a * (x - p) + d * (q - p) :=
          add_nonneg (mul_nonneg ha_pos.le (by linarith only [hpx])) (mul_nonneg hd_pos_sum.le (by linarith only [hpx, hxy, hyq]))
        have : 0 ≤ u * (y - x) - B * (q - y) := nonneg_of_mul_nonneg_right (h' ▸ hnn) hv0
        linarith only [this]
      constructor
      · have hle : W * x ≤ μ * W := by
          rw [← hmass, hW_eq]
          have : 0 ≤ B * (q - x) := mul_nonneg hB_pos.le (by linarith only [hxy, hyq])
          linarith only [h1, this]
        exact le_of_mul_le_mul_right (by linarith only [hle]) hW_pos
      · have hle : μ * W ≤ W * y := by
          rw [← hmass, hW_eq]
          have : 0 ≤ A * (y - p) := mul_nonneg hA_pos.le (by linarith only [hpx, hxy])
          linarith only [h2, this]
        exact le_of_mul_le_mul_right (by linarith only [hle]) hW_pos
    refine hbuild p x y q hp0 hpx hxy hyq hq1 hmass ⟨h1e, h2e, h3e⟩ ?_ ?_ hμ_mid ?_
    · -- Heavy cone inequality using `(4)`!
      dsimp only
      intro C hC
      obtain ⟨htop_le, hbot_le, hpair⟩ := hcone_le C hC
      have hsum_top : ∑ j ∈ rest, u * uV j * C (top i0) (top j) ≤ a * C (top i0) (bot i0) := by
        calc _ ≤ ∑ j ∈ rest, u * uV j * C (top i0) (bot i0) :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                  (htop_le i0 j (Finset.mem_erase.mp hj).1.symm) (mul_pos (hu_pos i0) (hu_pos j)).le
          _ = a * C (top i0) (bot i0) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hsum_bot : ∑ j ∈ rest, v * vV j * C (bot j) (bot i0) ≤ b * C (top i0) (bot i0) := by
        calc _ ≤ ∑ j ∈ rest, v * vV j * C (top i0) (bot i0) :=
                Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
                  (hbot_le i0 j (Finset.mem_erase.mp hj).1.symm) (mul_pos (hv_pos i0) (hv_pos j)).le
          _ = b * C (top i0) (bot i0) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hstep : (q - p) * d * C (top i0) (bot i0) + (q - p) * ∑ j ∈ rest, dV j * C (top j) (bot j) =
          (q - p) * ∑ j ∈ rest, dV j * (C (top i0) (bot i0) + C (top j) (bot j)) := by
        rw [mul_assoc, ← mul_add]; congr 1
        rw [show d * C (top i0) (bot i0) = ∑ j ∈ rest, dV j * C (top i0) (bot i0) from Finset.sum_mul rest dV _,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hsub_eq : (y - x) * c * C (top i0) (bot i0) - (x - p) * (a * C (top i0) (bot i0)) -
          (q - y) * (b * C (top i0) (bot i0)) = (q - p) * d * C (top i0) (bot i0) := by
        calc _ = (c * (y - x) - a * (x - p) - b * (q - y)) * C (top i0) (bot i0) := by ring
          _ = (d * (q - p)) * C (top i0) (bot i0) := by rw [show c * (y - x) - a * (x - p) - b * (q - y) = d * (q - p) by linarith only [h4]]
          _ = _ := by ring
      have hpair_nn : 0 ≤ (q - p) * ∑ j ∈ rest, dV j * (C (top i0) (bot i0) + C (top j) (bot j)) :=
        mul_nonneg (by linarith only [hpx, hxy, hyq]) (Finset.sum_nonneg fun j hj =>
          mul_nonneg (hd_pos j).le (hpair i0 j (Finset.mem_erase.mp hj).1.symm))
      have h1t : (x - p) * ∑ j ∈ rest, u * uV j * C (top i0) (top j) ≤ (x - p) * (a * C (top i0) (bot i0)) :=
        mul_le_mul_of_nonneg_left hsum_top (by linarith only [hpx])
      have h2b : (q - y) * ∑ j ∈ rest, v * vV j * C (bot j) (bot i0) ≤ (q - y) * (b * C (top i0) (bot i0)) :=
        mul_le_mul_of_nonneg_left hsum_bot (by linarith only [hyq])
      linarith only [h1t, h2b, hstep, hsub_eq, hpair_nn]
    · -- Heavy exceptional up-sets `U_i` using `(4)`!
      dsimp only
      intro i
      let Ui := (Finset.univ.erase i).image top ∪ {bot i}
      have hdisj : Disjoint ((Finset.univ.erase i).image top) {bot i} :=
        Finset.disjoint_singleton_right.mpr fun hm => by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; cases finSumFinEquiv.injective hj
      have hUi_w : ∑ z ∈ Ui, w z = (∑ j ∈ Finset.univ.erase i, uV j) + vV i := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (finSumFinEquiv.injective h))]
      have hUi_m : ∑ z ∈ Ui, w z * (if finSumFinEquiv.symm z = Sum.inl i0 then x
          else if finSumFinEquiv.symm z = Sum.inr i0 then y
          else match finSumFinEquiv.symm z with | Sum.inl _ => p | Sum.inr _ => q) =
          (∑ j ∈ Finset.univ.erase i, uV j * (if j = i0 then x else p)) +
          vV i * (if i = i0 then y else q) := by
        rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (finSumFinEquiv.injective h))]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by
            by_cases h : j = i0 <;> simp only [top, uV, Equiv.symm_apply_apply, h, ↓reduceIte, Sum.inl.injEq, reduceCtorEq]
        · by_cases h : i = i0 <;> simp only [bot, vV, Equiv.symm_apply_apply, h, ↓reduceIte, Sum.inr.injEq, reduceCtorEq]
      rw [hUi_w, hUi_m]
      suffices hdiff : 0 ≤ (μ * W) * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) -
          W * ((∑ j ∈ Finset.univ.erase i, uV j * (if j = i0 then x else p)) +
               vV i * (if i = i0 then y else q)) by
        have hdiv : (μ * W) * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) / W =
            μ * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) := by field_simp [hW_pos.ne']
        have hle' := (le_div_iff₀ hW_pos).mpr (show ((∑ j ∈ Finset.univ.erase i, uV j * (if j = i0 then x else p)) +
            vV i * (if i = i0 then y else q)) * W ≤ (μ * W) * ((∑ j ∈ Finset.univ.erase i, uV j) + vV i) by
          linarith only [hdiff])
        linarith only [hle', hdiv]
      rw [← hmass]
      by_cases hi0 : i = i0
      · subst hi0
        have hsum_t : ∑ j ∈ Finset.univ.erase i, uV j * (if j = i then x else p) = A * p := by
          rw [Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_erase.mp hj).1], ← Finset.sum_mul]
        simp only [↓reduceIte, hsum_t, hW_eq]
        change 0 ≤ (A * p + u * x + v * y + B * q) * (A + v) - (u + A + v + B) * (A * p + v * y)
        have hid : (A * p + u * x + v * y + B * q) * (A + v) - (u + A + v + B) * (A * p + v * y) =
            (a * (x - p) + b * (q - y) - c * (y - x)) + A * B * (q - p) := by
          dsimp [a, b, c]; ring
        rw [hid, show a * (x - p) + b * (q - y) - c * (y - x) = -d * (q - p) by linarith only [h4],
          show -d * (q - p) + A * B * (q - p) = (A * B - d) * (q - p) by ring]
        exact mul_nonneg (by linarith only [hd_le_AB]) (by linarith only [hpx, hxy, hyq])
      · have hi_rest : i ∈ rest := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
        let N : ℝ := ∑ j ∈ rest.erase i, uV j
        let J : ℝ := ∑ j ∈ rest.erase i, vV j
        have hN_nn : 0 ≤ N := Finset.sum_nonneg fun j _ => (hu_pos j).le
        have hJ_nn : 0 ≤ J := Finset.sum_nonneg fun j _ => (hv_pos j).le
        have hA_eq : A = uV i + N := (Finset.add_sum_erase rest uV hi_rest).symm
        have hB_eq : B = vV i + J := (Finset.add_sum_erase rest vV hi_rest).symm
        have hd_ge : dV i ≤ d := Finset.single_le_sum (fun j _ => (hd_pos j).le) hi_rest
        have he_erase : Finset.univ.erase i = insert i0 (rest.erase i) := by
          ext j; simp only [rest, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true]
          exact ⟨fun h => if h0 : j = i0 then Or.inl h0 else Or.inr ⟨h, h0⟩,
                 fun h => h.elim (fun h0 => h0 ▸ Ne.symm hi0) (fun h1 => h1.1)⟩
        have hi0_not : i0 ∉ rest.erase i := fun hm =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl
        have hsum_u : ∑ j ∈ Finset.univ.erase i, uV j = u + N := by
          rw [he_erase, Finset.sum_insert hi0_not]
        have hsum_t : ∑ j ∈ Finset.univ.erase i, uV j * (if j = i0 then x else p) = u * x + N * p := by
          rw [he_erase, Finset.sum_insert hi0_not]; simp only [↓reduceIte]
          congr 1; rw [Finset.sum_congr rfl fun j hj => by
            rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1], ← Finset.sum_mul]
        rw [hsum_u, hsum_t, ite_eq_right hi0, hW_eq, hA_eq, hB_eq]
        have hid : ((uV i + N) * p + u * x + v * y + (vV i + J) * q) * (u + N + vV i) -
            (u + (uV i + N) + v + (vV i + J)) * (u * x + N * p + vV i * q) =
            (c * (y - x) - u * uV i * (x - p) - v * vV i * (q - y) - dV i * (q - p)) +
            v * N * (y - p) + u * J * (q - x) + N * J * (q - p) := by
          dsimp [c, dV]; ring
        have hterm1 : c * (y - x) - u * uV i * (x - p) - v * vV i * (q - y) - dV i * (q - p) =
            u * N * (x - p) + v * J * (q - y) + (d - dV i) * (q - p) := by
          have ha_eq : a = u * (uV i + N) := by dsimp [a]; rw [hA_eq]
          have hb_eq : b = v * (vV i + J) := by dsimp [b]; rw [hB_eq]
          rw [h4, ha_eq, hb_eq]; ring
        rw [hid, hterm1]
        have h1 : 0 ≤ u * N * (x - p) := mul_nonneg (mul_nonneg (hu_pos i0).le hN_nn) (by linarith)
        have h2 : 0 ≤ v * J * (q - y) := mul_nonneg (mul_nonneg (hv_pos i0).le hJ_nn) (by linarith)
        have h3 : 0 ≤ (d - dV i) * (q - p) := mul_nonneg (by linarith) (by linarith)
        have h4' : 0 ≤ v * N * (y - p) := mul_nonneg (mul_nonneg (hv_pos i0).le hN_nn) (by linarith)
        have h5 : 0 ≤ u * J * (q - x) := mul_nonneg (mul_nonneg (hu_pos i0).le hJ_nn) (by linarith)
        have h6 : 0 ≤ N * J * (q - p) := mul_nonneg (mul_nonneg hN_nn hJ_nn) (by linarith)
        linarith
    · -- Heavy incomparable quadratic: exact Astra #2 SoS identity `(218)-(219)`!
      exact s23_crown_heavy_quad m i0 uV vV hu_pos hv_pos p x y q r hpx hxy hyq hA_pos hB_pos hd_pos_sum hcd_le_ab h4

/-- Full Parabolic Envelope `PE` (`∀ θ ∈ [-2, 2]`, all `C ∈ R(Crown_m)`) on every weighted crown `Crown_m` (`m ≥ 2`)! -/
theorem crownPoset_full_PE (m : ℕ) (hm : 2 ≤ m)
    (w : Fin (m + m) → ℝ) (hw : ∀ i, 0 < w i)
    (C : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) (hC : IsotoneSkewConeR (crownPoset m) C) :
    ParabolicEnvelopeHoldsGen (posetSymE (crownPoset m)) (posetSkewU (crownPoset m) + C) w := by
  have hrev_sq : StrongQuadSionPE (crownPoset m).rev := by
    let σ : Fin (m + m) ≃ Fin (m + m) :=
      finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m) (Fin m)).trans finSumFinEquiv)
    have hadj : ∀ x y : Fin (m + m), (crownPoset m).rev.adj (σ x) (σ y) = (crownPoset m).adj x y :=
      fun x y => by
        change (crownPoset m).adj (σ y) (σ x) = (crownPoset m).adj x y
        dsimp [crownPoset, σ]
        rcases hx : finSumFinEquiv.symm x with i | j <;> rcases hy : finSumFinEquiv.symm y with i' | j' <;>
          simp only [Equiv.sumComm_apply, Equiv.symm_apply_apply, Sum.swap_inl, Sum.swap_inr]
        exact decide_eq_decide.mpr (not_congr eq_comm)
    intro w' hw' s hs M hM0 hMle
    let w'' : Fin (m + m) → ℝ := fun i => w' (σ i)
    have hW_eq : ∑ i, w'' i = ∑ i, w' i := σ.sum_comp w'
    obtain ⟨m', hm'_bd, hm'_sum, hm'_up, hm'_C, hm'_Q⟩ :=
      strongQuadSionPE_crown m hm w'' (fun i => hw' _) s hs M hM0 (by rwa [hW_eq])
    let mv : Fin (m + m) → ℝ := fun i => m' (σ.symm i)
    refine ⟨mv, fun i => by simpa [mv, w''] using hm'_bd (σ.symm i),
      by rw [← σ.sum_comp mv]; simpa [mv] using hm'_sum,
      fun U hU => by
        let U' : Finset (Fin (m + m)) := Finset.univ.filter fun i => σ i ∈ U
        have hU' : IsUpSet (crownPoset m) U' := fun x hx y hyx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU _ (Finset.mem_filter.mp hx).2 _ (by rw [hadj]; exact hyx)⟩
        have hsm : ∑ i ∈ U, mv i = ∑ i ∈ U', m' i := by
          rw [show ∑ i ∈ U, mv i = ∑ i, if i ∈ U then mv i else 0 by rw [← Finset.sum_filter]; simp,
            ← σ.sum_comp]; simp [mv, U', Finset.sum_filter]
        have hsw : ∑ i ∈ U, w' i = ∑ i ∈ U', w'' i := by
          rw [show ∑ i ∈ U, w' i = ∑ i, if i ∈ U then w' i else 0 by rw [← Finset.sum_filter]; simp,
            ← σ.sum_comp]; simp [w'', U', Finset.sum_filter]
        rw [hsm, hsw, ← hW_eq]; exact hm'_up U' hU',
      fun C' hC' => by
        let C'' : Matrix (Fin (m + m)) (Fin (m + m)) ℝ := Matrix.of fun i j => C' (σ i) (σ j)
        have hC'' : IsotoneSkewConeR (crownPoset m) C'' :=
          ⟨fun i j => hC'.1 _ _,
           fun u v huv => hC'.2.1 _ _ (by rw [hadj]; exact huv),
           fun u v z huv h1 h2 h3 h4 h5 h6 => hC'.2.2 _ _ _ (by rw [hadj]; exact huv)
             (fun h => h1 (σ.injective h)) (fun h => h2 (σ.injective h))
             (by rw [hadj]; exact h3) (by rw [hadj]; exact h4)
             (by rw [hadj]; exact h5) (by rw [hadj]; exact h6)⟩
        have hseq : ∑ i, ∑ j, mv i * C' i j * w' j = ∑ i, ∑ j, m' i * C'' i j * w'' j := by
          rw [← σ.sum_comp]; exact Finset.sum_congr rfl fun i _ => by rw [← σ.sum_comp]; simp [mv, C'', w'']
        rw [hseq]; exact hm'_C C'' hC'',
      by
        have hQeq : posetQuadQ (crownPoset m).rev w' s mv = posetQuadQ (crownPoset m) w'' s m' := by
          unfold posetQuadQ; rw [← σ.sum_comp]
          exact Finset.sum_congr rfl fun x _ => by rw [← σ.sum_comp]; simp [hadj, mv, w'']
        have hsqeq : ∑ i, (mv i - w' i) ^ 2 = ∑ i, (m' i - w'' i) ^ 2 := by
          rw [← σ.sum_comp]; simp [mv, w'']
        rw [hQeq, hsqeq, ← hW_eq]; exact hm'_Q⟩
  exact strongQuadSionPE_implies_full_PE (crownPoset m)
    (strongQuadSionPE_crown m hm) hrev_sq w hw C hC

/-! ### Part 3 — Two-Ball-Preserving Arc-Deletion `PE` (`Astra #2 §3.1`) &
    Cycle-Power Tight-Vertex `PKER` Isolation (`Astra #2 §1.1`) -/

private lemma s23_twoBall_del_diff {n : ℕ} (D0 D : OrientedDigraph n)
    (hsub : ∀ i j : Fin n, D.adj i j = true → D0.adj i j = true)
    (hball : ∀ i j : Fin n, D.cumBall 2 i j = D0.cumBall 2 i j)
    (c : ℝ) (_hc : 1 / 2 < c) (w : Fin n → ℝ) (_hw_nn : ∀ i, 0 ≤ w i) :
    let s : ℝ := (2 * c + 1) / (2 * c - 1)
    let y : Fin n → ℝ := fun i => w i * if 0 < (D0.eLambdaMat c).mulVec w i then 1 else s ^ 2
    dotProduct y ((D.eLambdaMat c).mulVec w) =
      dotProduct y ((D0.eLambdaMat c).mulVec w) -
      ∑ i : Fin n, ∑ j : Fin n,
        if D0.adj i j = true ∧ D.adj i j = false then
          ((1 + c) * y i * w j - (c - 1) * y j * w i) else 0 := by
  intro s y
  have hent : ∀ i j : Fin n, D.eLambdaMat c i j =
      D0.eLambdaMat c i j -
        (1 + c) * (if D0.adj i j = true ∧ D.adj i j = false then 1 else 0) +
        (c - 1) * (if D0.adj j i = true ∧ D.adj j i = false then 1 else 0) := fun i j => by
    simp only [OrientedDigraph.eLambdaMat, OrientedDigraph.symCoreMat, OrientedDigraph.adjMat,
      OrientedDigraph.twoBallMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, hball i j, hball j i]
    have hA : (if D.adj i j = true then (1 : ℝ) else 0) =
        (if D0.adj i j = true then 1 else 0) - (if D0.adj i j = true ∧ D.adj i j = false then 1 else 0) := by
      cases hd : D.adj i j <;> cases hd0 : D0.adj i j
      · norm_num
      · norm_num
      · exact absurd (hd0.symm.trans (hsub i j hd)) Bool.false_ne_true
      · norm_num
    have hAT : (if D.adj j i = true then (1 : ℝ) else 0) =
        (if D0.adj j i = true then 1 else 0) - (if D0.adj j i = true ∧ D.adj j i = false then 1 else 0) := by
      cases hd : D.adj j i <;> cases hd0 : D0.adj j i
      · norm_num
      · norm_num
      · exact absurd (hd0.symm.trans (hsub j i hd)) Bool.false_ne_true
      · norm_num
    rw [hA, hAT]; ring
  have hdiff : dotProduct y ((D0.eLambdaMat c).mulVec w) - dotProduct y ((D.eLambdaMat c).mulVec w) =
      ∑ i : Fin n, ∑ j : Fin n,
        if D0.adj i j = true ∧ D.adj i j = false then
          ((1 + c) * y i * w j - (c - 1) * y j * w i) else 0 := by
    have h1 : dotProduct y ((D0.eLambdaMat c).mulVec w) - dotProduct y ((D.eLambdaMat c).mulVec w) =
        (∑ i, ∑ j, (1 + c) * (if D0.adj i j = true ∧ D.adj i j = false then y i * w j else 0)) -
        (∑ i, ∑ j, (c - 1) * (if D0.adj j i = true ∧ D.adj j i = false then y i * w j else 0)) := by
      dsimp only [dotProduct, Matrix.mulVec]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hent i j]; split_ifs <;> ring
    have hsw : ∑ i : Fin n, ∑ j : Fin n, (c - 1) * (if D0.adj j i = true ∧ D.adj j i = false then y i * w j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, (c - 1) * (if D0.adj i j = true ∧ D.adj i j = false then y j * w i else 0) :=
      Finset.sum_comm
    rw [h1, hsw, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  linarith

private lemma s23_del_term_pos {c : ℝ} (hc : 1 / 2 < c) :
    let s : ℝ := (2 * c + 1) / (2 * c - 1)
    0 < 1 + c - max (c - 1) 0 * s ^ 2 := by
  intro s
  by_cases h1 : c ≤ 1
  · rw [max_eq_right (by linarith)]; linarith
  · push Not at h1; rw [max_eq_left (by linarith)]
    have hden : 0 < 2 * c - 1 := by linarith
    have heq : 1 + c - (c - 1) * s ^ 2 = 2 / (2 * c - 1) ^ 2 := by
      have hden2 : (2 * c - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden.ne'
      apply (eq_div_iff hden2).mpr
      dsimp only [s]; rw [div_pow]
      calc (1 + c - (c - 1) * ((2 * c + 1) ^ 2 / (2 * c - 1) ^ 2)) * (2 * c - 1) ^ 2
          = (1 + c) * (2 * c - 1) ^ 2 - (c - 1) * ((2 * c + 1) ^ 2 / (2 * c - 1) ^ 2 * (2 * c - 1) ^ 2) := by ring
        _ = (1 + c) * (2 * c - 1) ^ 2 - (c - 1) * (2 * c + 1) ^ 2 := by rw [div_mul_cancel₀ _ hden2]
        _ = 2 := by ring
    rw [heq]; positivity

/-- **`Astra #2 §3.1` (Two-Ball-Preserving Arc-Deletion `PE` Transfer):**
    Deleting any subset of arcs from `D0` while preserving `H_2(D) = H_2(D0)` transfers
    `ParabolicEnvelopeHolds` from `D0` to `D`! -/
theorem twoBall_preserving_arcDeletion_pe {n : ℕ} (D0 D : OrientedDigraph n)
    (hsub : ∀ i j : Fin n, D.adj i j = true → D0.adj i j = true)
    (hball : ∀ i j : Fin n, D.cumBall 2 i j = D0.cumBall 2 i j)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hPE : ParabolicEnvelopeHolds D0 w) :
    ParabolicEnvelopeHolds D w := by
  rw [parabolicEnvelope_iff_twoLevel_clipping D w hw_nn]
  have hclip0 := (parabolicEnvelope_iff_twoLevel_clipping D0 w hw_nn).mp hPE
  have hstep : ∀ (E0 E : OrientedDigraph n),
      (∀ i j : Fin n, E.adj i j = true → E0.adj i j = true) →
      (∀ i j : Fin n, E.cumBall 2 i j = E0.cumBall 2 i j) →
      ∀ c : ℝ, 1 / 2 < c →
        let s : ℝ := (2 * c + 1) / (2 * c - 1)
        (∑ i : Fin n, w i * max ((E0.eLambdaMat c).mulVec w i) 0 ≤
          s ^ 2 * ∑ i : Fin n, w i * max (-((E0.eLambdaMat c).mulVec w i)) 0) →
        (∑ i : Fin n, w i * max ((E.eLambdaMat c).mulVec w i) 0 ≤
          s ^ 2 * ∑ i : Fin n, w i * max (-((E.eLambdaMat c).mulVec w i)) 0) := by
    intro E0 E hs hb c hc s h0
    have hden : 0 < 2 * c - 1 := by linarith
    have hs1 : 1 ≤ s := by dsimp [s]; rw [le_div_iff₀ hden]; linarith
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    let S0 : Finset (Fin n) := Finset.univ.filter fun i => 0 < (E0.eLambdaMat c).mulVec w i
    let y : Fin n → ℝ := fun i => w i * if 0 < (E0.eLambdaMat c).mulVec w i then 1 else s ^ 2
    have hcut0 := cut_minimization_identity (E0.eLambdaMat c) hs1 w hw_nn
    have hy0_le : dotProduct y ((E0.eLambdaMat c).mulVec w) ≤ 0 := by
      have := hcut0.2.2.mp h0; obtain ⟨S', hS'⟩ := this; exact (hcut0.1 S').trans hS'
    have hdiff := s23_twoBall_del_diff E0 E hs hb c hc w hw_nn
    have hdel_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        if E0.adj i j = true ∧ E.adj i j = false then
          ((1 + c) * y i * w j - (c - 1) * y j * w i) else 0 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split_ifs
        · have hyi_lo : w i ≤ y i := by dsimp [y]; split_ifs <;> nlinarith [hw_nn i]
          have hyj_lo : w j ≤ y j := by dsimp [y]; split_ifs <;> nlinarith [hw_nn j]
          have hyj_hi : y j ≤ s ^ 2 * w j := by dsimp [y]; split_ifs <;> nlinarith [hw_nn j]
          have hcoef := s23_del_term_pos hc
          have h1 : (1 + c) * w i * w j ≤ (1 + c) * y i * w j := by
            calc (1 + c) * w i * w j = (1 + c) * w j * w i := by ring
              _ ≤ (1 + c) * w j * y i := mul_le_mul_of_nonneg_left hyi_lo (by nlinarith [hw_nn j])
              _ = (1 + c) * y i * w j := by ring
          have h2 : (c - 1) * y j * w i ≤ max (c - 1) 0 * s ^ 2 * w i * w j := by
            by_cases hc1 : c ≤ 1
            · have hm_nn : 0 ≤ max (c - 1) 0 * s ^ 2 * w i * w j :=
                mul_nonneg (mul_nonneg (mul_nonneg (le_max_right (c - 1) 0) (sq_nonneg s)) (hw_nn i)) (hw_nn j)
              have hneg : (c - 1) * y j * w i ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw_nn j])) (hw_nn i)
              linarith
            · push Not at hc1
              rw [max_eq_left (by linarith)]
              calc (c - 1) * y j * w i = (c - 1) * w i * y j := by ring
                _ ≤ (c - 1) * w i * (s ^ 2 * w j) := mul_le_mul_of_nonneg_left hyj_hi (by nlinarith [hw_nn i])
                _ = (c - 1) * s ^ 2 * w i * w j := by ring
          have hdiff_lb : (1 + c - max (c - 1) 0 * s ^ 2) * (w i * w j) ≤ (1 + c) * y i * w j - (c - 1) * y j * w i := by linarith
          exact (mul_nonneg hcoef.le (mul_nonneg (hw_nn i) (hw_nn j))).trans hdiff_lb
        · exact le_rfl
    have hcutD := cut_minimization_identity (E.eLambdaMat c) hs1 w hw_nn
    exact hcutD.2.2.mpr ⟨S0, by
      have hy_eq : (fun i => w i * if i ∈ S0 then 1 else s ^ 2) = y := by
        ext i; simp [S0, y]
      dsimp only; rw [hy_eq]; linarith⟩
  intro c hc
  exact ⟨hstep D0 D hsub hball c hc (hclip0 c hc).1,
    hstep D0.rev D.rev (fun i j h => hsub j i h) (fun i j => by
      have hr : ∀ (E : OrientedDigraph n), E.rev.cumBall 2 i j = E.cumBall 2 j i := fun E => by
        apply Bool.eq_iff_iff.mpr; rw [E.rev.cumBall_two_eq_true_iff, E.cumBall_two_eq_true_iff]
        constructor
        · rintro (h1 | ⟨z, hiz, y, hzy, hyj⟩)
          · exact Or.inl h1
          · change y = j at hyj; subst y; exact Or.inr ⟨z, hzy, i, hiz, rfl⟩
        · rintro (h1 | ⟨z, hjz, y, hzi, hyi⟩)
          · exact Or.inl h1
          · change y = i at hyi; subst y; exact Or.inr ⟨z, hzi, j, hjz, rfl⟩
      rw [hr D, hr D0]; exact hball j i) c hc (hclip0 c hc).2⟩

/-- Strict consequence of `§3.1`: at strictly positive weights, deleting even one arc while
    preserving `H_2` rules out `M_D(c) w ≥ 0` whenever `D0` satisfies clipping. -/
theorem twoBall_preserving_strict_arcDeletion_no_nonneg_row {n : ℕ} (D0 D : OrientedDigraph n)
    (hsub : ∀ i j : Fin n, D.adj i j = true → D0.adj i j = true)
    (hball : ∀ i j : Fin n, D.cumBall 2 i j = D0.cumBall 2 i j)
    (hex : ∃ i j : Fin n, D0.adj i j = true ∧ D.adj i j = false)
    {c : ℝ} (hc : 1 / 2 < c) (w : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hclip0 : let s : ℝ := (2 * c + 1) / (2 * c - 1)
      ∑ i : Fin n, w i * max ((D0.eLambdaMat c).mulVec w i) 0 ≤
        s ^ 2 * ∑ i : Fin n, w i * max (-((D0.eLambdaMat c).mulVec w i)) 0) :
    ¬∀ i : Fin n, 0 ≤ ((D.eLambdaMat c).mulVec w) i := by
  intro hall
  have hden : 0 < 2 * c - 1 := by linarith
  let s : ℝ := (2 * c + 1) / (2 * c - 1)
  have hs1 : 1 ≤ s := by dsimp [s]; rw [le_div_iff₀ hden]; linarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  let y : Fin n → ℝ := fun i => w i * if 0 < (D0.eLambdaMat c).mulVec w i then 1 else s ^ 2
  have hcut0 := cut_minimization_identity (D0.eLambdaMat c) hs1 w (fun i => (hw_pos i).le)
  have hy0_le : dotProduct y ((D0.eLambdaMat c).mulVec w) ≤ 0 := by
    obtain ⟨S', hS'⟩ := hcut0.2.2.mp hclip0; exact (hcut0.1 S').trans hS'
  have hdiff := s23_twoBall_del_diff D0 D hsub hball c hc w (fun i => (hw_pos i).le)
  obtain ⟨i0, j0, h0, h1⟩ := hex
  have hpt_nn : ∀ i j : Fin n, 0 ≤ if D0.adj i j = true ∧ D.adj i j = false then
      ((1 + c) * y i * w j - (c - 1) * y j * w i) else 0 := fun i j => by
    split_ifs
    · have hyi_lo : w i ≤ y i := by dsimp [y]; split_ifs <;> nlinarith [hw_pos i]
      have hyj_lo : w j ≤ y j := by dsimp [y]; split_ifs <;> nlinarith [hw_pos j]
      have hyj_hi : y j ≤ s ^ 2 * w j := by dsimp [y]; split_ifs <;> nlinarith [hw_pos j]
      have hcoef := s23_del_term_pos hc
      have h1' : (1 + c) * w i * w j ≤ (1 + c) * y i * w j := by
        calc (1 + c) * w i * w j = (1 + c) * w j * w i := by ring
          _ ≤ (1 + c) * w j * y i := mul_le_mul_of_nonneg_left hyi_lo (by nlinarith [hw_pos j])
          _ = (1 + c) * y i * w j := by ring
      have h2' : (c - 1) * y j * w i ≤ max (c - 1) 0 * s ^ 2 * w i * w j := by
        by_cases hc1 : c ≤ 1
        · have hm_nn : 0 ≤ max (c - 1) 0 * s ^ 2 * w i * w j :=
            mul_nonneg (mul_nonneg (mul_nonneg (le_max_right (c - 1) 0) (sq_nonneg s)) (hw_pos i).le) (hw_pos j).le
          have hneg : (c - 1) * y j * w i ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw_pos j])) (hw_pos i).le
          linarith
        · push Not at hc1; rw [max_eq_left (by linarith)]
          calc (c - 1) * y j * w i = (c - 1) * w i * y j := by ring
            _ ≤ (c - 1) * w i * (s ^ 2 * w j) := mul_le_mul_of_nonneg_left hyj_hi (by nlinarith [hw_pos i])
            _ = (c - 1) * s ^ 2 * w i * w j := by ring
      exact (mul_nonneg hcoef.le (mul_nonneg (hw_pos i).le (hw_pos j).le)).trans (by linarith)
    · exact le_rfl
  have hdel_pos : 0 < ∑ i : Fin n, ∑ j : Fin n,
      if D0.adj i j = true ∧ D.adj i j = false then
        ((1 + c) * y i * w j - (c - 1) * y j * w i) else 0 := by
    have hpt0 : 0 < (1 + c) * y i0 * w j0 - (c - 1) * y j0 * w i0 := by
      have hyi_lo : w i0 ≤ y i0 := by dsimp [y]; split_ifs <;> nlinarith [hw_pos i0]
      have hyj_lo : w j0 ≤ y j0 := by dsimp [y]; split_ifs <;> nlinarith [hw_pos j0]
      have hyj_hi : y j0 ≤ s ^ 2 * w j0 := by dsimp [y]; split_ifs <;> nlinarith [hw_pos j0]
      have hcoef := s23_del_term_pos hc
      have h1' : (1 + c) * w i0 * w j0 ≤ (1 + c) * y i0 * w j0 := by
        calc (1 + c) * w i0 * w j0 = (1 + c) * w j0 * w i0 := by ring
          _ ≤ (1 + c) * w j0 * y i0 := mul_le_mul_of_nonneg_left hyi_lo (by nlinarith [hw_pos j0])
          _ = (1 + c) * y i0 * w j0 := by ring
      have h2' : (c - 1) * y j0 * w i0 ≤ max (c - 1) 0 * s ^ 2 * w i0 * w j0 := by
        by_cases hc1 : c ≤ 1
        · have : 0 ≤ max (c - 1) 0 * s ^ 2 * w i0 * w j0 :=
            mul_nonneg (mul_nonneg (mul_nonneg (le_max_right (c - 1) 0) (sq_nonneg s)) (hw_pos i0).le) (hw_pos j0).le
          have : (c - 1) * y j0 * w i0 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw_pos j0])) (hw_pos i0).le
          linarith
        · push Not at hc1; rw [max_eq_left (by linarith)]
          calc (c - 1) * y j0 * w i0 = (c - 1) * w i0 * y j0 := by ring
            _ ≤ (c - 1) * w i0 * (s ^ 2 * w j0) := mul_le_mul_of_nonneg_left hyj_hi (by nlinarith [hw_pos i0])
            _ = (c - 1) * s ^ 2 * w i0 * w j0 := by ring
      nlinarith [mul_pos (hw_pos i0) (hw_pos j0)]
    refine lt_of_lt_of_le (by simpa [h0, h1] using hpt0)
      ((Finset.single_le_sum (fun j _ => hpt_nn i0 j) (Finset.mem_univ j0)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hpt_nn i j) (Finset.mem_univ i0)))
  have hyD_nn : 0 ≤ dotProduct y ((D.eLambdaMat c).mulVec w) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by dsimp [y]; split_ifs <;> exact mul_nonneg (hw_pos i).le (by positivity)) (hall i)
  linarith

/-- **`Astra #2 §1.1` (Cycle-Power Tight-Vertex `PKER` Isolation — Already Under `QFree(2)`!):**
    For `c > 1/2`, if an `OrientedDigraph n` contains a `k`-power of an `h`-cycle (`k ≥ 1`)
    where every cycle vertex satisfies `R_i = -2 (M(c) 1)_i ≤ 0` (i.e. `0 ≤ (M(c) 1)_i`)
    and at least one cycle vertex has total out-degree `k`, then EVERY cycle vertex has
    `outDeg = inDeg = k`, isolating the exact bare cycle power! -/
theorem cyclePower_tightVertex_pker_regular {n h k : ℕ} (hh : 0 < h) (hk : 1 ≤ k)
    {c : ℝ} (hc : 1 / 2 < c) (D : OrientedDigraph n)
    (v : Fin h → Fin n) (hv_inj : Function.Injective v)
    (hpow : ∀ (i : Fin h) (j : ℕ), 1 ≤ j → j ≤ k →
      D.adj (v i) (v ⟨(i.val + j) % h, Nat.mod_lt _ hh⟩) = true)
    (hres : ∀ i : Fin h, 0 ≤ ((D.eLambdaMat c).mulVec (fun _ => 1)) (v i))
    (htight : ∃ i0 : Fin h, (D.outNbrs (v i0)).card = k) :
    ∀ i : Fin h,
      (D.outNbrs (v i)).card = k ∧
      (D.inNbrs (v i)).card = k ∧
      D.outNbrs (v i) = (Finset.Icc 1 k).image (fun j => v ⟨(i.val + j) % h, Nat.mod_lt _ hh⟩) ∧
      D.inNbrs (v i) = (Finset.Icc 1 k).image (fun j => v ⟨(i.val + h - j) % h, Nat.mod_lt _ hh⟩) := by
  let sh : Fin h → ℕ → Fin h := fun i r => ⟨(i.val + r) % h, Nat.mod_lt _ hh⟩
  -- Step 1: No digons / loops forces `2 * k < h`!
  have h2kh : 2 * k < h := by
    by_contra hle; push Not at hle
    by_cases h1 : h ≤ k
    · have ha := hpow ⟨0, hh⟩ h (by omega) h1
      have h0 : (⟨(0 + h) % h, Nat.mod_lt _ hh⟩ : Fin h) = ⟨0, hh⟩ := Fin.ext (by simp)
      rw [h0, D.irrefl] at ha; cases ha
    · have ha := hpow ⟨0, hh⟩ (h - k) (by omega) (by omega)
      have hb := hpow ⟨(0 + (h - k)) % h, Nat.mod_lt _ hh⟩ k hk le_rfl
      have h0 : (⟨((0 + (h - k)) % h + k) % h, Nat.mod_lt _ hh⟩ : Fin h) = ⟨0, hh⟩ := by
        apply Fin.ext; dsimp
        rw [Nat.mod_add_mod, show 0 + (h - k) + k = h by omega, Nat.mod_self]
      rw [h0] at hb
      rw [D.antisymm _ _ ha] at hb; cases hb
  have hsh_inj : ∀ (i : Fin h) (r1 r2 : ℕ), r1 < h → r2 < h → sh i r1 = sh i r2 → r1 = r2 := by
    intro i r1 r2 hr1 hr2 heq
    have h1 := congrArg Fin.val heq; dsimp [sh] at h1
    have := congrArg (fun z => (z + h - i.val) % h) h1
    have ha := (s23_mod_diff_eq_iff h i.val ((i.val + r1) % h) r1 hh i.isLt (Nat.mod_lt _ hh) hr1).mpr rfl
    have hb := (s23_mod_diff_eq_iff h i.val ((i.val + r2) % h) r2 hh i.isLt (Nat.mod_lt _ hh) hr2).mpr rfl
    rw [ha, hb] at this; exact this
  have hsh_add : ∀ (i : Fin h) (r1 r2 : ℕ), sh (sh i r1) r2 = sh i (r1 + r2) := fun i r1 r2 =>
    Fin.ext (by dsimp [sh]; rw [Nat.mod_add_mod, add_assoc])
  have hsh_eq_sub : ∀ (i : Fin h) (j : ℕ), j ≤ h →
      (⟨(i.val + h - j) % h, Nat.mod_lt _ hh⟩ : Fin h) = sh i (h - j) := fun i j hj =>
    Fin.ext (by dsimp [sh]; rw [show i.val + h - j = i.val + (h - j) by omega])
  have hpow_in : ∀ (i : Fin h) (j : ℕ), 1 ≤ j → j ≤ k → D.adj (v (sh i (h - j))) (v i) = true := by
    intro i j hj1 hjk
    have ha := hpow (sh i (h - j)) j hj1 hjk
    have heq : sh (sh i (h - j)) j = i := by
      rw [hsh_add]; apply Fin.ext; dsimp [sh]
      rw [show h - j + j = h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    change D.adj (v (sh i (h - j))) (v (sh (sh i (h - j)) j)) = true at ha
    rwa [heq] at ha
  -- Step 2: Row inequality `s⁺ + s⁻ ≤ (2c + 1) p - (2c - 1) q`.
  have hrow_le : ∀ i : Fin h,
      ((D.kOutBall 2 (v i) \ D.outNbrs (v i)).card : ℝ) +
      ((D.kInBall 2 (v i) \ D.inNbrs (v i)).card : ℝ) ≤
        (2 * c + 1) * ((D.outNbrs (v i)).card : ℝ) - (2 * c - 1) * ((D.inNbrs (v i)).card : ℝ) := fun i => by
    have hsubO : D.outNbrs (v i) ⊆ D.kOutBall 2 (v i) := fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 (v i) w).mpr
        ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
    have hsubI : D.inNbrs (v i) ⊆ D.kInBall 2 (v i) := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u (v i)).mpr
        ⟨1, le_rfl, by omega, ⟨v i, (Finset.mem_filter.mp hu).2, rfl⟩⟩⟩
    have hO : ((D.kOutBall 2 (v i) \ D.outNbrs (v i)).card : ℝ) + ((D.outNbrs (v i)).card : ℝ) =
        ((D.kOutBall 2 (v i)).card : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubO
    have hI : ((D.kInBall 2 (v i) \ D.inNbrs (v i)).card : ℝ) + ((D.inNbrs (v i)).card : ℝ) =
        ((D.kInBall 2 (v i)).card : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubI
    have hm := hres i; rw [eLambdaMat_mulVec_ones] at hm; linarith
  -- Step 3: Universal `q_i ≥ k` and `s_i⁻ ≥ k` for EVERY `i : Fin h`!
  have hI_pow_sub : ∀ i : Fin h, (Finset.Icc 1 k).image (fun j => v (sh i (h - j))) ⊆ D.inNbrs (v i) :=
    fun i w hw => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow_in i j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2⟩
  have hO_pow_sub : ∀ i : Fin h, (Finset.Icc 1 k).image (fun j => v (sh i j)) ⊆ D.outNbrs (v i) :=
    fun i w hw => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow i j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2⟩
  have hcard_O_pow : ∀ i : Fin h, ((Finset.Icc 1 k).image (fun j => v (sh i j))).card = k := fun i => by
    rw [Finset.card_image_of_injOn fun r1 hr1 r2 hr2 heq =>
      hsh_inj i r1 r2 (by have := (Finset.mem_Icc.mp hr1).2; omega)
        (by have := (Finset.mem_Icc.mp hr2).2; omega) (hv_inj heq), Nat.card_Icc]; omega
  have hcard_I_pow : ∀ i : Fin h, ((Finset.Icc 1 k).image (fun j => v (sh i (h - j)))).card = k := fun i => by
    rw [Finset.card_image_of_injOn fun r1 hr1 r2 hr2 heq => by
      have h1 := (Finset.mem_Icc.mp hr1).1; have h2 := (Finset.mem_Icc.mp hr1).2
      have h3 := (Finset.mem_Icc.mp hr2).1; have h4 := (Finset.mem_Icc.mp hr2).2
      have := hsh_inj i (h - r1) (h - r2) (by omega) (by omega) (hv_inj heq); omega, Nat.card_Icc]; omega
  have hq_ge : ∀ i : Fin h, k ≤ (D.inNbrs (v i)).card := fun i => by
    rw [← hcard_I_pow i]; exact Finset.card_le_card (hI_pow_sub i)
  have hsm_ge : ∀ i : Fin h, k ≤ (D.kInBall 2 (v i) \ D.inNbrs (v i)).card := fun i => by
    let Pset : Finset ℕ := (Finset.Icc 1 (h - 1)).filter fun r => D.adj (v (sh i r)) (v i) = true
    have hPne : Pset.Nonempty := ⟨h - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hpow_in i 1 le_rfl hk⟩⟩
    let r0 := Pset.min' hPne
    have hr0_mem := Finset.min'_mem Pset hPne
    have hr0_le : r0 ≤ h - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr0_mem).1).2
    have hr0_adj : D.adj (v (sh i r0)) (v i) = true := (Finset.mem_filter.mp hr0_mem).2
    have hr0_gt : k < r0 := by
      by_contra hle; push Not at hle
      have hr0_pos : 1 ≤ r0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr0_mem).1).1
      have ha := hpow i r0 hr0_pos hle
      rw [D.antisymm _ _ ha] at hr0_adj; cases hr0_adj
    let img := (Finset.Icc 1 k).image fun j => v (sh i (r0 - j))
    have himg_sub : img ⊆ D.kInBall 2 (v i) \ D.inNbrs (v i) := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have hj1 := (Finset.mem_Icc.mp hj).1; have hjk := (Finset.mem_Icc.mp hj).2
      have hstep : D.adj (v (sh i (r0 - j))) (v (sh i r0)) = true := by
        have ha := hpow (sh i (r0 - j)) j hj1 hjk
        have heq : sh (sh i (r0 - j)) j = sh i r0 := by
          rw [hsh_add]; congr 1; omega
        change D.adj (v (sh i (r0 - j))) (v (sh (sh i (r0 - j)) j)) = true at ha
        rwa [heq] at ha
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 _ _).mpr ⟨2, by omega, le_rfl, ⟨v (sh i r0), hstep, v i, hr0_adj, rfl⟩⟩⟩,
        fun hmem => ?_⟩
      have hlt : r0 - j ∈ Pset := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, (Finset.mem_filter.mp hmem).2⟩
      have := Finset.min'_le Pset (r0 - j) hlt; omega
    have himg_card : img.card = k := by
      rw [Finset.card_image_of_injOn fun r1 hr1 r2 hr2 heq => by
        have h1 := (Finset.mem_Icc.mp hr1).2; have h2 := (Finset.mem_Icc.mp hr2).2
        have := hsh_inj i (r0 - r1) (r0 - r2) (by omega) (by omega) (hv_inj heq); omega, Nat.card_Icc]; omega
    rw [← himg_card]; exact Finset.card_le_card himg_sub
  -- Step 4: Characterize any low vertex `p_i = k`: `q_i = k`, exact 2-ball, and `i + k` is low!
  let Low : Finset (Fin h) := Finset.univ.filter fun i => (D.outNbrs (v i)).card = k
  have hlow_char : ∀ i ∈ Low,
      (D.inNbrs (v i)).card = k ∧
      D.outNbrs (v i) = (Finset.Icc 1 k).image (fun j => v (sh i j)) ∧
      D.inNbrs (v i) = (Finset.Icc 1 k).image (fun j => v (sh i (h - j))) ∧
      D.kOutBall 2 (v i) = (Finset.Icc 1 (2 * k)).image (fun j => v (sh i j)) ∧
      sh i k ∈ Low := fun i hi => by
    have hpi : (D.outNbrs (v i)).card = k := (Finset.mem_filter.mp hi).2
    have hO_eq : D.outNbrs (v i) = (Finset.Icc 1 k).image (fun j => v (sh i j)) :=
      (Finset.eq_of_subset_of_card_le (hO_pow_sub i) (by rw [hcard_O_pow i, hpi])).symm
    let B2_ext := (Finset.Icc (k + 1) (2 * k)).image fun j => v (sh i j)
    have hB2_ext_sub : B2_ext ⊆ D.kOutBall 2 (v i) \ D.outNbrs (v i) := fun w hw => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have hj1 := (Finset.mem_Icc.mp hj).1; have hj2 := (Finset.mem_Icc.mp hj).2
      have hstep : D.adj (v (sh i k)) (v (sh i j)) = true := by
        have ha := hpow (sh i k) (j - k) (by omega) (by omega)
        have heq : sh (sh i k) (j - k) = sh i j := by rw [hsh_add]; congr 1; omega
        change D.adj (v (sh i k)) (v (sh (sh i k) (j - k))) = true at ha
        rwa [heq] at ha
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 _ _).mpr ⟨2, by omega, le_rfl,
          ⟨v (sh i k), hpow i k hk le_rfl, v (sh i j), hstep, rfl⟩⟩⟩, fun hmem => ?_⟩
      rw [hO_eq] at hmem; obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hmem
      have := hsh_inj i r j (by have := (Finset.mem_Icc.mp hr).2; omega) (by omega) (hv_inj heq)
      have := (Finset.mem_Icc.mp hr).2; omega
    have hB2_ext_card : B2_ext.card = k := by
      rw [Finset.card_image_of_injOn fun r1 hr1 r2 hr2 heq =>
        hsh_inj i r1 r2 (by have := (Finset.mem_Icc.mp hr1).2; omega)
          (by have := (Finset.mem_Icc.mp hr2).2; omega) (hv_inj heq), Nat.card_Icc]; omega
    have hsp_ge : k ≤ (D.kOutBall 2 (v i) \ D.outNbrs (v i)).card := by
      rw [← hB2_ext_card]; exact Finset.card_le_card hB2_ext_sub
    have hrow := hrow_le i; rw [hpi] at hrow
    have hqR : (k : ℝ) ≤ ((D.inNbrs (v i)).card : ℝ) := by exact_mod_cast hq_ge i
    have hsmR : (k : ℝ) ≤ ((D.kInBall 2 (v i) \ D.inNbrs (v i)).card : ℝ) := by exact_mod_cast hsm_ge i
    have hspR : (k : ℝ) ≤ ((D.kOutBall 2 (v i) \ D.outNbrs (v i)).card : ℝ) := by exact_mod_cast hsp_ge
    have hqi : (D.inNbrs (v i)).card = k := by
      have : ((D.inNbrs (v i)).card : ℝ) = (k : ℝ) := by nlinarith
      exact_mod_cast this
    have hspi : (D.kOutBall 2 (v i) \ D.outNbrs (v i)).card = k := by
      have : ((D.kOutBall 2 (v i) \ D.outNbrs (v i)).card : ℝ) = (k : ℝ) := by nlinarith
      exact_mod_cast this
    have hI_eq : D.inNbrs (v i) = (Finset.Icc 1 k).image (fun j => v (sh i (h - j))) :=
      (Finset.eq_of_subset_of_card_le (hI_pow_sub i) (by rw [hcard_I_pow i, hqi])).symm
    have hB2_ext_eq : D.kOutBall 2 (v i) \ D.outNbrs (v i) = B2_ext :=
      (Finset.eq_of_subset_of_card_le hB2_ext_sub (by rw [hB2_ext_card, hspi])).symm
    have hB2_eq : D.kOutBall 2 (v i) = (Finset.Icc 1 (2 * k)).image (fun j => v (sh i j)) := by
      have hsubO : D.outNbrs (v i) ⊆ D.kOutBall 2 (v i) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 (v i) w).mpr
          ⟨1, le_rfl, by omega, ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩⟩
      rw [← Finset.sdiff_union_of_subset hsubO, hB2_ext_eq, hO_eq, ← Finset.image_union]
      congr 1; ext j; simp; omega
    have hlow_next : sh i k ∈ Low := by
      have hsub : D.outNbrs (v (sh i k)) ⊆ B2_ext := fun w hw => by
        have hkw := (Finset.mem_filter.mp hw).2
        have hwB : w ∈ D.kOutBall 2 (v i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 (v i) w).mpr ⟨2, by omega, le_rfl,
            ⟨v (sh i k), hpow i k hk le_rfl, w, hkw, rfl⟩⟩⟩
        rw [hB2_eq] at hwB; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hwB
        have hr1 := (Finset.mem_Icc.mp hr).1; have hr2 := (Finset.mem_Icc.mp hr).2
        by_cases hgt : k < r
        · exact Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hr2⟩, rfl⟩
        · by_cases heq : r = k
          · subst heq; rw [D.irrefl] at hkw; cases hkw
          · have ha := hpow (sh i r) (k - r) (by omega) (by omega)
            have heq' : sh (sh i r) (k - r) = sh i k := by rw [hsh_add]; congr 1; omega
            change D.adj (v (sh i r)) (v (sh (sh i r) (k - r))) = true at ha
            rw [heq'] at ha; rw [D.antisymm _ _ ha] at hkw; cases hkw
      have hle_k := (Finset.card_le_card hsub).trans_eq hB2_ext_card
      have hge_k : k ≤ (D.outNbrs (v (sh i k))).card :=
        (hcard_O_pow (sh i k)).symm.le.trans (Finset.card_le_card (hO_pow_sub (sh i k)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact ⟨hqi, hO_eq, hI_eq, hB2_eq, hlow_next⟩
  -- Step 5: `Low` is nonempty and closed under `±k`; show `Low = univ`!
  have hLow_ne : Low.Nonempty := by
    obtain ⟨i0, hi0⟩ := htight; exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hLow_prev : ∀ i ∈ Low, sh i (h - k) ∈ Low := fun i hi => by
    have hinj : Function.Injective (fun x : Fin h => sh x k) := fun x y heq => by
      have hv := congrArg Fin.val heq; dsimp [sh] at hv
      exact Fin.ext (by
        have h1 : ((x.val + k) % h + (h - k)) % h = x.val := by
          rw [Nat.mod_add_mod, show x.val + k + (h - k) = x.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        have h2 : ((y.val + k) % h + (h - k)) % h = y.val := by
          rw [Nat.mod_add_mod, show y.val + k + (h - k) = y.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        rw [← h1, hv, h2])
    have himg_sub : Low.image (fun x => sh x k) ⊆ Low := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (hlow_char x hx).2.2.2.2
    have himg_eq : Low.image (fun x => sh x k) = Low :=
      Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective _ hinj])
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (himg_eq.symm ▸ hi)
    have hxeq : x = sh i (h - k) := by
      rw [← heq, hsh_add]; apply Fin.ext; dsimp [sh]
      rw [show k + (h - k) = h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    rwa [← hxeq]
  have hLow_univ : ∀ i : Fin h, i ∈ Low := by
    by_contra hnot; push Not at hnot
    let NotLow : Finset (Fin h) := Finset.univ \ Low
    have hNL_ne : NotLow.Nonempty := by
      obtain ⟨j0, hj0⟩ := hnot; exact ⟨j0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj0⟩⟩
    let distSet : Fin h → Finset ℕ := fun x => (Finset.Icc 1 (h - 1)).filter fun r => sh x r ∈ Low
    have hdist_ne : ∀ x ∈ NotLow, (distSet x).Nonempty := fun x hx => by
      obtain ⟨b, hb⟩ := hLow_ne
      let r := (b.val + h - x.val) % h
      have hr_lt : r < h := Nat.mod_lt _ hh
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by
        have := (s23_mod_diff_zero_iff h x.val b.val hh x.isLt b.isLt).mp h0
        have : x = b := Fin.ext this
        exact (Finset.mem_sdiff.mp hx).2 (this ▸ hb)
      have hsh_eq : sh x r = b := Fin.ext (s23_mod_step_eq h b.val x.val hh b.isLt x.isLt)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, by omega⟩, hsh_eq ▸ hb⟩⟩
    let dist : Fin h → ℕ := fun x => if hx : x ∈ NotLow then (distSet x).min' (hdist_ne x hx) else h
    obtain ⟨j, hjNL, hjmin⟩ := Finset.exists_min_image NotLow dist hNL_ne
    let d := dist j
    have hd_mem := Finset.min'_mem (distSet j) (hdist_ne j hjNL)
    have hd_eq : d = (distSet j).min' (hdist_ne j hjNL) := dite_eq_left hjNL
    have hd_ge1 : 1 ≤ d := hd_eq ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
    have hd_lt_k : d < k := by
      by_contra hge; push Not at hge
      let b := sh j d
      have hbL : b ∈ Low := by dsimp only [b]; rw [hd_eq]; exact (Finset.mem_filter.mp hd_mem).2
      have hprev := hLow_prev b hbL
      have hpeq : sh b (h - k) = sh j (d - k) := by
        dsimp [b]; rw [hsh_add]; apply Fin.ext; dsimp [sh]
        rw [show j.val + (d + (h - k)) = j.val + (d - k) + h by omega, Nat.add_mod_right]
      rw [hpeq] at hprev
      have hdk_pos : 1 ≤ d - k := by
        by_contra h0; have : d = k := by omega
        rw [this, Nat.sub_self] at hprev
        have : sh j 0 = j := Fin.ext (by simp [sh, Nat.mod_eq_of_lt j.isLt])
        exact (Finset.mem_sdiff.mp hjNL).2 (this ▸ hprev)
      have hdk_lt : d - k < h := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).2; omega
      have hmem : d - k ∈ distSet j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, by omega⟩, hprev⟩
      have := Finset.min'_le (distSet j) (d - k) hmem; omega
    let b := sh j d
    have hbL : b ∈ Low := by dsimp only [b]; rw [hd_eq]; exact (Finset.mem_filter.mp hd_mem).2
    let p := sh b (h - k)
    have hpL : p ∈ Low := hLow_prev b hbL
    have hp_B2 := (hlow_char p hpL).2.2.2.1
    have hpj : D.adj (v p) (v j) = true := by
      have ha := hpow p (k - d) (by omega) (by omega)
      have heq : sh p (k - d) = j := by
        dsimp [p, b]; rw [hsh_add, hsh_add]; apply Fin.ext; dsimp [sh]
        rw [show j.val + (d + (h - k + (k - d))) = j.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      change D.adj (v p) (v (sh p (k - d))) = true at ha; rwa [heq] at ha
    have hpj_ge : k < (D.outNbrs (v j)).card := by
      have hge := Finset.card_le_card (hO_pow_sub j); rw [hcard_O_pow j] at hge
      have hne : (D.outNbrs (v j)).card ≠ k := fun heq =>
        (Finset.mem_sdiff.mp hjNL).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      omega
    have hex_extra : ∃ w ∈ D.outNbrs (v j), w ∉ (Finset.Icc 1 k).image (fun s => v (sh j s)) := by
      by_contra hall; push Not at hall
      have := (Finset.card_le_card hall).trans_eq (hcard_O_pow j); omega
    obtain ⟨w, hwO, hw_not⟩ := hex_extra
    have hjw : D.adj (v j) w = true := (Finset.mem_filter.mp hwO).2
    have hwB : w ∈ D.kOutBall 2 (v p) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 (v p) w).mpr ⟨2, by omega, le_rfl, ⟨v j, hpj, w, hjw, rfl⟩⟩⟩
    rw [hp_B2] at hwB; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hwB
    have hr1 := (Finset.mem_Icc.mp hr).1; have hr2 := (Finset.mem_Icc.mp hr).2
    have hr_gt_kd : k - d < r := by
      by_contra hle; push Not at hle
      by_cases heq : r = k - d
      · have hpr : sh p r = j := by
          dsimp [p, b]; rw [hsh_add, hsh_add]; apply Fin.ext; dsimp [sh]
          rw [show j.val + (d + (h - k + r)) = j.val + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        rw [hpr, D.irrefl] at hjw; cases hjw
      · have ha := hpow (sh p r) (k - d - r) (by omega) (by omega)
        have heq' : sh (sh p r) (k - d - r) = j := by
          dsimp [p, b]; rw [hsh_add, hsh_add, hsh_add]; apply Fin.ext; dsimp [sh]
          rw [show j.val + (d + (h - k + (r + (k - d - r)))) = j.val + h by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        change D.adj (v (sh p r)) (v (sh (sh p r) (k - d - r))) = true at ha
        rw [heq'] at ha; rw [D.antisymm _ _ ha] at hjw; cases hjw
    have hr_gt_2kd : 2 * k - d < r := by
      by_contra hle; push Not at hle
      apply hw_not
      refine Finset.mem_image.mpr ⟨r - (k - d), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      congr 1; dsimp [p, b]; rw [hsh_add, hsh_add]; apply Fin.ext; dsimp [sh]
      rw [show j.val + (d + (h - k + r)) = j.val + (r - (k - d)) + h by omega, Nat.add_mod_right]
    let uidx := sh p r
    have hu_in_gt : k < (D.inNbrs (v uidx)).card := by
      have hge := Finset.card_le_card (hI_pow_sub uidx); rw [hcard_I_pow uidx] at hge
      have hj_not : v j ∉ (Finset.Icc 1 k).image (fun s => v (sh uidx (h - s))) := by
        intro hm; obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hm
        have hs1 := (Finset.mem_Icc.mp hs).1; have hsk := (Finset.mem_Icc.mp hs).2
        have hj_eq : j = sh uidx (h - s) := hv_inj heq.symm
        have hstep1 : sh j (r - (k - d)) = uidx := by
          dsimp [uidx, p, b]; rw [hsh_add, hsh_add]; apply Fin.ext; dsimp [sh]
          rw [show j.val + (d + (h - k + r)) = j.val + (r - (k - d)) + h by omega, Nat.add_mod_right]
        have hstep2 : sh j (r - (k - d) - s) = sh j 0 := by
          have h1 : sh j (r - (k - d) - s) = sh uidx (h - s) := by
            rw [← hstep1, hsh_add]; apply Fin.ext; dsimp [sh]
            rw [show j.val + (r - (k - d) + (h - s)) = j.val + (r - (k - d) - s) + h by omega, Nat.add_mod_right]
          rw [h1, ← hj_eq]
          apply Fin.ext; dsimp [sh]; exact (Nat.mod_eq_of_lt j.isLt).symm
        have hzero : r - (k - d) - s = 0 := hsh_inj j (r - (k - d) - s) 0 (by omega) hh hstep2
        omega
      have hsub : insert (v j) ((Finset.Icc 1 k).image (fun s => v (sh uidx (h - s)))) ⊆ D.inNbrs (v uidx) :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjw⟩) (hI_pow_sub uidx)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hj_not, hcard_I_pow uidx] at hc; omega
    have hu_NL : uidx ∈ NotLow := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hL => by
      have := (hlow_char uidx hL).1; omega⟩
    have hbkL : sh b k ∈ Low := (hlow_char b hbL).2.2.2.2
    have hr_lt_2k : r < 2 * k := by
      by_contra hge; have heq : r = 2 * k := by omega
      have h1 : uidx = sh b k := by
        dsimp [uidx, p]; rw [heq, hsh_add]; apply Fin.ext; dsimp [sh]
        rw [show b.val + (h - k + 2 * k) = b.val + k + h by omega, Nat.add_mod_right]
      exact (Finset.mem_sdiff.mp hu_NL).2 (h1 ▸ hbkL)
    have hstep_bk : sh uidx (2 * k - r) = sh b k := by
      dsimp [uidx, p]; rw [hsh_add, hsh_add]; apply Fin.ext; dsimp [sh]
      rw [show b.val + (h - k + (r + (2 * k - r))) = b.val + k + h by omega, Nat.add_mod_right]
    have hmem : 2 * k - r ∈ distSet uidx := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hstep_bk ▸ hbkL⟩
    have hdu_le : dist uidx ≤ 2 * k - r := by
      dsimp only [dist]; rw [dite_eq_left hu_NL]; exact Finset.min'_le _ _ hmem
    have := hjmin uidx hu_NL
    omega
  intro i
  have h := hlow_char i (hLow_univ i)
  refine ⟨(Finset.mem_filter.mp (hLow_univ i)).2, h.1, h.2.1, ?_⟩
  rw [h.2.2.1]; refine Finset.image_congr fun j hj => ?_
  congr 1; exact (hsh_eq_sub i j (by have := (Finset.mem_Icc.mp hj).2; omega)).symm

end DATG.Capstone
