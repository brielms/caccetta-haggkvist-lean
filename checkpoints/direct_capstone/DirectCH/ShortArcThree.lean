import checkpoints.direct_capstone.DirectCH.ShortArcBound

/-! # The exact short-cycle incidence form of CH at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortArc
open Finset
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U] {D : V → V → Prop} {E : U → U → Prop}
    [DecidableRel D] [DecidableRel E] {w : V → ℝ} {v : U → ℝ} {c : ℝ}

open PathPrune.Separation

def Literal : Prop :=
  ∀ {G : CH.Digraph} {n r : ℕ}, 0 < n → 0 < r → CH.Loopless G n →
    CH.MinOutdegreeAtLeast G n r → n ≤ 3 * r →
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r)

def Incidence : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
    (∀ i, ¬D i i) → ∃ i, 3 * (outN D i).card + 1 ≤
      Fintype.card V + 2 * (outN (returns D) i).card

private theorem walk_of_cycle_edges {V : Type*} (D : V → V → Prop) (G : CH.Digraph) (f : ℕ → V)
    (he : ∀ i j, G i j = true → D (f i) (f j)) (rest : List ℕ) (prev target : ℕ)
    (hp : CH.EdgesFrom G prev rest) (hc : G (rest.getLastD prev) target = true) :
    hasWalk D (rest.length + 1) (f prev) (f target) := by
  induction rest generalizing prev with
  | nil => exact ⟨f target, he _ _ hc, rfl⟩
  | cons b rest ih =>
    exact ⟨f b, he _ _ hp.1, ih b hp.2 (by simpa only [List.getLastD_cons] using hc)⟩


theorem literal_iff_bound : Literal ↔ Bound (1 / 3) := by
  constructor
  · intro ch V _ _ _ D _ r hf hdeg
    classical
    let n := Fintype.card V
    have hn : 0 < n := Fintype.card_pos
    by_contra! bad
    have hc : n ≤ 3 * r := by
      change Fintype.card V ≤ 3 * r
      have lt : (Fintype.card V : ℝ) < 3 * (r : ℝ) + 1 := by linarith only [bad]
      have l : Fintype.card V < 3 * r + 1 := by exact_mod_cast lt
      omega
    have hr : 0 < r := by omega
    let e := Fintype.equivFin V
    let f (i : ℕ) := e.symm (if h : i < n then ⟨i, h⟩ else ⟨0, hn⟩)
    let G : CH.Digraph := fun i j => decide (D (f i) (f j))
    have he (i j) : G i j = true → D (f i) (f j) := of_decide_eq_true
    have hloop : CH.Loopless G n := by
      intro i _
      have hne : ¬ D (f i) (f i) := fun h => hf 1 (by decide) (by decide) (f i) ⟨f i, h, rfl⟩
      simp [G, hne]
    have hmin : CH.MinOutdegreeAtLeast G n r := by
      intro i _
      obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (hdeg (f i))
      let heads := s.image (fun v => (e v).val)
      refine ⟨heads.toList, ?_, heads.nodup_toList, ?_⟩
      · rw [Finset.length_toList, show heads = s.image (fun v => (e v).val) from rfl, Finset.card_image_of_injective _
          (show Function.Injective (fun v => (e v).val) from Fin.val_injective.comp e.injective)]; exact hcard
      · intro j hj
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hj)
        have hb : (e v).val < n := (e v).isLt
        have hfv : f (e v).val = v := by simp [f, hb]
        refine ⟨hb, decide_eq_true ?_⟩
        rw [hfv]; exact mem_outN.mp (hs hv)
    obtain ⟨cycle, hh, hlen⟩ := ch hn hr hloop hmin hc
    have hq' : CH.ceilDiv n r ≤ 3 := by
      apply (Nat.div_le_iff_le_mul_add_pred hr).mpr
      omega
    cases cycle with
    | nil => exact hh.elim
    | cons a rest =>
      exact hf (rest.length + 1) (by omega) (hlen.trans hq') (f a)
        (walk_of_cycle_edges D G f he rest a a hh.2.2.2.1 hh.2.2.2.2)
  intro bound G n r hn hr hloop hmin hnr
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have hf : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop bad k hk (h.trans hq)
  have e := bound (Fin n) (chAdj G n) r hf (ch_minOutdeg_to_finset_card hmin)
  rw [Fintype.card_fin] at e
  have u : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hnr
  linarith only [e, u]

theorem literal_iff_discount : Literal ↔ Discount (1 / 3) :=
  literal_iff_bound.trans (discount_iff (by norm_num)).symm

theorem literal_iff_incidence : Literal ↔ Incidence := by
  rw [literal_iff_bound, ← counts_iff (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  constructor
  · intro h V _ _ D _ ir
    obtain ⟨i, e⟩ := h V D ir
    refine ⟨i, ?_⟩
    have r : 3 * ((outN D i).card : ℝ) + 1 ≤
        (Fintype.card V : ℝ) + 2 * ((outN (returns D) i).card : ℝ) := by linarith only [e]
    exact_mod_cast r
  intro h V _ _ D _ ir
  obtain ⟨i, e⟩ := h V D ir
  have r : 3 * ((outN D i).card : ℝ) + 1 ≤
      (Fintype.card V : ℝ) + 2 * ((outN (returns D) i).card : ℝ) := by exact_mod_cast e
  exact ⟨i, by linarith only [r]⟩

end
end LeanCH.DirectCapstone.ShortArc
