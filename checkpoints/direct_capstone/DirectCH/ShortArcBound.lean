import checkpoints.direct_capstone.DirectCH.ShortArcProduct

/-! # A sharp coefficient transfer from three-free graphs to arbitrary digraphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortArc
open Finset
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U] {D : V → V → Prop} {E : U → U → Prop}
    [DecidableRel D] [DecidableRel E] {w : V → ℝ} {v : U → ℝ} {c : ℝ}

open PathPrune.Separation

/-- An outdegree bound allowing arcs on short cycles at a discount. -/
def Discount (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (w : V → ℝ), (∀ i, ¬D i i) → (∀ i, 0 ≤ w i) →
      ∃ i, out D w i ≤ c * ((∑ j, w j) - w i) + (1 - c) * out (returns D) w i

def Counts (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
    (∀ i, ¬D i i) → ∃ i, ((outN D i).card : ℝ) ≤
      c * ((Fintype.card V : ℝ) - 1) + (1 - c) * (outN (returns D) i).card

theorem transfer (hc : 0 ≤ c) (bound : Bound c) : Discount c := by
  intro V _ _ D _ w ir nn
  let W := ∑ j, w j
  rcases (show 0 ≤ W from sum_nonneg fun _ _ => nn _).eq_or_lt with e | p
  · obtain ⟨i⟩ := ‹Nonempty V›
    have zero (j) : w j = 0 := le_antisymm
      ((single_le_sum (s := univ) (f := w) (fun k _ => nn k) (mem_univ j)).trans e.ge) (nn j)
    exact ⟨i, by simp [out, zero]⟩
  by_contra! bad
  have gt (i) : c < response D (fun k => w k / W) c i := by
    simp only [response, out, ← sum_div]
    rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc, ← add_div, lt_div_iff₀ p]
    unfold W
    have h := bad i
    unfold out at h
    linarith only [h]
  obtain ⟨U, _, _, _, H, _, u, hf, nu, tu, allHigh⟩ :=
    amplify ir (fun i => div_nonneg (nn i) p.le)
      (by rw [← sum_div]; exact div_self p.ne') gt
  obtain ⟨k, le⟩ := probability hc bound hf nu tu
  exact (allHigh k).not_ge le

theorem Discount.counts (h : Discount c) : Counts c := by
  intro V _ _ D _ ir
  obtain ⟨i, b⟩ := h V D (fun _ => 1) ir (fun _ => zero_le_one)
  exact ⟨i, by simpa only [out, sum_const, card_univ, nsmul_eq_mul, mul_one] using b⟩

theorem Counts.degree (h : Counts c) : Bound c := by
  intro V _ _ _ D _ r hf deg
  obtain ⟨i, b⟩ := h V D (isQFree_irrefl (by decide) hf)
  have empty : outN (returns D) i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨ij, ji | ⟨k, jk, ki⟩⟩ := mem_outN.mp hj
    · exact isQFree_asym (by decide) hf ij ji
    exact isQFree_no_tri le_rfl hf ij jk ki
  rw [empty, card_empty, Nat.cast_zero, mul_zero, add_zero] at b
  exact (Nat.cast_le.mpr (deg i)).trans b

theorem discount_iff (hc : 0 ≤ c) : Discount c ↔ Bound c :=
  ⟨fun h => h.counts.degree, transfer hc⟩

theorem counts_iff (hc : 0 ≤ c) : Counts c ↔ Bound c :=
  ⟨Counts.degree, fun b => (transfer hc b).counts⟩

/-- The cubic separation gives short-return incidence on every loopless digraph. -/
theorem strict_discount :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 →
      PathPrune.cubic b = 0 → Discount (b - η) := by
  obtain ⟨η, p, h⟩ := strict_degree
  refine ⟨min η (1/1000), lt_min p (by norm_num), ?_⟩
  intro b lo hi e
  apply transfer (by linarith [min_le_right η (1/1000)])
  intro U _ _ _ E _ r hf d
  exact (h b lo hi e U E r hf d).trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left _ _) _) (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)))

/-- A single vertex has this many outgoing arcs on digons or triangles. -/
theorem strict_returns :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 →
      PathPrune.cubic b = 0 →
      ∀ (V : Type) [Fintype V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
        (∀ i, ¬D i i) → ∃ i,
          (((outN D i).card : ℝ) - (b - η) * ((Fintype.card V : ℝ) - 1)) /
            (1 - (b - η)) ≤ (outN (returns D) i).card := by
  obtain ⟨η, p, h⟩ := strict_discount
  refine ⟨η, p, ?_⟩
  intro b lo hi e V _ _ D _ ir
  obtain ⟨i, le⟩ := (h b lo hi e).counts V D ir
  exact ⟨i, (div_le_iff₀ (by linarith : 0 < 1 - (b - η))).mpr (by linarith only [le])⟩

end
end LeanCH.DirectCapstone.ShortArc
