import checkpoints.direct_capstone.DirectCH.BoundaryChains

/-! # Literal and extremal consequences of the fractional bound -/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section

/-- The one-sided weighted vertex inequality for all positive prices
on q-free supports through order 2q + 1. -/
theorem weighted_vertex_le_twice_add_one {V : Type*} [Fintype V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (bound : Fintype.card V ≤ 2 * q + 1) (w : V → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ i, w i + (q : ℝ) * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  by_cases hm : 2 ≤ Fintype.card V
  · obtain ⟨i, hi⟩ := DegreeProduct.outward (by omega) hm
      (mSubFracCopos_le_twice_add_one hq hm bound) hf w w hw hw le_rfl
    exact ⟨i, by linarith⟩
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card V = 1 by
    have := Fintype.card_pos (α := V); omega)
  have he : outN D i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have e := hi j
    subst j
    exact isQFree_irrefl (by omega) hf i (mem_outN.mp hj)
  refine ⟨i, ?_⟩
  rw [he, sum_empty, mul_zero, add_zero]
  exact single_le_sum (fun j _ => (hw j).le) (mem_univ i)

/-- The original ceiling statement at every cutoff through degree two. -/
theorem literal_CH_of_degree_le_two {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hr2 : r ≤ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  let q := CH.ceilDiv n r
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hnq : n ≤ q * r := by
    unfold q CH.ceilDiv
    have h := Nat.div_add_mod (n + r - 1) r
    rw [mul_comm] at h
    have := Nat.mod_lt (n + r - 1) hr
    omega
  by_contra hno
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have size : Fintype.card (Fin n) ≤ 2 * q + 1 := by
    rw [Fintype.card_fin]; have := Nat.mul_le_mul_left q hr2; omega
  obtain ⟨i, hi⟩ := weighted_vertex_le_twice_add_one hq (ch_noCycle_to_isQFree hloop hno)
    size (fun _ => 1) (fun _ => zero_lt_one)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hi
  have hh : 1 + q * (outN (chAdj G n) i).card ≤ n := by exact_mod_cast hi
  have := Nat.mul_le_mul_left q (ch_minOutdeg_to_finset_card hmin i)
  omega

private lemma norm_boundary {q : ℕ} (hq : 3 ≤ q)
    (D : Fin (q * 2 + 1) → Fin (q * 2 + 1) → Prop) [DecidableRel D] (hf : IsQFree D q)
    (w : Fin (q * 2 + 1) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ normUsqShift q D w (∑ i, w i) := by
  have hm : 2 ≤ q * 2 + 1 := by omega
  refine le_trans ?_ (mSubMatForm_le_normUsqShift (by simpa using hm) q D w _)
  let W := ∑ i, w i
  have hW : 0 ≤ W := sum_nonneg fun i _ => hw i
  rcases hW.eq_or_lt with he | hp
  · have hz (i) : w i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp he.symm i (mem_univ i)
    simp [mSubMatForm, matVec, hz]
  have h := mSubFracCopos_le_twice_add_one hq hm (by omega) D hf
    (adjMat D) (adjMat_mem_matBox D) (fun i => W⁻¹ * w i)
    ⟨fun i => mul_nonneg (inv_pos.mpr hp).le (hw i),
      by rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne'⟩
  have scale : mSubMatForm (adjMat D) q (fun i => W⁻¹ * w i) =
      (W⁻¹) ^ 2 * mSubMatForm (adjMat D) q w := by
    have hv (i) : matVec (adjMat D) (fun j => W⁻¹ * w j) i =
        W⁻¹ * matVec (adjMat D) w i := by
      unfold matVec
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    unfold mSubMatForm
    simp_rw [hv, mul_pow, ← mul_sum]
    ring
  rw [scale] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (inv_pos.mpr hp))

/-- Every two-out-regular q-free graph at the sharp order is also
two-in-regular. This applies to each possible trimming independently. -/
theorem two_in_regular {q : ℕ} (hq : 3 ≤ q)
    (D : Fin (q * 2 + 1) → Fin (q * 2 + 1) → Prop) [DecidableRel D] (hf : IsQFree D q)
    (ho : ∀ i, (outN D i).card = 2) : ∀ i, (inN D i).card = 2 :=
  normUsqShift_extremal_diregular (by omega) D ho (norm_boundary hq D hf)

/-- Even when only a lower bound is given, no surplus arcs are possible.
For each column choose a trimming that keeps all arcs into that column. -/
theorem sharp_two_regular {q : ℕ} (hq : 3 ≤ q)
    (D : Fin (q * 2 + 1) → Fin (q * 2 + 1) → Prop) [DecidableRel D] (hf : IsQFree D q)
    (ho : ∀ i, 2 ≤ (outN D i).card) :
    ∀ i, (outN D i).card = 2 ∧ (inN D i).card = 2 := by
  classical
  have hi (j) : (inN D j).card = 2 := by
    have keep (i) : ∃ S : Finset (Fin (q * 2 + 1)), S ⊆ outN D i ∧
        S.card = 2 ∧ (D i j → j ∈ S) := by
      by_cases h : D i j
      · have hmem := mem_outN.mpr h
        have hne : ((outN D i).erase j).Nonempty :=
          card_pos.mp (by rw [card_erase_of_mem hmem]; have := ho i; omega)
        obtain ⟨k, hk⟩ := hne
        obtain ⟨hne', hk'⟩ := mem_erase.mp hk
        exact ⟨{j, k}, insert_subset hmem (singleton_subset_iff.mpr hk'),
          card_pair (Ne.symm hne'), fun _ => by simp⟩
      obtain ⟨S, sub, hs⟩ := Finset.exists_subset_card_eq (ho i)
      exact ⟨S, sub, hs, fun e => (h e).elim⟩
    choose S sub size preserve using keep
    let E := fun i k => k ∈ S i
    have he : IsQFree E q := isQFree_mono (fun i k h => mem_outN.mp (sub i h)) hf
    have reg (i) : (outN E i).card = 2 := by
      rw [show outN E i = S i by ext; simp [mem_outN, E]]
      exact size i
    have eq : inN E j = inN D j := by
      ext i
      rw [mem_inN, mem_inN]
      exact ⟨fun h => mem_outN.mp (sub i h), preserve i⟩
    rw [← eq]
    exact two_in_regular hq E he reg j
  have ho' := two_in_regular hq (revAdj D) (isQFree_revAdj hf) hi
  exact fun i => ⟨ho' i, hi i⟩

/-- Spectral form of the extremal conclusion, now unconditional. -/
theorem sharp_two_spectral_gap {q : ℕ} (hq : 3 ≤ q)
    (D : Fin (q * 2 + 1) → Fin (q * 2 + 1) → Prop) [DecidableRel D] (hf : IsQFree D q)
    (ho : ∀ i, 2 ≤ (outN D i).card)
    (x : Fin (q * 2 + 1) → ℝ) (hx : (∑ i, x i) = 0) :
    (∑ i, (x i) ^ 2) ≤ (q : ℝ) ^ 2 * ∑ i, (∑ j ∈ outN D i, x j) ^ 2 :=
  normUsqShift_extremal_spectral_gap D (sharp_two_regular hq D hf ho)
    (norm_boundary hq D hf) x hx

/-- No proper extension of a graph at this order and degree can remain
q-free. In particular every missing arc has a short return. -/
theorem sharp_two_complete {q : ℕ} (hq : 3 ≤ q)
    (D : Fin (q * 2 + 1) → Fin (q * 2 + 1) → Prop) [DecidableRel D] (hf : IsQFree D q)
    (ho : ∀ i, 2 ≤ (outN D i).card) : ShortReturnComplete D q := by
  classical
  obtain ⟨E, sub, he, hc⟩ := exists_shortReturnComplete D hf
  have incl (i) : outN D i ⊆ outN E i := fun j hj => mem_outN.mpr (sub i j (mem_outN.mp hj))
  have reg := sharp_two_regular hq E he (fun i => (ho i).trans (card_le_card (incl i)))
  have eq : D = E := by
    funext i j
    have h : outN D i = outN E i :=
      eq_of_subset_of_card_le (incl i) (by rw [(reg i).1]; exact ho i)
    exact propext ⟨sub i j, fun he' => mem_outN.mp (h.symm ▸ mem_outN.mpr he')⟩
  rwa [eq]

end

end LeanCH.DirectCapstone
